"""Recheck the exact reviewed revisions immediately before grouped publication."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import namedtuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from current_revisions import query_for, validate


def eligible_group(repo, commit, members, read, held):
    """Return true only when every member is still eligible at the built base."""
    if not 1 <= len(members) <= 32 or len({member.pr for member in members}) != len(members):
        return False
    if any(member.pr in held for member in members):
        return False
    result = validate(repo, read(members), members)
    return result is not None and result.main == commit and len(result.current) == len(members)


def github_state(repo, batch):
    owner, name = repo.split('/')
    body = dict(query=query_for(member.pr for member in batch),
                variables=dict(owner=owner, name=name))
    # Match the workflow's exported gh wrapper and installation budget.
    output = subprocess.check_output(['bash', '-c', 'gh api graphql --input -'],
                                     input=json.dumps(body), text=True, timeout=8)
    return json.loads(output)


def hold_list(repo, commit):
    # Read the hold rules from the actual proposed first parent. If main moves
    # while GitHub answers, the ordinary non-forced push must refuse the chain.
    entry = subprocess.check_output(
        ['git', '-C', repo, 'ls-tree', commit, '--', 'tools/merger_hold.txt'],
        text=True, timeout=5)
    if not entry:
        return set()
    if not entry.endswith('\ttools/merger_hold.txt\n') or '\n' in entry[:-1] or ' blob ' not in entry:
        raise ValueError('invalid hold file on main')
    held = subprocess.check_output(
        ['git', '-C', repo, 'show', commit + ':tools/merger_hold.txt'],
        text=True, timeout=5)
    # Match the existing trusted worker's handling of text and comments.
    numbers = [re.sub(r'[^0-9]', '', line.partition('#')[0]) for line in held.splitlines()]
    return {int(number) for number in numbers if re.fullmatch(r'[1-9][0-9]{0,8}', number)}


def validate_before_push(repo, github_repo, main, members, workspace):
    if (not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', github_repo)
            or not re.fullmatch(r'[0-9a-f]{40}', main)
            or (Path(workspace) / 'budget_low').exists()):
        return False
    try:
        return eligible_group(github_repo, main, members,
                              lambda batch: github_state(github_repo, batch),
                              hold_list(repo, main))
    except (OSError, ValueError, subprocess.SubprocessError):
        return False


def read_candidates(spool, results, requests):
    # Every selected request must have a usable result before any can settle.
    rows = [line.split('\t', 2) for line in results.read_text().splitlines()]
    if ([row[0] for row in rows] != requests or
            any(len(row) != 3 or row[1] not in ('OK', 'RULE') for row in rows)):
        raise ValueError('group has incomplete results')
    member = namedtuple('Member', ('pr', 'head'))
    candidates = []
    for request in requests:
        match = re.fullmatch(r'[0-9]+\.([1-9][0-9]{0,8})\.([0-9]+)\.handoff', request)
        if not match:
            raise ValueError('invalid handoff request')
        pr, head, _, _, pid, _, _ = (spool / request).read_text().strip().split('\t')
        if pr != match[1] or pid != match[2]:
            raise ValueError('request differs from its owner')
        os.kill(int(pid), 0)
        candidates.append(member(int(pr), head))
    return candidates


if __name__ == '__main__':
    repo, github_repo, main, spool, results, workspace, *requests = sys.argv[1:]
    try:
        members = read_candidates(Path(spool), Path(results), requests)
    except (OSError, ValueError):
        sys.exit(1)
    sys.exit(not validate_before_push(repo, github_repo, main, members, workspace))

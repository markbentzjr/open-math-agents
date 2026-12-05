import OMAStatements.S_arxiv_2312_10910
import Mathlib

open OMA.S_arxiv_2312_10910

private lemma fc (h : ℕ) : ∀ k, 1 ≤ k → h ^ k + k.factorial ≤ k.factorial * (h + k).choose k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := Nat.mul_le_mul_right (h + k + 2) (fc h (k + 1) (by omega))
    have e : (k + 2).factorial * (h + (k + 2)).choose (k + 2) =
        (k + 1).factorial * (h + (k + 1)).choose (k + 1) * (h + k + 2) := by
      have hr := Nat.add_one_mul_choose_eq (h + (k + 1)) (k + 1)
      rw [show h + (k + 2) = h + (k + 1) + 1 by omega, Nat.factorial_succ (k + 1)]
      linear_combination (k + 1).factorial * hr.symm
    rw [e, Nat.factorial_succ (k + 1), pow_succ h (k + 1)]
    have expand : (h ^ (k + 1) + (k + 1).factorial) * (h + k + 2) =
        h ^ (k + 1) * h + (k + 1 + 1) * (k + 1).factorial +
          (h ^ (k + 1) * (k + 2) + (k + 1).factorial * h) := by ring
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_10910.main := by
  intro h k hh hk A hA a ha _ hmem
  classical
  let g (i : Fin (k + 1)) := a i.1
  let f (s : Sym (Fin (k + 1)) h) : ℕ := (s.1.map g).sum
  have hcard := Finset.card_le_card_of_injOn f
    (s := Finset.univ) (t := Finset.range (h * a k + 1))
    (fun s _ => by
      have hle := Multiset.sum_le_card_nsmul (s.1.map g) (a k) fun x hx => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
        exact ha.monotone (Nat.lt_succ_iff.mp i.2)
      rw [Multiset.card_map, s.2, smul_eq_mul] at hle
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    (fun s _ t _ hst => Subtype.ext <| Multiset.map_injective (ha.injective.comp Fin.val_injective) <|
      hA _ _ (by simp) (by simp)
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact hmem _ (Nat.lt_succ_iff.mp i.2))
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact hmem _ (Nat.lt_succ_iff.mp i.2))
        hst)
  rw [Finset.card_range, Finset.card_univ, Sym.card_sym_fin_eq_multichoose,
    Nat.multichoose_eq, show k + 1 + h - 1 = h + k by omega, Nat.choose_symm_add] at hcard
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have key := fc h (j + 1) hk
  have hm := Nat.mul_le_mul_left (j + 1).factorial hcard
  have h1 : h ^ j * h ≤ (j + 1).factorial * a (j + 1) * h := by
    rw [← pow_succ]; nlinarith
  exact Nat.le_of_mul_le_mul_right h1 hh

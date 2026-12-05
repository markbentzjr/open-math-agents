import OMAStatements.S_oeis_a370578
import Mathlib.Algebra.Group.Nat.Defs

private def mp (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else let r := mp m f (e / 2); (r * r * if e % 2 = 0 then 1 else 3) % m

private lemma mp_eq (m f e : ℕ) : e < 2 ^ f → 3 ^ e % m = mp m f e := by
  induction f generalizing e with
  | zero => intro h; rcases (by omega : e = 0) with rfl; simp [mp]
  | succ f ih =>
    intro he; unfold mp; split_ifs with h0 h2
    · subst h0; simp
    · have h1 := ih (e / 2) (by rw [Nat.pow_succ] at he; omega)
      dsimp only; rw [Nat.mul_one, ← h1, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have h1 := ih (e / 2) (by rw [Nat.pow_succ] at he; omega)
      dsimp only; rw [Nat.mul_mod (mp m f (e / 2) * mp m f (e / 2)) 3 m, ← h1,
        ← Nat.mul_mod (3 ^ (e / 2)) (3 ^ (e / 2)) m, ← Nat.mul_mod (3 ^ (e / 2) * 3 ^ (e / 2)) 3 m,
        ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def ps : List (ℕ × ℕ) :=
  [(1,1),(3,3),(13,5362888765),(25,193264225),(27,27),(37,325963347733),(49,17333186559533185),(51,490371),(61,24082420961005)]

private lemma ps_ok : ps.all (fun p => decide (0 < p.2 ∧ p.2 < 2 ^ 54 ∧ mp (p.2 + 1) 54 p.2 = p.2 ∧ p.2 % 72 = p.1)) = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a370578.main := by
  intro r hr
  have hmem : r ∈ ps.map Prod.fst := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨⟨r', k⟩, hm, rfl⟩ := List.mem_map.1 hmem
  have h := List.all_eq_true.1 ps_ok (r', k) hm
  simp only [decide_eq_true_eq] at h
  obtain ⟨hk, hf, h3, hr'⟩ := h
  refine ⟨k, hk, Nat.dvd_of_mod_eq_zero ?_, hr'⟩
  rw [Nat.add_mod, (mp_eq _ _ _ hf).trans h3, show 1 % (k + 1) = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_self]

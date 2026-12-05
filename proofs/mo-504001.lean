import OMAStatements.S_mo_504001

open Finset
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504001.main) := by
  intro h
  obtain ⟨c, hc, N, hN⟩ := h 2
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
  let d := N + k + 1
  let I : Finset ℤ := Ico 0 d
  let S : Finset ℤ := I.image (2 * ·) ∪ I.image fun j => 2 * (d * j) + 1
  have hI : I.card = d := by simp [I, Int.card_Ico]
  have hS : N ≤ S.card := by
    have : d ≤ S.card := hI ▸ card_le_card_of_injOn (2 * ·)
      (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)) fun _ _ _ _ h => by dsimp at h; omega
    omega
  obtain ⟨A, hA, hdiv, hdens⟩ := hN S hS
  let sp : Finset ℤ := Icc (-(d : ℤ)) d
  let E : Finset ℤ := sp.image (2 * ·) ∪ sp.image fun j => 2 * (d * j)
  have hsub : A ⊆ E := fun z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp (hA hz)
    obtain ⟨q, hq⟩ := hdiv _ hz 2 Nat.prime_two le_rfl
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx <;> obtain ⟨j, hj, rfl⟩ := mem_image.mp hy <;>
      have := mem_Ico.mp hi <;> have := mem_Ico.mp hj
    · exact mem_union_left _ (mem_image.mpr ⟨i - j, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩)
    · omega
    · omega
    · exact mem_union_right _ (mem_image.mpr ⟨i - j, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩)
  have hE : E.card ≤ 4 * d + 2 := (card_union_le _ _).trans <|
    (Nat.add_le_add card_image_le card_image_le).trans (by rw [Int.card_Icc]; omega)
  have hdd : d * d ≤ (S - S).card := by
    rw [show d * d = (I ×ˢ I).card by simp [hI]]
    refine card_le_card_of_injOn (fun z : ℤ × ℤ => 2 * z.1 - (2 * (d * z.2) + 1))
      (fun ⟨i, j⟩ hij => sub_mem_sub (mem_union_left _ (mem_image_of_mem _ (mem_product.mp hij).1))
        (mem_union_right _ (mem_image_of_mem _ (mem_product.mp hij).2))) ?_
    rintro ⟨i, j⟩ hij ⟨u, v⟩ huv heq
    dsimp at heq
    have hi := mem_Ico.mp (mem_product.mp hij).1
    have hu := mem_Ico.mp (mem_product.mp huv).1
    have hjv : j = v := by
      rcases lt_trichotomy j v with h | h | h
      · nlinarith [show (0 : ℤ) ≤ d * (v - j - 1) from mul_nonneg (by positivity) (by omega)]
      · exact h
      · nlinarith [show (0 : ℤ) ≤ d * (j - v - 1) from mul_nonneg (by positivity) (by omega)]
    subst hjv; exact Prod.ext (by omega) rfl
  have hup : (A.card : ℝ) ≤ 4 * d + 2 := by exact_mod_cast (card_le_card hsub).trans hE
  have hlo : (d : ℝ) * d ≤ (S - S).card := by exact_mod_cast hdd
  have hkd : (k : ℝ) < d := by exact_mod_cast (show k < d by omega)
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h6 : 6 < c * d := by nlinarith [(div_lt_iff₀ hc).mp hk]
  nlinarith [mul_le_mul_of_nonneg_left hlo hc.le, mul_pos (sub_pos.mpr h6) (show (0 : ℝ) < d by linarith)]

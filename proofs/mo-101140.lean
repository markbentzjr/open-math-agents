import OMAStatements.S_mo_101140
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Floor.Semiring

-- Appending the complements makes every symbol occur in exactly n sets.
-- A word and its block endpoints can encode only finitely many bit matrices.
open Finset OMA.S_mo_101140
open scoped BigOperators

private def rowSet {n : ℕ} (row : Fin n → Bool) : Finset (Fin (n+2)) :=
  Finset.univ.filter fun j => Fin.addCases row (fun a : Fin 2 => a == 0) j = true

private def family {n : ℕ} (bits : Fin (n+2) → Fin n → Bool) :
    Fin ((n+2)+(n+2)) → Finset (Fin (n+2)) :=
  Fin.addCases (fun i => rowSet (bits i)) (fun i => (rowSet (bits i))ᶜ)

private theorem family_regular {n : ℕ} (bits : Fin (n+2) → Fin n → Bool) :
    IsRegular (family bits) := by
  classical
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n+2) (n := n+2) ?_ ?_ i
    · intro u
      exact ⟨Fin.natAdd n (0 : Fin 2), by simp [family, rowSet]⟩
    · intro u
      refine ⟨Fin.natAdd n (1 : Fin 2), ?_⟩
      simp only [family, Fin.addCases_right, mem_compl, rowSet, mem_filter, mem_univ, true_and]
      decide
  · intro x
    rw [Finset.card_filter, Fin.sum_univ_add]
    simp only [family, Fin.addCases_left, Fin.addCases_right, Finset.mem_compl]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin (n+2), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : x ∈ rowSet (bits i) <;> simp [h]
      _ = _ := by simp

private theorem family_bits {n : ℕ} (bits : Fin (n+2) → Fin n → Bool)
    (i : Fin (n+2)) (j : Fin n) :
    Fin.castAdd 2 j ∈ family bits (Fin.castAdd (n+2) i) ↔ bits i j = true := by
  simp [family, rowSet]

private abbrev Code (n l b : ℕ) :=
  (Fin l → Fin (n+2)) × (Fin (n+2) → Fin b → (Fin (l+1) × Fin (l+1)))

private theorem cardCode (n l b : ℕ) :
    Fintype.card (Code n l b) = (n+2)^l * (l+1)^(2*b*(n+2)) := by
  simp [Code, pow_mul, pow_two]

private theorem cardBits (n : ℕ) :
    Fintype.card (Fin (n+2) → Fin n → Bool) = 2^(n*(n+2)) := by
  simp [pow_mul]

private def CodeMem {n l b : ℕ} (c : Code n l b) (i : Fin (n+2)) (x : Fin (n+2)) : Prop :=
  ∃ u : Fin b, ∃ j : Fin l,
    ((c.2 i u).1 : ℕ) ≤ j.val ∧ j.val < ((c.2 i u).2 : ℕ) ∧ c.1 j = x

private noncomputable def decode {n l b : ℕ} (c : Code n l b) (i : Fin (n+2)) (j : Fin n) : Bool :=
  Classical.propDecidable (CodeMem c i (Fin.castAdd 2 j)) |>.decide

private theorem can_pad {n l b L B : ℕ} (hl : l ≤ L) (hb : b ≤ B) (c : Code n l b) :
    ∃ c' : Code n L B, ∀ i x, CodeMem c' i x ↔ CodeMem c i x := by
  let extend (j : Fin L) : Fin (n+2) := if hj : j.val < l then c.1 ⟨j.val, hj⟩ else 0
  have hl' : l + 1 ≤ L + 1 := Nat.succ_le_succ hl
  let extendEnds (i : Fin (n+2)) (u : Fin B) : Fin (L+1) × Fin (L+1) :=
    if hu : u.val < b then
      (Fin.castLE hl' (c.2 i ⟨u.val, hu⟩).1, Fin.castLE hl' (c.2 i ⟨u.val, hu⟩).2)
    else (0,0)
  refine ⟨⟨extend, extendEnds⟩, ?_⟩
  intro i x
  constructor
  · rintro ⟨u, j, ha, hz, hx⟩
    change j.val < ((extendEnds i u).2 : ℕ) at hz
    by_cases hu : u.val < b
    · let v : Fin b := ⟨u.val, hu⟩
      have hz' : j.val < ((c.2 i v).2 : ℕ) := by simpa [extendEnds, hu, v] using hz
      have hj : j.val < l := by have := (c.2 i v).2.isLt; omega
      refine ⟨v, ⟨j.val, hj⟩, ?_, hz', ?_⟩
      · change ((extendEnds i u).1 : ℕ) ≤ j.val at ha
        simpa [extendEnds, hu, v] using ha
      · simpa [extend, hj] using hx
    · simp [extendEnds, hu] at hz
  · rintro ⟨u, j, ha, hz, hx⟩
    refine ⟨Fin.castLE hb u, Fin.castLE hl j, ?_, ?_, ?_⟩
    · change ((extendEnds i (Fin.castLE hb u)).1 : ℕ) ≤ j.val
      simpa [extendEnds, u.isLt] using ha
    · change j.val < ((extendEnds i (Fin.castLE hb u)).2 : ℕ)
      simpa [extendEnds, u.isLt] using hz
    · change extend (Fin.castLE hl j) = x
      simpa [extend, j.isLt] using hx

private theorem encoding_bound {n L B : ℕ}
    (h : ∀ bits : Fin (n+2) → Fin n → Bool,
      ∃ (l b : ℕ) (word : Fin l → Fin (n+2)), l ≤ L ∧ b ≤ B ∧
        ∀ i, UsesBlocks word (family bits i) b) :
    2^(n*(n+2)) ≤ (n+2)^L * (L+1)^(2*B*(n+2)) := by
  have hs : Function.Surjective (@decode n L B) := by
    intro bits
    obtain ⟨l, b, word, hl, hb, hrep⟩ := h bits
    choose ends hends using fun i : Fin (n+2) => hrep (Fin.castAdd (n+2) i)
    let c : Code n l b := (word, ends)
    obtain ⟨padded, hp⟩ := can_pad hl hb c
    refine ⟨padded, ?_⟩
    funext i j
    have hm : CodeMem padded i (Fin.castAdd 2 j) ↔ bits i j = true := by
      rw [hp]
      exact (hends i _).symm.trans (family_bits bits i j)
    rcases he : bits i j with _ | _
    · simp [decode, hm, he]
    · simp [decode, hm, he]
  simpa only [cardCode, cardBits] using Fintype.card_le_of_surjective _ hs

open Filter

private theorem eventually_small_log {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).def hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simpa only [Real.norm_of_nonneg (Real.log_nonneg hx1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx

private theorem too_few_codes (α β : ℝ) (ha : α < 2) (hb : β < 1) :
    ∃ n : ℕ, let x := ((n + 2 : ℕ) : ℝ)
      let L := ⌊x ^ α⌋₊
      let B := ⌊x ^ β⌋₊
      (n+2)^L * (L+1)^(2*B*(n+2)) < 2^(n*(n+2)) := by
  let c := Real.log 2 / 32
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventually_small_log (sub_pos.mpr ha) hc)
  obtain ⟨D, hD⟩ := eventually_atTop.mp (eventually_small_log (sub_pos.mpr hb) hc)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (max A D))
  refine ⟨n, ?_⟩
  let x := ((n + 2 : ℕ) : ℝ)
  let L := ⌊x ^ α⌋₊
  let B := ⌊x ^ β⌋₊
  change (n+2)^L * (L+1)^(2*B*(n+2)) < 2^(n*(n+2))
  have hnA : A < (n : ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hnD : D < (n : ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hn4 : 4 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hx : x = (n : ℝ) + 2 := by simp [x]
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogA : Real.log x ≤ c * x ^ (2 - α) := hA x (by linarith)
  have hlogD : Real.log x ≤ c * x ^ (1 - β) := hD x (by linarith)
  have hL : (L : ℝ) ≤ x ^ α := Nat.floor_le (Real.rpow_nonneg hxp.le _)
  have hB : (B : ℝ) ≤ x ^ β := Nat.floor_le (Real.rpow_nonneg hxp.le _)
  have hL2 : (L : ℝ) ≤ x ^ 2 := hL.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by simpa using ha.le))
  have hlogL : Real.log ((L : ℝ) + 1) ≤ 3 * Real.log x := by
    rw [← show Real.log (x ^ (3 : ℕ)) = 3 * Real.log x by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have h₁ : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x-1)]
    have h₂ : 1 ≤ x - 1 := by linarith
    have hprod := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ x ^ 2)
    nlinarith
  have hpowerA : x ^ α * x ^ (2 - α) = x ^ (2 : ℕ) := by
    rw [← Real.rpow_add hxp, show α + (2 - α) = 2 by ring, Real.rpow_two]
  have hpowerD : x ^ β * x ^ (1 - β) = x := by
    rw [← Real.rpow_add hxp, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have hpart₁ : (L : ℝ) * Real.log x ≤ c * x ^ 2 := calc
    _ ≤ x ^ α * Real.log x := mul_le_mul_of_nonneg_right hL hlog
    _ ≤ x ^ α * (c * x ^ (2 - α)) :=
      mul_le_mul_of_nonneg_left hlogA (Real.rpow_nonneg hxp.le _)
    _ = _ := by rw [mul_left_comm, hpowerA]
  have hpart₂ : (B : ℝ) * Real.log x ≤ c * x := calc
    _ ≤ x ^ β * Real.log x := mul_le_mul_of_nonneg_right hB hlog
    _ ≤ x ^ β * (c * x ^ (1 - β)) :=
      mul_le_mul_of_nonneg_left hlogD (Real.rpow_nonneg hxp.le _)
    _ = _ := by rw [mul_left_comm, hpowerD]
  have hm : x / 2 ≤ (n : ℝ) := by linarith
  by_contra! h
  have hh : (2 : ℝ) ^ (n*(n+2)) ≤ x ^ L * ((L : ℝ) + 1) ^ (2*B*(n+2)) := by
    rw [hx]
    exact_mod_cast h
  have hsum := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hsum
  push_cast at hsum
  have hlow : x ^ 2 / 2 * Real.log 2 ≤ (n : ℝ) * x * Real.log 2 := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hxp.le) hlog2.le
    nlinarith
  have hsize : (2 * (B : ℝ) * x) * Real.log ((L : ℝ) + 1) ≤ 6 * c * x ^ 2 := calc
    _ ≤ (2 * (B : ℝ) * x) * (3 * Real.log x) := mul_le_mul_of_nonneg_left hlogL (by positivity)
    _ = (6 * x) * ((B : ℝ) * Real.log x) := by ring
    _ ≤ (6 * x) * (c * x) := mul_le_mul_of_nonneg_left hpart₂ (by positivity)
    _ = _ := by ring
  have ht : x ^ 2 / 2 * Real.log 2 ≤ 7 * c * x ^ 2 := by
    calc
      _ ≤ (n : ℝ) * x * Real.log 2 := hlow
      _ ≤ (L : ℝ) * Real.log x + (2 * (B : ℝ) * x) * Real.log ((L : ℝ) + 1) := by
        simpa only [← hx] using hsum
      _ ≤ _ := by linarith only [hpart₁, hsize]
  have hpositive : 0 < Real.log 2 * x ^ 2 := by positivity
  dsimp [c] at ht
  linarith only [ht, hpositive]

theorem OMA.solution : type_of% @OMA.S_mo_101140.main := by
  rintro ⟨α, β, ha, hb, h⟩
  obtain ⟨n, hn⟩ := too_few_codes α β ha hb
  let x := ((n + 2 : ℕ) : ℝ)
  let L := ⌊x ^ α⌋₊
  let B := ⌊x ^ β⌋₊
  have hge : 2^(n*(n+2)) ≤ (n+2)^L * (L+1)^(2*B*(n+2)) := by
    apply encoding_bound
    intro bits
    obtain ⟨l, b, word, hl, hb, hc⟩ := h (n+2) ((n+2)+(n+2)) (by omega) (family bits)
      (family_regular bits)
    exact ⟨l, b, word, (Nat.le_floor_iff (by positivity)).2 hl,
      (Nat.le_floor_iff (by positivity)).2 hb, hc⟩
  exact (not_le_of_gt hn) hge

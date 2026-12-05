import FormalConjectures.HilbertProblems.«17»

-- Problem: Hilbert's 17th problem — f not sum of squares
-- Upstream: formal-conjectures FormalConjectures/HilbertProblems/17.lean:73 (declaration Hilbert17.f_not_sum_of_squares)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.H17

open MvPolynomial

noncomputable def e (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] lemma ez (a b : ℕ) : e a b 0 = a := by simp [e]

@[simp] lemma eo (a b : ℕ) : e a b 1 = b := by simp [e]

lemma ext2 {β γ : Fin 2 →₀ ℕ} (h0 : β 0 = γ 0) (h1 : β 1 = γ 1) : β = γ := by
  ext i; fin_cases i <;> assumption

lemma eq_e (β : Fin 2 →₀ ℕ) : β = e (β 0) (β 1) := ext2 (by simp) (by simp)

lemma e_inj (a b c d : ℕ) : e a b = e c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

lemma f_coeff (a b : ℕ) : coeff (e a b) Hilbert17.f
    = (if 4 = a ∧ 2 = b then (1 : ℝ) else 0) + (if 2 = a ∧ 4 = b then 1 else 0)
      - (if 2 = a ∧ 2 = b then 3 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) := by
  have h1 : (X 0 ^ 4 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (e 4 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]; rfl
  have h2 : (X 0 ^ 2 * X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) = monomial (e 2 4) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]; rfl
  have h3 : (3 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (e 2 2) 3 := by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul,
      show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from (map_ofNat C 3).symm, C_mul_monomial, mul_one]
    rfl
  have h4 : (0 : Fin 2 →₀ ℕ) = e 0 0 := ext2 (by simp) (by simp)
  unfold Hilbert17.f
  rw [h1, h2, h3, coeff_add, coeff_sub, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial,
    coeff_one, h4]
  simp only [e_inj]

def ell (p q : ℤ) (β : Fin 2 →₀ ℕ) : ℤ := p * (β 0 : ℤ) + q * (β 1 : ℤ)

lemma ell_add (p q : ℤ) (β γ : Fin 2 →₀ ℕ) : ell p q (β + γ) = ell p q β + ell p q γ := by
  simp only [ell, Finsupp.add_apply]; push_cast; ring

lemma sq_coeff {n : ℕ} (S : Fin n → MvPolynomial (Fin 2) ℝ) (μ : Fin 2 →₀ ℕ)
    (h : ∀ i, ∀ β ∈ (S i).support, ∀ γ ∈ (S i).support, β + γ = μ + μ → β = μ) :
    coeff (μ + μ) (∑ i, S i ^ 2) = ∑ i, (coeff μ (S i)) ^ 2 := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two, coeff_mul, pow_two]
  refine Finset.sum_eq_single (μ, μ) (fun ⟨β, γ⟩ hbg hne => ?_) fun h => absurd (by simp) h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbg
  by_contra hp
  have hβ : β ∈ (S i).support := mem_support_iff.2 fun h => hp (by simp [h])
  have hγ : γ ∈ (S i).support := mem_support_iff.2 fun h => hp (by simp [h])
  obtain rfl := h i β hβ γ hγ hbg
  exact hne (Prod.ext rfl (add_left_cancel hbg))

lemma vertex {n : ℕ} (S : Fin n → MvPolynomial (Fin 2) ℝ) (p q : ℤ) (hq : q ≠ 0)
    (μ : Fin 2 →₀ ℕ)
    (h1 : ∀ i, ∀ β ∈ (S i).support, ell p q β ≤ ell p q μ)
    (h2 : ∀ i, ∀ β ∈ (S i).support, ell p q β = ell p q μ → β 0 ≤ μ 0) :
    coeff (μ + μ) (∑ i, S i ^ 2) = ∑ i, (coeff μ (S i)) ^ 2 := by
  have k (x : Fin 2 →₀ ℕ) (hx : ell p q x = ell p q μ) (h0 : x 0 = μ 0) : x = μ :=
    ext2 h0 (by
      have := mul_left_cancel₀ hq (show q * (x 1 : ℤ) = q * (μ 1 : ℤ) by
        simp only [ell] at hx; rw [h0] at hx; linarith)
      exact_mod_cast this)
  refine sq_coeff S μ fun i β hβ γ hγ hbg => ?_
  have he := congrArg (ell p q) hbg
  rw [ell_add, ell_add] at he
  have e0 := congrArg (· 0) hbg
  simp only [Finsupp.add_apply] at e0
  have := h1 i β hβ; have := h1 i γ hγ
  have := h2 i β hβ (by linarith); have := h2 i γ hγ (by linarith)
  exact k β (by linarith) (by omega)

lemma half_support {μ : Fin 2 →₀ ℕ} (h : coeff (μ + μ) Hilbert17.f ≠ 0) :
    (μ 0 = 2 ∧ μ 1 = 1) ∨ (μ 0 = 1 ∧ μ 1 = 2) ∨ (μ 0 = 1 ∧ μ 1 = 1) ∨ (μ 0 = 0 ∧ μ 1 = 0) := by
  rw [eq_e (μ + μ), f_coeff] at h
  by_contra hc
  apply h
  have a (k : Fin 2) : (μ + μ) k = μ k + μ k := Finsupp.add_apply _ _ _
  rw [if_neg (by rw [a, a]; omega), if_neg (by rw [a, a]; omega), if_neg (by rw [a, a]; omega),
    if_neg (by rw [a, a]; omega)]
  norm_num

lemma top {n : ℕ} (S : Fin n → MvPolynomial (Fin 2) ℝ) (hS : Hilbert17.f = ∑ i, S i ^ 2)
    (p q : ℤ) (hq : q ≠ 0) :
    ∃ a b : ℕ, ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0)) ∧
      ∀ i, ∀ β ∈ (S i).support, ell p q β ≤ p * a + q * b := by
  classical
  by_cases hU : ∃ i, ((S i).support).Nonempty
  · obtain ⟨i, β, hβ⟩ := hU
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (Finset.univ.biUnion fun i => (S i).support)
      (fun β => toLex (ell p q β, β 0)) ⟨β, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hβ⟩⟩
    have key i β (hβ : β ∈ (S i).support) :
        ell p q β ≤ ell p q μ ∧ (ell p q β = ell p q μ → β 0 ≤ μ 0) := by
      have := hmax β (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hβ⟩)
      simp only [Prod.Lex.le_iff, ofLex_toLex] at this
      omega
    have hv := vertex S p q hq μ (fun i β h => (key i β h).1) fun i β h => (key i β h).2
    rw [← hS] at hv
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hμ
    refine ⟨μ 0, μ 1, half_support fun h => ?_, fun i β h => (key i β h).1⟩
    rw [hv] at h
    have := mem_support_iff.1 hj
    exact (Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩).ne' h
  · exact ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun i β hβ => absurd ⟨i, β, hβ⟩ hU⟩

end OMA.H17

open MvPolynomial OMA.H17 in
theorem OMA.solution : type_of% @Hilbert17.f_not_sum_of_squares := by
  rintro ⟨n, -, S, hS⟩
  have key : ∀ i, ∀ β ∈ (S i).support,
      β 0 + β 1 ≤ 3 ∧ β 0 ≤ 2 * β 1 ∧ β 1 ≤ 2 * β 0 := by
    intro i β hβ
    obtain ⟨a1, b1, hab1, h1⟩ := top S hS 1 1 (by norm_num)
    obtain ⟨a2, b2, hab2, h2⟩ := top S hS 1 (-2) (by norm_num)
    obtain ⟨a3, b3, hab3, h3⟩ := top S hS (-2) 1 (by norm_num)
    have k1 := h1 i β hβ
    have k2 := h2 i β hβ
    have k3 := h3 i β hβ
    simp only [ell] at k1 k2 k3
    omega
  have hc := sq_coeff S (e 1 1) fun i β hβ γ hγ h => by
    have kβ := key i β hβ
    have kγ := key i γ hγ
    have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    simp only [Finsupp.add_apply, ez, eo] at e0 e1
    exact ext2 (by rw [ez]; omega) (by rw [eo]; omega)
  rw [← hS, eq_e (e 1 1 + e 1 1), f_coeff] at hc
  simp only [Finsupp.add_apply, ez, eo] at hc
  norm_num at hc
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (coeff (e 1 1) (S i))]

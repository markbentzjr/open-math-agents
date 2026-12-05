import FormalConjectures.OEIS.«368630»

namespace OMA.A368630
open PowerSeries
open OeisA368630

/-- The source equation with constant term one and exponents $r,s$. -/
def Original (r s : ℕ) (F : ℚ⟦X⟧) : Prop :=
  F.constantCoeff = 1 ∧
    F.subst (X * (F⁻¹) ^ r) = (exp ℚ).subst (X * F ^ s)

lemma constantCoeff_subst_of_zero (F G : ℚ⟦X⟧) (hG : G.constantCoeff = 0) :
    PowerSeries.constantCoeff (F.subst G) = F.constantCoeff := by
  change MvPowerSeries.constantCoeff (F.subst G) = F.constantCoeff
  rw [PowerSeries.constantCoeff_subst (HasSubst.of_constantCoeff_zero' hG)]
  simp only [map_pow]
  change (∑ᶠ d : ℕ, coeff d F • (G.constantCoeff ^ d)) = F.constantCoeff
  rw [finsum_eq_single (a := 0)]
  · simp
  · intro d hd
    simp [hG, hd]

/-- The auxiliary equations imply the original equation, without a recurrence assumption. -/
theorem auxiliary_original {r s : ℕ} {F B : ℚ⟦X⟧}
    (hB0 : B.constantCoeff = 1)
    (hB : B = F.subst (X * B ^ r))
    (hF : F = (exp ℚ).subst (X * B ^ (r + s))) : Original r s F := by
  let H : ℚ⟦X⟧ := X * B ^ r
  have hH0 : H.constantCoeff = 0 := by simp [H]
  have hH : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  have hF0 : F.constantCoeff = 1 := by
    rw [hF, constantCoeff_subst_of_zero]
    · simp
    · simp
  let G : ℚ⟦X⟧ := X * (F⁻¹) ^ r
  have hG0 : G.constantCoeff = 0 := by simp [G]
  have hG : HasSubst G := HasSubst.of_constantCoeff_zero' hG0
  have hFB : F.subst H = B := hB.symm
  have hi : B * (F⁻¹).subst H = 1 := by
    have he := congrArg (fun K : ℚ⟦X⟧ => K.subst H)
      (PowerSeries.mul_inv_cancel F (by rw [hF0]; norm_num))
    have hone : (1 : ℚ⟦X⟧).subst H = 1 := by
      rw [← coe_substAlgHom hH]
      exact map_one _
    simpa only [subst_mul hH, hFB, hone] using he
  have hGH : G.subst H = X := by
    dsimp [G]
    rw [subst_mul hH, subst_X hH, subst_pow hH]
    change (X * B ^ r) * subst H F⁻¹ ^ r = X
    rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one]
  have hH1 : H.coeff 1 = 1 := by simp [H, hB0]
  have hHu : IsUnit (H.coeff 1) := hH1 ▸ isUnit_one
  let J := H.substInvOfIsUnit hHu
  have hJ : HasSubst J := HasSubst.substInvOfIsUnit H hHu
  have hHJ : H.subst J = X := subst_substInvOfIsUnit_right H hH0 hHu
  have hGJ : G = J := by
    have he := congrArg (fun K : ℚ⟦X⟧ => K.subst J) hGH
    rwa [subst_comp_subst_apply hH hJ, hHJ, X_subst, subst_X hJ] at he
  have hHG : H.subst G = X := by simpa only [hGJ] using hHJ
  have hBG : B.subst G = F := by
    rw [hB, subst_comp_subst_apply hH hG, hHG, X_subst]
  refine ⟨hF0, ?_⟩
  have hK : HasSubst (X * B ^ (r + s)) := by
    apply HasSubst.of_constantCoeff_zero'
    simp
  have he := congrArg (fun K : ℚ⟦X⟧ => K.subst G) hF
  rw [subst_comp_subst_apply hK hG, subst_mul hG, subst_X hG, subst_pow hG, hBG] at he
  rw [he]
  congr 1
  dsimp [G]
  rw [pow_add]
  have hiF : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F (by rw [hF0]; norm_num)
  calc
    X * F⁻¹ ^ r * (F ^ r * F ^ s) = X * ((F⁻¹ * F) ^ r) * F ^ s := by ring
    _ = X * F ^ s := by rw [hiF, one_pow, mul_one]

namespace Cs
variable {R : Type*}

/-- A coefficient operator is causal if output $n$ only uses input indices below $n$. -/
def IsCausal (T : (ℕ → R) → ℕ → R) : Prop :=
  ∀ n a b, (∀ k, k < n → a k = b k) → T a n = T b n

/-- Coefficient recursion for a causal operator. -/
def fP (T : (ℕ → R) → ℕ → R) (seed : ℕ → R) (n : ℕ) : R :=
  T (fun k => if _h : k < n then fP T seed k else seed k) n
termination_by n

lemma fP_eq (T : (ℕ → R) → ℕ → R) (hT : IsCausal T) (seed : ℕ → R)
    (n : ℕ) : fP T seed n = T (fP T seed) n := by
  rw [fP]
  apply hT
  intro k hk
  simp [hk]

end Cs

namespace Hurwitz
open Finset
variable {R : Type*} [CommRing R]
/-- Differentiation shifts an EGF coefficient sequence. -/
def shift (a : ℕ → R) (n : ℕ) := a (n + 1)
/-- The EGF pr, recursively specified by its constant term and the pr rule. -/
def pr (a b : ℕ → R) : ℕ → R
  | 0 => a 0 * b 0
  | n + 1 => pr (shift a) b n + pr a (shift b) n
@[simp] lemma pr_zero (a b : ℕ → R) : pr a b 0 = a 0 * b 0 := rfl
lemma pr_succ (a b : ℕ → R) (n : ℕ) :
    pr a b (n + 1) = pr (shift a) b n + pr a (shift b) n := rfl
lemma pr_comm (a b : ℕ → R) : pr a b = pr b a := by
  funext n
  induction n generalizing a b with
  | zero => simp [mul_comm]
  | succ n ih => rw [pr_succ, pr_succ, ih (shift a) b, ih a (shift b), add_comm]
lemma map_pr {S : Type*} [CommRing S] (φ : R →+* S) (a b : ℕ → R) :
    φ ∘ pr a b = pr (φ ∘ a) (φ ∘ b) := by
  funext n
  change φ (pr a b n) = pr (φ ∘ a) (φ ∘ b) n
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    change φ (pr (shift a) b n + pr a (shift b) n) = _
    rw [map_add, ih, ih]
    rfl

/-- Derivatives at zero, rather than ordinary coefficients. -/
noncomputable def jt (F : ℚ⟦X⟧) (n : ℕ) : ℚ := n.factorial * F.coeff n
lemma jt_zero (F : ℚ⟦X⟧) : jt F 0 = F.constantCoeff := by simp [jt]
lemma jt_derivative (F : ℚ⟦X⟧) : jt (derivative ℚ F) = shift (jt F) := by
  funext n
  simp only [jt, shift, coeff_derivative, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring
lemma jt_add (F G : ℚ⟦X⟧) : jt (F + G) = jt F + jt G := by
  funext n
  simp [jt, mul_add]
lemma jt_pr (F G : ℚ⟦X⟧) : jt (F * G) = pr (jt F) (jt G) := by
  funext n
  induction n generalizing F G with
  | zero => simp [jt_zero]
  | succ n ih =>
    change shift (jt (F * G)) n = _
    rw [← jt_derivative, (derivative ℚ).leibniz]
    simp only [smul_eq_mul]
    rw [jt_add]
    simp only [Pi.add_apply, pr_succ]
    rw [ih, ih, jt_derivative, jt_derivative]
    rw [pr_comm (jt G) (shift (jt F)), add_comm]

lemma jt_egf (a : ℕ → ℤ) : jt (egf a) = Int.castRingHom ℚ ∘ a := by
  funext n
  simp only [jt, egf, coeff_mk, Function.comp_apply, Int.coe_castRingHom]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

def uS : ℕ → R := fun n => if n = 0 then 1 else 0
lemma jt_X_mul_succ (F : ℚ⟦X⟧) (n : ℕ) :
    jt (X * F) (n + 1) = (n + 1) * jt F n := by
  simp only [jt, coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring

lemma pr_congr (a b c d : ℕ → R) (n : ℕ)
    (ha : ∀ k ≤ n, a k = c k) (hb : ∀ k ≤ n, b k = d k) :
    pr a b n = pr c d n := by
  induction n generalizing a b c d with
  | zero => simp [ha 0 le_rfl, hb 0 le_rfl]
  | succ n ih =>
    rw [pr_succ, pr_succ]
    congr 1
    · apply ih
      · exact fun k hk => ha _ (by omega)
      · exact fun k hk => hb k (by omega)
    · apply ih
      · exact fun k hk => ha k (by omega)
      · exact fun k hk => hb _ (by omega)

/-- Powers in the integer EGF algebra. -/
def pw (a : ℕ → R) : ℕ → ℕ → R
  | 0 => uS
  | k + 1 => pr (pw a k) a

lemma pw_congr (a b : ℕ → R) (k n : ℕ) (h : ∀ i ≤ n, a i = b i) :
    pw a k n = pw b k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply pr_congr
    · intro i hi; exact ih i (fun j hj => h j (hj.trans hi))
    · exact h

lemma map_pw {S : Type*} [CommRing S] (φ : R →+* S) (a : ℕ → R) (k : ℕ) :
    φ ∘ pw a k = pw (φ ∘ a) k := by
  induction k with
  | zero => funext n; simp [pw, uS, Function.comp_apply]
  | succ k ih => change φ ∘ pr (pw a k) a = _; rw [map_pr, ih]; rfl

/-- Rational series reconstructed from its derivatives at zero. -/
noncomputable def qe (a : ℕ → ℚ) : ℚ⟦X⟧ := mk fun n => a n / n.factorial

lemma jt_qe (a : ℕ → ℚ) : jt (qe a) = a := by
  funext n
  simp only [jt, qe, coeff_mk]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma jt_injective : Function.Injective jt := by
  intro F G h
  ext n
  have he := congrFun h n
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) he

lemma jt_one : jt (1 : ℚ⟦X⟧) = uS := by
  funext n
  cases n <;> simp [jt, uS]

lemma jt_pow (F : ℚ⟦X⟧) (k : ℕ) : jt (F ^ k) = pw (jt F) k := by
  induction k with
  | zero => simpa [pw] using jt_one
  | succ k ih => rw [pow_succ, jt_pr, ih]; rfl

/-- Finite ordinary coefficient formula for substitution by $xD(x)$. -/
theorem coeff_subst_X_mul (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) =
      ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  classical
  have hg : HasSubst (X * D) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hg]
  have hs : Function.support (fun k : ℕ => coeff k F • coeff n ((X * D) ^ k)) ⊆
      (range (n + 1) : Set ℕ) := by
    intro k hk
    by_contra hkn
    have hle : ¬k ≤ n := fun hk => hkn (mem_range.mpr (by omega))
    exact hk (by simp [mul_pow, coeff_X_pow_mul', hle])
  rw [finsum_eq_sum_of_support_subset _ hs]
  apply sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp [mul_pow, coeff_X_pow_mul', hle, smul_eq_mul]

/-- The finite substitution formula with factorials absorbed into integer EGF coefficients. -/
theorem jt_subst_X_mul (F D : ℚ⟦X⟧) (n : ℕ) :
    jt (F.subst (X * D)) n =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * jt F k * jt (D ^ k) (n - k) := by
  simp only [jt, coeff_subst_X_mul, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hf : (n.factorial : ℚ) = n.choose k * (k.factorial : ℚ) * (n - k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [hf]
  ring

/-- Integral EGF substitution by $xD(x)$. -/
def cp (a d : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) * a k * pw d k (n - k)

lemma jt_subst_qe (a d : ℕ → ℚ) :
    jt ((qe a).subst (X * qe d)) = cp a d := by
  funext n
  rw [jt_subst_X_mul]
  simp only [jt_qe, jt_pow, cp]

lemma qe_cp (a d : ℕ → ℚ) :
    qe (cp a d) = (qe a).subst (X * qe d) := by
  apply jt_injective
  rw [jt_qe, jt_subst_qe]

lemma map_cp {S : Type*} [CommRing S] (φ : R →+* S) (a d : ℕ → R) :
    φ ∘ cp a d = cp (φ ∘ a) (φ ∘ d) := by
  funext n
  simp only [cp, Function.comp_apply, map_sum, map_mul, map_natCast]
  apply sum_congr rfl
  intro k hk
  rw [← map_pw]
  rfl



/-- The EGF coefficients of the derivative of $xC(x)$. -/
def lD (c : ℕ → R) (n : ℕ) : R := (n + 1) * c n

def eO (c a : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => pr a (lD c) n

lemma eO_causal (c : ℕ → R) : Cs.IsCausal (eO c) := by
  intro n a b h
  cases n with
  | zero => rfl
  | succ n =>
    apply pr_congr
    · exact fun k hk => h k (by omega)
    · intro k hk; rfl

/-- Integral EGF exponential $\exp(xC(x))$, defined without division. -/
def eS (c : ℕ → R) : ℕ → R :=
  Cs.fP (eO c) 0

lemma eS_zero (c : ℕ → R) : eS c 0 = 1 := by
  exact Cs.fP_eq _ (eO_causal c) 0 0

lemma eS_succ (c : ℕ → R) (n : ℕ) :
    eS c (n + 1) = pr (eS c) (lD c) n := by
  exact Cs.fP_eq _ (eO_causal c) 0 (n + 1)

lemma eS_congr (a b : ℕ → R) (n : ℕ) (h : ∀ k < n, a k = b k) :
    eS a n = eS b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [eS_zero, eS_zero]
    | succ n =>
      rw [eS_succ, eS_succ]
      apply pr_congr
      · intro k hk
        apply ih k (by omega)
        intro j hj
        exact h j (hj.trans (by omega))
      · intro k hk
        simp only [lD]
        rw [h k (by omega)]

lemma map_eS {S : Type*} [CommRing S] (φ : R →+* S) (c : ℕ → R) :
    φ ∘ eS c = eS (φ ∘ c) := by
  funext n
  change φ (eS c n) = eS (φ ∘ c) n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [eS_zero]
    | succ n =>
      rw [eS_succ, eS_succ]
      change (φ ∘ pr (eS c) (lD c)) n = _
      rw [map_pr]
      apply pr_congr
      · exact fun k hk => ih k (by omega)
      · intro k hk
        simp [lD, Function.comp_apply]

lemma jt_lD (c : ℕ → ℚ) :
    jt (derivative ℚ (X * qe c)) = lD c := by
  funext n
  rw [jt_derivative]
  change jt (X * qe c) (n + 1) = _
  rw [jt_X_mul_succ, jt_qe]
  rfl

/-- Identification of the division-free exponential with the rational exponential series. -/
theorem jt_exp_X_qe (c : ℕ → ℚ) :
    jt ((exp ℚ).subst (X * qe c)) = eS c := by
  let G : ℚ⟦X⟧ := X * qe c
  let E : ℚ⟦X⟧ := (exp ℚ).subst G
  have hG0 : G.constantCoeff = 0 := by simp [G]
  have hG : HasSubst G := HasSubst.of_constantCoeff_zero' hG0
  have hd : derivative ℚ E = E * derivative ℚ G := by
    dsimp [E]
    rw [derivative_subst hG, derivative_exp]
  have he0 : jt E 0 = 1 := by
    rw [jt_zero]
    exact (constantCoeff_subst_of_zero (exp ℚ) G hG0).trans (by simp)
  have hr (n : ℕ) : jt E (n + 1) = pr (jt E) (lD c) n := by
    change shift (jt E) n = _
    rw [← jt_derivative, hd, jt_pr]
    change pr (jt E) (jt (derivative ℚ (X * qe c))) n = _
    rw [jt_lD]
  funext n
  change jt E n = eS c n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [he0, eS_zero]
    | succ n =>
      rw [hr, eS_succ]
      apply pr_congr
      · exact fun k hk => ih k (by omega)
      · intro k hk; rfl

lemma qe_eS (c : ℕ → ℚ) :
    qe (eS c) = (exp ℚ).subst (X * qe c) := by
  apply jt_injective
  rw [jt_qe, jt_exp_X_qe]

lemma egf_pw (b : ℕ → ℤ) (k : ℕ) : egf (pw b k) = egf b ^ k := by
  apply jt_injective
  rw [jt_egf, jt_pow, jt_egf, map_pw]

lemma egf_cp (a d : ℕ → ℤ) :
    egf (cp a d) = (egf a).subst (X * egf d) := by
  change qe (Int.castRingHom ℚ ∘ cp a d) =
    (qe (Int.castRingHom ℚ ∘ a)).subst (X * qe (Int.castRingHom ℚ ∘ d))
  rw [map_cp, qe_cp]

lemma egf_eS (c : ℕ → ℤ) :
    egf (eS c) = (exp ℚ).subst (X * egf c) := by
  change qe (Int.castRingHom ℚ ∘ eS c) =
    (exp ℚ).subst (X * qe (Int.castRingHom ℚ ∘ c))
  rw [map_eS, qe_eS]


lemma cp_zero (a d : ℕ → R) : cp a d 0 = a 0 := by
  simp [cp, pw, uS]

/-- The auxiliary source operator on integral EGF coefficients. -/
def aO (r : ℕ) (b : ℕ → R) : ℕ → R :=
  cp (eS (pw b 3)) (pw b r)

/-- A coefficient of the source operator uses only strictly earlier input coefficients. -/
theorem aO_causal (r : ℕ) : Cs.IsCausal (aO r (R := R)) := by
  intro n a b h
  unfold aO cp
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  cases k with
  | zero => simp [pw, eS_zero]
  | succ k =>
    have ho : eS (pw a 3) (k + 1) = eS (pw b 3) (k + 1) := by
      apply eS_congr
      intro i hi
      apply pw_congr
      intro j hj
      exact h j (lt_of_le_of_lt hj (lt_of_lt_of_le hi hkn))
    have hi : pw (pw a r) (k + 1) (n - (k + 1)) =
        pw (pw b r) (k + 1) (n - (k + 1)) := by
      apply pw_congr
      intro i hi
      apply pw_congr
      intro j hj
      apply h
      omega
    rw [ho, hi]

end Hurwitz

namespace Source
open Hurwitz PowerSeries

/-- An integral auxiliary fixed point for the complementary-exponent family. -/
def b (r : ℕ) : ℕ → ℤ := Cs.fP (aO r) 0

lemma b_fixed (r : ℕ) : aO r (b r) = b r := by
  funext n
  exact (Cs.fP_eq _ (aO_causal r) 0 n).symm

/-- EGF coefficients of the normalized source solution. -/
def a (r : ℕ) : ℕ → ℤ := eS (pw (b r) 3)

lemma b_zero (r : ℕ) : b r 0 = 1 := by
  rw [← congrFun (b_fixed r) 0]
  exact (cp_zero _ _).trans (eS_zero _)

lemma generating_function (r : ℕ) :
    egf (a r) = (exp ℚ).subst (X * egf (b r) ^ 3) := by
  rw [a, egf_eS, egf_pw]

lemma auxiliary_function (r : ℕ) :
    egf (b r) = (egf (a r)).subst (X * egf (b r) ^ r) := by
  conv_lhs => rw [← b_fixed r]
  change egf (cp (a r) (pw (b r) r)) = _
  rw [egf_cp, egf_pw]

/-- The constructed integer EGF satisfies the original source equation. -/
theorem original (r s : ℕ) (hrs : r + s = 3) : Original r s (egf (a r)) := by
  apply auxiliary_original (B := egf (b r))
  · simpa [← jt_zero, jt_egf, Function.comp_apply] using
      congrArg (Int.castRingHom ℚ) (b_zero r)
  · exact auxiliary_function r
  · rw [hrs]
    exact generating_function r

end Source

lemma isGeneratingSequence_iff (c : ℕ → ℤ) :
    IsGeneratingSequence c ↔ Original 2 1 (egf c) := by
  simp only [IsGeneratingSequence, Original, pow_one]

lemma constructed_spec : IsGeneratingSequence (Source.a 2) :=
  (isGeneratingSequence_iff _).2 (Source.original 2 1 rfl)

end OMA.A368630

open PowerSeries OMA.A368630 in
theorem OMA.solution : type_of% @OeisA368630.a_4 := by
  have hs : OeisA368630.IsGeneratingSequence OeisA368630.a :=
    Classical.epsilon_spec ⟨Source.a 2, constructed_spec⟩
  have h1 := congrArg (coeff 1) hs.2
  rw [Hurwitz.coeff_subst_X_mul, Hurwitz.coeff_subst_X_mul] at h1
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
    constantCoeff_inv, hs.1] at h1
  have hi : coeff 1 ((OeisA368630.egf OeisA368630.a)⁻¹) = -1 := by
    have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel
      (OeisA368630.egf OeisA368630.a) (by rw [hs.1]; norm_num))
    rw [coeff_one_mul] at h
    norm_num [constantCoeff_inv, hs.1, h1] at h
    linarith
  have h2 := congrArg (coeff 2) hs.2
  rw [Hurwitz.coeff_subst_X_mul, Hurwitz.coeff_subst_X_mul] at h2
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
    coeff_one_pow, constantCoeff_inv, hs.1, h1, hi] at h2
  have hf2 : coeff 2 (OeisA368630.egf OeisA368630.a) = 7 / 2 := by linarith
  have hi2 : coeff 2 ((OeisA368630.egf OeisA368630.a)⁻¹) = -(5 / 2) := by
    have h := congrArg (coeff 2) (PowerSeries.mul_inv_cancel
      (OeisA368630.egf OeisA368630.a) (by rw [hs.1]; norm_num))
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
      constantCoeff_inv, hs.1, h1, hi, hf2] at h
    linarith
  have hi22 : coeff 2 (((OeisA368630.egf OeisA368630.a)⁻¹) ^ 2) = -4 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
      constantCoeff_inv, hs.1, hi, hi2]
  have h3 := congrArg (coeff 3) hs.2
  rw [Hurwitz.coeff_subst_X_mul, Hurwitz.coeff_subst_X_mul] at h3
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
    coeff_one_pow, constantCoeff_inv, hs.1, h1, hi, hf2, hi22] at h3
  have hf3 : coeff 3 (OeisA368630.egf OeisA368630.a) = 68 / 3 := by linarith
  have hi3 : coeff 3 ((OeisA368630.egf OeisA368630.a)⁻¹) = -(50 / 3) := by
    have h := congrArg (coeff 3) (PowerSeries.mul_inv_cancel
      (OeisA368630.egf OeisA368630.a) (by rw [hs.1]; norm_num))
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
      constantCoeff_inv, hs.1, h1, hi, hf2, hi2, hf3] at h
    linarith
  have h4 := congrArg (coeff 4) hs.2
  rw [Hurwitz.coeff_subst_X_mul, Hurwitz.coeff_subst_X_mul] at h4
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff, pow_succ,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    constantCoeff_inv, hs.1, h1, hi, hf2, hi2, hf3, hi3] at h4
  norm_num [OeisA368630.egf] at h4
  exact_mod_cast (show (OeisA368630.a 4 : ℚ) = 4933 by linarith)

import OMAStatements.S_oeis_a230368
namespace OMA.Proof230368

def alpha : GaussianInt := ⟨1,1⟩
lemma scalar_dvd (d : ℕ) (z : GaussianInt) :
    (d : GaussianInt) ∣ z ↔ (d : ℤ) ∣ z.re ∧ (d : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    constructor
    · refine ⟨q.re, ?_⟩
      simp [Zsqrtd.re_mul]
    · refine ⟨q.im, ?_⟩
      simp [Zsqrtd.im_mul]
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r,i⟩, ?_⟩
    ext <;> simp_all [Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma sup_scalar (z : GaussianInt) (hz : z ≠ 0) :
    sSup {d : ℕ | (d : GaussianInt) ∣ z} = Int.gcd z.re z.im := by
  let D := Int.gcd z.re z.im
  have Dpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro heq
    have hr := Int.gcd_dvd_left z.re z.im
    have hi := Int.gcd_dvd_right z.re z.im
    change (D : ℤ) ∣ z.re at hr
    change (D : ℤ) ∣ z.im at hi
    rw [heq] at hr hi
    simp only [Nat.cast_zero, zero_dvd_iff] at hr hi
    apply hz
    ext <;> simp_all
  have hg : IsGreatest {d : ℕ | (d : GaussianInt) ∣ z} D := by
    constructor
    · apply (scalar_dvd D z).2
      exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩
    · intro d hd
      apply Nat.le_of_dvd Dpos
      exact Int.dvd_gcd ((scalar_dvd d z).1 hd).1 ((scalar_dvd d z).1 hd).2
  exact hg.csSup_eq

lemma alpha_four : alpha^4 = (-4 : GaussianInt) := by
  norm_num [alpha, pow_succ, Zsqrtd.ext_iff]

lemma alpha_pow (q r : ℕ) :
    alpha^(4*q+r) = (((-4:ℤ)^q : ℤ) : GaussianInt) * alpha^r := by
  rw [pow_add, pow_mul, alpha_four]
  norm_cast

lemma gcd_one_of_relation (z : GaussianInt)
    (h : z.re - z.im = -1 ∨ z.re = -1 ∨ z.re + z.im = -1) :
    Int.gcd z.re z.im = 1 := by
  have hr := Int.gcd_dvd_left z.re z.im
  have hi := Int.gcd_dvd_right z.re z.im
  have hd : ((Int.gcd z.re z.im : ℕ) : ℤ) ∣ (-1 : ℤ) := by
    rcases h with h | h | h
    · simpa [h] using dvd_sub hr hi
    · simpa [h] using hr
    · simpa [h] using dvd_add hr hi
  have hn : Int.gcd z.re z.im ∣ 1 := by
    simpa using (Int.natCast_dvd.mp hd)
  exact Nat.dvd_one.mp hn

lemma small_residue (q r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    let z := alpha^(4*q+r)-1
    z.re - z.im = -1 ∨ z.re = -1 ∨ z.re + z.im = -1 := by
  rcases hr with rfl | rfl | rfl
  all_goals rw [alpha_pow]
  all_goals simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
    Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    alpha, pow_succ, pow_zero, Zsqrtd.re_zero, Zsqrtd.im_zero]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp

lemma alpha_pow_four_ne (n : ℕ) (hn : 0 < n) : (-4 : ℤ)^n ≠ 1 := by
  intro h
  have hA : ((-4 : ℤ)^n).natAbs = 4^n := by simp
  rw [h] at hA
  have hbig : 1 < (4:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  norm_num at hA
  omega

lemma four_case (n : ℕ) (hn : 0 < n) :
    sSup {d : ℕ | (d : GaussianInt) ∣ alpha^(4*n)-1} = ((-4:ℤ)^n-1).natAbs := by
  have hpow : alpha^(4*n) = (((-4:ℤ)^n : ℤ) : GaussianInt) := by
    simpa using alpha_pow n 0
  rw [hpow]
  have hnz : ((((-4:ℤ)^n : ℤ) : GaussianInt) - 1) ≠ 0 := by
    intro h
    have hh := congrArg Zsqrtd.re h
    change (-4:ℤ)^n - 1 = 0 at hh
    have : (-4:ℤ)^n = 1 := sub_eq_zero.mp hh
    exact alpha_pow_four_ne n hn this
  rw [sup_scalar _ hnz]
  change Int.gcd ((-4:ℤ)^n - 1) 0 = ((-4:ℤ)^n - 1).natAbs
  simp

lemma other_case (n : ℕ) (hn : ¬ 4 ∣ n) :
    sSup {d : ℕ | (d : GaussianInt) ∣ alpha^n-1} = 1 := by
  have hr : n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by
    have hlt := Nat.mod_lt n (by decide : 0 < 4)
    have hne : n%4 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
    omega
  have hnrepr : n = 4*(n/4)+n%4 := by omega
  have hh := small_residue (n/4) (n%4) hr
  rw [← hnrepr] at hh
  have hgc := gcd_one_of_relation (alpha^n-1) hh
  have hnz : alpha^n-1 ≠ 0 := by
    intro h
    rw [h] at hgc
    simp at hgc
  rw [sup_scalar _ hnz, hgc]

end OMA.Proof230368
theorem OMA.solution : type_of% @OMA.S_oeis_a230368.main := by
  constructor
  · intro n hn
    simpa [OMA.S_oeis_a230368.a, OMA.Proof230368.alpha] using
      OMA.Proof230368.four_case n hn
  · intro n hn hfour
    simpa [OMA.S_oeis_a230368.a, OMA.Proof230368.alpha] using
      OMA.Proof230368.other_case n hfour
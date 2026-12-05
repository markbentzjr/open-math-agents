import OMAStatements.S_mo_172341

namespace SeparatedExample

def gen (q : Nat.Primes) : ℚ := 1 / (q.val : ℚ)

def group : Submodule ℤ ℚ := Submodule.span ℤ (Set.range gen)

lemma gen_mem (q : Nat.Primes) : gen q ∈ group := Submodule.subset_span ⟨q, rfl⟩

lemma int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hi
  by_cases e : I = ⊥
  · subst I
    apply le_antisymm _ bot_le
    intro x hx
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx (2*x))
    change x = 0
    rcases hu with h | h <;> nlinarith [sq_nonneg x]
  · let := hi.isMaximal_of_ne_bot e
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma prime_presentation (I : Ideal ℤ) (h : I.IsMaximal) :
    ∃ p : Nat.Primes, I = Ideal.span {(p.val : ℤ)} := by
  let := h
  refine ⟨⟨I.absNorm, (Int.prime_absNorm _).mpr ?_⟩, (Int.ideal_span_absNorm_eq_self _).symm⟩
  exact (Ideal.prime_iff_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int I)).mpr h.isPrime

def ball (p : ℕ) [Fact p.Prime] (r : ℚ) (hr : 0 ≤ r) : Submodule ℤ ℚ where
  carrier := {x | padicNorm p x ≤ r}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, padicNorm.zero] using hr
  add_mem' ha hb := padicNorm.nonarchimedean.trans (max_le ha hb)
  smul_mem' z x hx := by
    change padicNorm p (z • x) ≤ r
    rw [zsmul_eq_mul, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int z)).trans hx

lemma norm_same (p : Nat.Primes) : padicNorm p.val (gen p) = p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  simp only [gen, padicNorm.div, padicNorm.one, padicNorm.padicNorm_p_of_prime, div_inv_eq_mul,
    one_mul]

lemma norm_other {p q : Nat.Primes} (h : p ≠ q) : padicNorm p.val (gen q) = 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Fact q.val.Prime := ⟨q.property⟩
  simp only [gen, padicNorm.div, padicNorm.one,
    padicNorm.padicNorm_of_prime_of_ne (Subtype.coe_ne_coe.mpr h), div_one]

lemma norm_bound (p : Nat.Primes) {x : ℚ} (hx : x ∈ group) : padicNorm p.val x ≤ p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  apply (show group ≤ ball p.val p.val (by positivity) from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨q, rfl⟩
  change padicNorm p.val (gen q) ≤ p.val
  rcases eq_or_ne p q with rfl | h
  · exact (norm_same _).le
  · rw [norm_other h]
    exact_mod_cast p.property.one_le

lemma nonfinite : ¬ Module.Finite ℤ group := by
  classical
  intro hf
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Module.Finite.iff_fg.mp hf)
  have hinj : Function.Injective gen := by
    intro a b hab
    apply Subtype.ext
    have heq : (a.val : ℚ) = b.val := by simpa [gen, one_div] using hab
    exact_mod_cast heq
  have hfin := s.finite_toSet.preimage hinj.injOn
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset hfin.toFinset
  have hps : gen p ∉ s := fun h => hp (hfin.mem_toFinset.mpr h)
  let : Fact p.val.Prime := ⟨p.property⟩
  have hle : Submodule.span ℤ (s : Set ℚ) ≤ ball p.val 1 (by norm_num) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨q, rfl⟩ := hs hx
    exact (norm_other (p := p) (q := q) (fun e => hps (e ▸ hx))).le
  have hg : gen p ∈ Submodule.span ℤ (s : Set ℚ) := he ▸ gen_mem p
  have hbad : padicNorm p.val (gen p) ≤ 1 := hle hg
  rw [norm_same] at hbad
  exact (not_le.mpr p.property.one_lt) (by exact_mod_cast hbad)

lemma separated (p : Nat.Primes) : IsHausdorff (Ideal.span {(p.val : ℤ)}) group := by
  let : Fact p.val.Prime := ⟨p.property⟩
  constructor
  intro x hx
  apply Subtype.ext
  change (x : ℚ) = 0
  by_contra hn
  have hnorm := lt_of_le_of_ne (padicNorm.nonneg (p := p.val) (x : ℚ))
    (Ne.symm (padicNorm.nonzero hn))
  have hpos : 0 < (p.val : ℚ) := by exact_mod_cast p.property.pos
  obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one (div_pos hnorm hpos)
    (padicNorm.padicNorm_p_lt_one p.property.one_lt)
  have hmem := SModEq.zero.mp (hx n)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  have hev := congrArg (fun a : group => (a : ℚ)) hy
  change (((p.val : ℤ) ^ n) • (y : ℚ)) = (x : ℚ) at hev
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] at hev
  have hpow (k : ℕ) : padicNorm p.val ((p.val : ℚ)^k) = (padicNorm p.val p.val)^k := by
    induction k with
    | zero => simp only [pow_zero, padicNorm.one]
    | succ k ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]
  have hb : padicNorm p.val (x : ℚ) ≤ (padicNorm p.val p.val)^n * (p.val : ℚ) := by
    rw [← hev, padicNorm.mul, hpow]
    exact mul_le_mul_of_nonneg_left (norm_bound p y.property)
      (pow_nonneg (padicNorm.nonneg _) n)
  exact (not_lt.mpr hb) ((lt_div_iff₀ hpos).mp hlt)

lemma residue_rep (p : Nat.Primes) {x : ℚ} (hx : x ∈ group) :
    ∃ k : ℤ, ∃ y ∈ group, x = k • gen p + (p.val : ℤ) • y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    rcases eq_or_ne p q with rfl | h
    · exact ⟨1, 0, group.zero_mem, by simp⟩
    · have hc : IsCoprime (p.val : ℤ) (q.val : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes p.property q.property).mpr
          (Subtype.coe_ne_coe.mpr h))
      obtain ⟨a,b,hab⟩ := hc
      refine ⟨0, a • gen q + b • gen p, group.add_mem (group.smul_mem _ (gen_mem q))
        (group.smul_mem _ (gen_mem p)), ?_⟩
      have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.property.ne_zero
      have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
      have eqr : (a : ℚ) * p.val + b * q.val = 1 := by exact_mod_cast hab
      simp only [zero_smul, zero_add, zsmul_eq_mul, Int.cast_natCast, gen]
      field_simp
      linear_combination -eqr
  | zero => exact ⟨0, 0, group.zero_mem, by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨k,y,hy,ey⟩ := ia
    obtain ⟨l,z,hz,ez⟩ := ib
    exact ⟨k+l,y+z,group.add_mem hy hz, by rw [ey, ez, add_smul, smul_add]; abel⟩
  | smul z x hx ih =>
    obtain ⟨k,y,hy,ey⟩ := ih
    exact ⟨z*k,z • y,group.smul_mem _ hy, by rw [ey,smul_add, mul_smul, smul_comm z (p.val : ℤ)]⟩

lemma finite_residue (p : Nat.Primes) :
    Module.Finite (ℤ ⧸ Ideal.span {(p.val : ℤ)})
      (group ⧸ Ideal.span {(p.val : ℤ)} • (⊤ : Submodule ℤ group)) := by
  classical
  let N := Ideal.span {(p.val : ℤ)} • (⊤ : Submodule ℤ group)
  let g : group := ⟨gen p, gen_mem p⟩
  have : Module.Finite ℤ (group ⧸ N) := by
    apply Module.finite_def.mpr
    refine ⟨{N.mkQ g}, ?_⟩
    rw [Finset.coe_singleton, Submodule.eq_top_iff']
    intro t
    obtain ⟨x,rfl⟩ := N.mkQ_surjective t
    obtain ⟨k,y,hy,e⟩ := residue_rep p x.property
    let z : group := ⟨y,hy⟩
    have ex : x = k • g + (p.val : ℤ) • z := Subtype.ext e
    have hn : (p.val : ℤ) • z ∈ N := by
      dsimp [N]
      rw [Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    have hz : N.mkQ ((p.val : ℤ) • z) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hn
    apply Submodule.mem_span_singleton.mpr
    exact ⟨k, by rw [ex, map_add, hz, add_zero, map_smul]⟩
  exact Module.Finite.of_restrictScalars_finite ℤ _ _

end SeparatedExample

theorem OMA.solution : type_of% @OMA.S_mo_172341.main := by
  intro H
  let : IsJacobsonRing ℤ := SeparatedExample.int_jacobson
  apply SeparatedExample.nonfinite
  apply H ℤ SeparatedExample.group
  · intro m hm
    obtain ⟨p,rfl⟩ := SeparatedExample.prime_presentation m hm
    exact SeparatedExample.separated p
  · intro m hm
    obtain ⟨p,rfl⟩ := SeparatedExample.prime_presentation m hm
    exact SeparatedExample.finite_residue p

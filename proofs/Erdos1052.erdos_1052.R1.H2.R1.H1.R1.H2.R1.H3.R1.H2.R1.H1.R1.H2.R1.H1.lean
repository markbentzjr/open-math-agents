import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Fermat

-- Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1
-- uses note #255004
-- Credit: @xlh1551 (note #255004 certificates and supplier classification), assembled and verified by @7fff-zip
-- Module UnitaryFermatCore
/-! The unique odd prime which repeats to an odd exponent and is two modulo three
must divide the Fermat number selected by the two-adic valuation of v₂(n).
The balance and prime-source lemmas used here are due to @adammcarter. -/
namespace UnitaryFermatCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem core_forces {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz2 : z ≠ 2) (hc : z%3=2) (he : Odd e) (hm : 0 < m)
    (E : (2^m+1)*(1+z^e)*∏ p ∈ P,(p+1) = 2^(m+1)*z^e*∏ p ∈ P,p) :
    Even m ∧ z ∣ 2^(2^(m.factorization 2))+1 ∧ z ≠ 17 ∧ z ≠ 257 ∧ z ≠ 641 := by
  let F := 2^(2^(m.factorization 2))+1
  have hK := prime_dvd_prime_pow (e:=e) hz
  have nz {p : ℕ} (hh : p ≠ z) : p ∉ ({z}:Finset ℕ) := by simpa using hh
  obtain ⟨s1,s2,_,_,_,_,s7,s8⟩ := facts hP hK E
  have hz1 : z+1 ∣ 1+z^e := by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow z 1
  have hz3 : 3 ∣ 1+z^e := (show 3 ∣ z+1 by omega).trans hz1
  have no9 : ¬9 ∣ (2^m+1)*(1+z^e)*∏ p ∈ P,(p+1) :=
    S_sq hP hK E Nat.prime_three (by decide) (nz (by omega))
  have ban {p : ℕ} (hp : p ∈ P) : ¬3 ∣ p+1 :=
    s8 3 Nat.prime_three (by decide) (nz (by omega)) hz3 p hp
  have ev : Even m := by
    by_contra h
    have h3 := three_dvd_two_pow_add_one (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h))
    exact no9 ((Nat.mul_dvd_mul h3 hz3).mul_right _)
  have hm2 : 2 ∣ m := even_iff_two_dvd.mp ev
  have hr : 0 < m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hm.ne' hm2
  have hde : 2 ∣ 2^(m.factorization 2) := dvd_pow_self _ hr.ne'
  obtain ⟨k,hk⟩ := hde
  have f3 : F%3=2 := by
    dsimp [F]
    rw [hk,pow_mul]
    have h4 := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    simpa [one_pow,Nat.ModEq] using h4.add (Nat.ModEq.refl 1)
  obtain ⟨p,pp,pf,pc⟩ := exists_prime_mod3 F f3
  have fd : F ∣ 2^m+1 := by
    have odd : Odd (m / 2^(m.factorization 2)) :=
      Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hm.ne' (even_iff_two_dvd.mp h))
    have hd := odd.nat_add_dvd_pow_add_pow (2^(2^(m.factorization 2))) 1
    rw [one_pow,← pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at hd
    exact hd
  have p2 : p ≠ 2 := by
    intro hp
    have hd := hp ▸ pf.trans fd
    have := dvd_pow_self 2 hm.ne'
    omega
  have pz : p=z := by
    by_contra hh
    exact ban (s2 p pp p2 (nz hh) (pf.trans fd)) (by omega)
  refine ⟨ev,pz ▸ pf,?_,?_,?_⟩
  · rintro rfl
    exact no9 (((show 9 ∣ 17+1 by decide).trans hz1).mul_left _ |>.mul_right _)
  · rintro rfl
    have p43 := s7 43 (by decide) (by decide) (nz (by decide)) ((show 43 ∣ 257+1 by decide).trans hz1)
    have p11 := s1 11 (by decide) (by decide) (nz (by decide)) 43 p43 (by decide)
    exact ban p11 (by decide)
  · rintro rfl
    have p107 := s7 107 (by decide) (by decide) (nz (by decide)) ((show 107 ∣ 641+1 by decide).trans hz1)
    exact ban p107 (by decide)

theorem fermat_core {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (hc : z%3=2) (he : Odd (n.factorization z)) :
    Even (padicValNat 2 n) ∧ z ∣ 2^(2^((padicValNat 2 n).factorization 2))+1 ∧
      z ≠ 17 ∧ z ≠ 257 ∧ z ≠ 641 := by
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' hs
  have z2 := ((hs z).mpr rfl).2.1
  obtain ⟨hp,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) z2 simple
  have two := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  simpa only [Nat.factorization_def n Nat.prime_two] using core_forces hp hz z2 hc he two E

/-- If r < 2100 divides a Fermat number then its multiplicative order divides 2048. -/
private theorem bounded_order {z s : ℕ} (hz : z.Prime) (z2 : z ≠ 2) (small : z<2100)
    (hd : z ∣ 2^(2^s)+1) : 2^2048 % z = 1 := by
  letI : Fact z.Prime := ⟨hz⟩
  have twon : (2 : ZMod z) ≠ 0 := by
    intro hh
    have h := (ZMod.natCast_eq_zero_iff 2 z).mp hh
    exact z2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have neg := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at neg
  have powone : (2 : ZMod z)^(2^(s+1)) = 1 := by
    rw [pow_succ,pow_mul]
    have hn : (2 : ZMod z)^(2^s) = -1 := by linear_combination neg
    rw [hn]; ring
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one powone)
  have hfermat : (2 : ZMod z)^(z-1) = 1 := by
    have hh := congrArg (fun v : (ZMod z)ˣ => (v : ZMod z)) (pow_card_eq_one (x:=Units.mk0 2 twon))
    simpa [ZMod.card_units_eq_totient,Nat.totient_prime hz] using hh
  have bound := Nat.le_of_dvd (by have := hz.two_le; omega : 0< z-1) (orderOf_dvd_of_pow_eq_one hfermat)
  rw [hj] at bound
  have jl : j ≤ 11 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤ j by omega)
    omega
  have dv : orderOf (2 : ZMod z) ∣ 2048 := hj ▸ pow_dvd_pow 2 jl
  have result := orderOf_dvd_iff_pow_eq_one.mp dv
  have eq : ((2^2048 : ℕ) : ZMod z) = ((1 : ℕ) : ZMod z) := by push_cast; exact result
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hz.one_lt] using hmod

private theorem table : ∀ q : Fin 2100, q.val%6=5 → 2^2048 % q.val = 1 →
    q.val=5 ∨ q.val=17 ∨ q.val=257 ∨ q.val=641 := by decide +kernel

theorem fermat_factor_below {z s : ℕ} (hz : z.Prime) (z2 : z ≠ 2) (hc : z%3=2)
    (small : z<2100) (hd : z ∣ 2^(2^s)+1) : z=5 ∨ z=17 ∨ z=257 ∨ z=641 := by
  have ho := Nat.odd_iff.mp (hz.odd_of_ne_two z2)
  exact table ⟨z,small⟩ (by change z%6=5; omega) (bounded_order hz z2 small hd)

theorem below_2100 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) (hc : z%3=2) (he : Odd (n.factorization z))
    (small : z<2100) : z=5 := by
  obtain ⟨_,hd,a,b,c⟩ := fermat_core h hz hs hc he
  have z2 := ((hs z).mpr rfl).2.1
  have odd := Nat.odd_iff.mp (hz.odd_of_ne_two z2)
  have hits := table ⟨z,small⟩ (by change z%6=5; omega) (bounded_order hz z2 small hd)
  simpa [a,b,c] using hits

end UnitaryFermatCore

-- Module OddFiveSeedBalance
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- At an odd exponent of the repeated five, both binomial components together
are squarefree, including at the exceptional primes two and five. -/
theorem joint_squarefree {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      Squarefree ((4^t+1)*(5^(n.factorization 5)+1)) := by
  let m := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨hP,h5,E⟩ := setup h hs
  change (2^m+1)*(1+5^e)*_ = _ at E
  have d3 : 3∣1+5^e := (show 3∣5+1 by decide).trans (by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow 5 1)
  obtain ⟨_,s2,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  obtain ⟨ev,fermat,_⟩ := UnitaryFermatCore.fermat_core h Nat.prime_five hs (by decide) he
  have twod := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at twod
  have mp : 0< m := twod
  have hfac := Nat.ordProj_mul_ordCompl_eq_self m 2
  have od : Odd (m / 2^(m.factorization 2)) := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp h))
  have oddmul := od.nat_add_dvd_pow_add_pow (2^(2^(m.factorization 2))) 1
  rw [one_pow,← pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at oddmul
  have seed5 : 5∣2^m+1 := fermat.trans oddmul
  let t := m/2
  have m2 : m=2*t := by have := Nat.even_iff.mp ev; dsimp [m,t] at *; omega
  have ho : Odd t := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have hmk : m=4*k := by omega
    rw [hmk,pow_mul] at seed5
    have hmod := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k).add (Nat.ModEq.refl 1)
    simp only [one_pow,Nat.ModEq] at hmod
    omega
  have bt : 2^m=4^t := by rw [m2,pow_mul]; rfl
  have ht5 : ¬5∣t := by
    rintro ⟨j,hj⟩
    have jo : Odd j := ho.of_dvd_nat (show j ∣ t from ⟨5,hj.trans (Nat.mul_comm _ _)⟩)
    have hd := jo.nat_add_dvd_pow_add_pow (4^5) 1
    rw [one_pow,←pow_mul,←hj,←bt] at hd
    have p41 := s2 41 (by decide) (by decide) (by decide) ((show 41∣4^5+1 by decide).trans hd)
    exact s8 3 Nat.prime_three (by decide) (by decide) d3 41 p41 (by decide)
  refine ⟨t,m2,ho,ht5,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p pp bad
  change p*p ∣ (4^t+1)*(5^e+1) at bad
  by_cases two : p=2
  · subst p
    have tpos : t≠0 := by omega
    have h4 := dvd_pow_self 4 tpos
    have h5mod := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    have hx := (show 4^t+1 ≡ 1 [MOD 4] by change (4^t+1)%4=1%4; omega).mul (h5mod.add (Nat.ModEq.refl 1))
    simp only [one_pow,Nat.ModEq] at hx
    omega
  by_cases five : p=5
  · subst p
    obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=4) ho
    change Q%5=t%5 at M
    have en : e≠0 := by have := Nat.odd_iff.mp he; dsimp [e]; omega
    have hf : ¬5∣5^e+1 := by have := dvd_pow_self 5 en; omega
    have c : Nat.Coprime (5*5) (5^e+1) := (Nat.prime_five.coprime_iff_not_dvd.mpr hf).mul_left (Nat.prime_five.coprime_iff_not_dvd.mpr hf)
    have dv := c.dvd_of_dvd_mul_right bad
    omega
  · apply S_sq hP (hK5 _) E pp two (by simpa using five)
    rw [bt,Nat.add_comm 1 (5^e)]
    exact bad.mul_right _
end OddFiveSeeds

-- Module OddFiveSeedArithmetic
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

private theorem frobenius {p : ℕ} (hp : p.Prime) (x : ZMod p) : x^p=x := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : x=0
  · simp [h,hp.ne_zero]
  have u := pow_card_eq_one (x:=Units.mk0 x h)
  have hh := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) u
  have flt : x^(p-1)=1 := by simpa [ZMod.card_units_eq_totient,Nat.totient_prime hp] using hh
  calc x^p = x^((p-1)+1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
       _ = x := by rw [pow_succ,flt,one_mul]

/-- An odd exponent is coprime to a squarefree binomial seed. -/
theorem exponent_coprime {b u : ℕ} (odd : Odd u) (sq : Squarefree (b^u+1)) :
    u.Coprime (b^u+1) := by
  apply Nat.coprime_of_dvd
  intro p pp pu ps
  have po := odd.of_dvd_nat pu
  obtain ⟨k,hk⟩ := pu
  let A := b^k
  have he : b^u=A^p := by dsimp [A]; rw [hk,Nat.mul_comm p k,pow_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ps
  rw [he] at hz
  push_cast at hz
  rw [frobenius pp] at hz
  have pa : p ∣ A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=A) po
  have MM : Q ≡ p [MOD p] := Nat.ModEq.of_dvd pa M
  have pq : p ∣ Q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using MM)
  apply Nat.squarefree_iff_prime_squarefree.mp sq p pp
  rw [he,Nat.add_comm (A^p) 1,H]
  exact Nat.mul_dvd_mul pa pq

theorem odd_prime_factor {x : ℕ} (large : 2< x) (sq : Squarefree x) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣x := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨k,hk⟩|⟨p,pp,px,po⟩
  · have k2 : 2≤ k := by
      by_contra! small
      interval_cases k <;> simp_all
    exact (Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two
      (hk ▸ (show 2^2∣2^k from pow_dvd_pow 2 k2))).elim
  · exact ⟨p,pp,fun eq => by subst p; exact (by decide : ¬Odd 2) po,px⟩

theorem odd_divisor_seed {b u d : ℕ} (hu : Odd u) (hd : d ∣ u) :
    b^d+1 ∣ b^u+1 := by
  obtain ⟨k,hk⟩ := hd
  have ok := hu.of_dvd_nat (show k∣u from ⟨d,hk.trans (Nat.mul_comm _ _)⟩)
  have h := ok.nat_add_dvd_pow_add_pow (b^d) 1
  rwa [one_pow,← pow_mul,← hk] at h

/-- Both seed integers are coprime to their own exponents and to one another. -/
theorem seed_coprimality {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      t.Coprime (4^t+1) ∧ (n.factorization 5).Coprime (5^(n.factorization 5)+1) ∧
      (4^t+1).Coprime (5^(n.factorization 5)+1) := by
  obtain ⟨t,hm,ho,h5,sq⟩ := joint_squarefree h hs he
  refine ⟨t,hm,ho,h5,exponent_coprime ho (sq.squarefree_of_dvd (dvd_mul_right _ _)),
    exponent_coprime he (sq.squarefree_of_dvd (dvd_mul_left _ _)), ?_⟩
  apply Nat.coprime_of_dvd
  intro p pp h1 h2
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pp (Nat.mul_dvd_mul h1 h2)

end OddFiveSeeds

-- Module OddFiveDivisorCount

namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- Each divisor of the exponent is realized as half an exact multiplicative order. -/
def PrimitiveSeeds (b u : ℕ) : Prop :=
  ∀ d : ℕ, d∣u → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^u+1 ∧ orderOf (b:ZMod p)=2*d

theorem divisor_count_le_seed {u b : ℕ} (cover : PrimitiveSeeds b u) :
    u.divisors.card ≤ ((b^u+1).primeFactors.erase 2).card := by
  classical
  let f (d : ℕ) := if hd : d ∣ u then (cover d hd).choose else 0
  have spec {d : ℕ} (hd : d∣u) :
      (f d).Prime ∧ f d ≠ 2 ∧ f d ∣ b^u+1 ∧ orderOf (b:ZMod (f d))=2*d := by
    have eqf : f d = (cover d hd).choose := dif_pos hd
    rw [eqf]
    exact (cover d hd).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro d hd
    obtain ⟨pp,p2,pd,_⟩ := spec (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩⟩
  · intro d hd d' hd' eq
    have a := (spec (Nat.dvd_of_mem_divisors hd)).2.2.2
    have a' := (spec (Nat.dvd_of_mem_divisors hd')).2.2.2
    rw [eq] at a
    omega

/-- The odd factors of a unitary-perfect number spend one factor of two
apiece. An odd exponent at 3 spends a second factor of two. -/
theorem odd_prime_count_le_two_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : Odd (n.factorization 3)) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n := by
  let O := n.primeFactors.erase 2
  let C := fun p : ℕ => 1+p^(n.factorization p)
  have nz := h.2.ne'
  have m3 : 3 ∈ O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by have := Nat.odd_iff.mp h3; omega), nz⟩⟩
  have extra : 4∣C 3 := by
    simpa [C,Nat.add_comm] using h3.nat_add_dvd_pow_add_pow 3 1
  have rest : 2^(O.erase 3).card ∣ ∏ p ∈ O.erase 3,C p := by
    have dv : ∀ p ∈ O.erase 3, 2 ∣ C p := by
      intro p hp
      have mem := Finset.mem_erase.mp (show p∈O from Finset.mem_of_mem_erase hp)
      have odd := (Nat.prime_of_mem_primeFactors mem.2).odd_of_ne_two mem.1
      have op := Nat.odd_iff.mp (show Odd (p^(n.factorization p)) from odd.pow)
      dsimp [C]
      omega
    simpa using Finset.prod_dvd_prod_of_dvd (s:=O.erase 3) (fun _ => (2:ℕ)) C dv
  have split := Nat.mul_dvd_mul extra rest
  rw [Finset.mul_prod_erase O C m3] at split
  have cardEq := Finset.card_erase_add_one m3
  have expEq : 4*2^(O.erase 3).card = 2^(O.card+1) := by
    rw [← cardEq,pow_succ,pow_succ]
    ring
  rw [expEq] at split
  have all := Finset.prod_dvd_prod_of_subset O n.primeFactors C (Finset.erase_subset ..)
  change (∏ p ∈ O,C p) ∣ ∏ p ∈ n.primeFactors,(1+p^n.factorization p) at all
  rw [prod_eq_two_mul h] at all
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠0) nz)).mp (split.trans all)
  rw [Nat.factorization_mul (by decide : 2≠0) nz, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at bound
  change O.card ≤ _
  omega

private theorem seed_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) : q^(n.factorization q)+1 ∣ 2*n := by
  rw [Nat.add_comm,←prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^(n.factorization r)) hq

theorem seed_support_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) :
    ((5^(n.factorization 5)+1).primeFactors.erase 2).card+((4^t+1).primeFactors.erase 2).card
      ≤ padicValNat 2 n := by
  let e := n.factorization 5
  let A := 5^e+1
  let B := 4^t+1
  let S (x : ℕ) := x.primeFactors.erase 2
  obtain ⟨t',hm',_,_,_,_,cop⟩ := seed_coprimality h hs he
  have tt : t'=t := by omega
  subst t'
  have htwo := two_dvd_of_isUnitaryPerfect h
  have five := ((hs 5).mpr rfl).2.2
  have fiveN : 5∣n := (show 5∣5^2 by decide).trans five
  have m5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveN,h.2.ne'⟩
  have a : A ∣ 2*n := seed_dvd h m5
  have b := seed_dvd h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,h.2.ne'⟩)
  rw [Nat.factorization_def n Nat.prime_two,hm,pow_mul] at b
  have take {x p : ℕ} (hx : x∣2*n) (hp : p∈S x) : p∈S n := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    rcases pp.dvd_mul.mp (pd.trans hx) with y|y
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp y)).elim
    · exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,y,h.2.ne'⟩⟩
  have disj : Disjoint (S A) (S B) := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have ma := Nat.mem_primeFactors.mp (Finset.mem_erase.mp ha).2
    have mb := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hb).2
    exact ma.1.not_dvd_one (cop ▸ (Nat.dvd_gcd mb.2.1 ma.2.1))
  have sub : S A ∪ S B ⊆ S n := Finset.union_subset (fun _ hx => take a hx) (fun _ hx => take b hx)
  have d3 : 3∣A := (show 3∣5+1 by decide).trans (by simpa [A,e] using he.nat_add_dvd_pow_add_pow 5 1)
  have s3 := take a (Finset.mem_erase.mpr ⟨(by decide : 3≠2),Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,(show A≠0 from Nat.succ_ne_zero _)⟩⟩)
  have hd3 := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp s3).2
  have pos := Nat.prime_three.factorization_pos_of_dvd h.2.ne' hd3
  have single : n.factorization 3=1 := by
    by_contra! ne
    have p9 := (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr (show 2≤ n.factorization 3 by omega)
    exact (by decide : (3:ℕ)≠5) ((hs 3).mp ⟨Nat.prime_three,by decide,p9⟩)
  calc (S A).card+(S B).card = (S A ∪ S B).card := (Finset.card_union_of_disjoint disj).symm
       _ ≤ (S n).card := Finset.card_le_card sub
       _ ≤ _ := odd_prime_count_le_two_exponent h (by simp [single])

theorem divisor_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) (bin : PrimitiveSeeds 4 t) (quin : PrimitiveSeeds 5 (n.factorization 5)) :
    (n.factorization 5).divisors.card+t.divisors.card ≤ padicValNat 2 n := by
  exact (Nat.add_le_add (divisor_count_le_seed quin) (divisor_count_le_seed bin)).trans
    (seed_support_budget h hs he hm)

end OddFiveSeeds

-- Module OddFivePolynomialTransfer
namespace OddFiveSeeds
open Polynomial

/-- Cancel the geometric factor before taking integer absolute values. -/
theorem eval_divides_plus {b d : ℕ} (hb : 4≤ b) (hd : 0< d) (F : ℤ[X])
    (hf : (X^d-1)*F ∣ X^(2*d)-1) : (F.eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have div := eval_dvd (x:=(b:ℤ)) hf
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at div
  have ident : (b:ℤ)^(2*d)-1 = ((b:ℤ)^d-1)*((b:ℤ)^d+1) := by
    rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [ident] at div
  have gt : 1 < (b:ℤ)^d := one_lt_pow₀ (by exact_mod_cast (show 1< b by omega)) hd.ne'
  have dvdZ := (mul_dvd_mul_iff_left (sub_ne_zero.mpr gt.ne')).mp div
  have dvdAbs := Int.natAbs_dvd_natAbs.mpr dvdZ
  simpa only [←Nat.cast_pow,← Nat.cast_one (R:=ℤ),←Nat.cast_add,Int.natAbs_natCast] using dvdAbs

theorem root_of_eval_prime {b p : ℕ} (F : ℤ[X]) (hp : p∣(F.eval (b:ℤ)).natAbs) :
    (F.map (Int.castRingHom (ZMod p))).IsRoot (b:ZMod p) := by
  have div : (p:ℤ)∣F.eval (b:ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hp)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  have ev := eval_intCast_map (Int.castRingHom (ZMod p)) F (b:ℤ)
  simpa [Polynomial.IsRoot] using ev.trans (show (Int.castRingHom (ZMod p)) (F.eval (b:ℤ))=0 from zero)

end OddFiveSeeds

-- Module OddFiveOrderCongruences
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem order_dvd_pred {b p : ℕ} (pp : p.Prime) (bp : ¬p∣b) :
    orderOf (b:ZMod p) ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nonzero : (b:ZMod p)≠0 := fun eq => bp ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have hu := pow_card_eq_one (x:=Units.mk0 (b:ZMod p) nonzero)
  have z := congrArg (fun a : (ZMod p)ˣ => (a:ZMod p)) hu
  apply orderOf_dvd_of_pow_eq_one
  simpa [ZMod.card_units_eq_totient,Nat.totient_prime pp] using z

private theorem source_residue {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (p5 : p≠5)
    (seed : p∣2^(padicValNat 2 n)+1 ∨ p∣5^(n.factorization 5)+1) :
    n.factorization p=1 ∧ 3∣p-1 := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
  have h5 : p∉({5}:Finset ℕ) := by simpa using p5
  have mem := seed.elim (s2 p pp p2 h5) (fun hd => s7 p pp p2 h5 (by simpa only [Nat.add_comm 1] using hd))
  have pm := Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have d3 : 3∣1+5^(n.factorization 5) := (show 3∣5+1 by decide).trans
    (by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow 5 1)
  have n3 := s8 3 Nat.prime_three (by decide) (by decide) d3 p mem
  have notp : ¬3∣p := fun hv => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hv).symm
  refine ⟨?_,by omega⟩
  by_contra! ne
  exact p5 ((hs p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

/-- Every nontrivial divisor d in the five-seed forces a simple prime
equal to one modulo 6d. -/
theorem five_progression {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (seeds : PrimitiveSeeds 5 (n.factorization 5)) (hd : d∣n.factorization 5) (big : 1< d) :
    ∃ p : ℕ, p.Prime ∧ p∣5^(n.factorization 5)+1 ∧ n.factorization p=1 ∧
      orderOf (5:ZMod p)=2*d ∧ 6*d ∣ p-1 ∧ 6*d+1 ≤ p := by
  obtain ⟨p,pp,p2,pseed,ord⟩ := seeds d hd
  push_cast at ord
  have en : n.factorization 5≠0 := by have := Nat.odd_iff.mp he; omega
  have p5 : p≠5 := by rintro rfl; have := dvd_pow_self 5 en; omega
  have p3 : p≠3 := by
    rintro rfl
    have div := orderOf_dvd_of_pow_eq_one (show (5:ZMod 3)^2=1 by decide)
    rw [ord] at div
    have := Nat.le_of_dvd (by decide : 0<2) div
    omega
  obtain ⟨one,dv3⟩ := source_residue h hs he pp p2 p3 p5 (Or.inr pseed)
  have dd := order_dvd_pred (b:=5) pp (fun pd => p5 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp pd))
  push_cast at dd
  rw [ord] at dd
  have d3 : 3∣5^(n.factorization 5)+1 := (show 3∣5+1 by decide).trans
    (by simpa using he.nat_add_dvd_pow_add_pow 5 1)
  obtain ⟨_,_,_,_,_,cop,_⟩ := seed_coprimality h hs he
  have c : Nat.Coprime 3 (2*d) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h3
    rcases Nat.prime_three.dvd_mul.mp h3 with hh|hh
    · omega
    · exact Nat.prime_three.not_dvd_one (cop ▸ Nat.dvd_gcd (hh.trans hd) d3))
  have full : 6*d∣p-1 := by simpa only [← Nat.mul_assoc] using c.mul_dvd_of_dvd_of_dvd dv3 dd
  have bound := Nat.le_of_dvd (show 0< p-1 by have := pp.two_le; omega) full
  exact ⟨p,pp,pseed,one,ord,full,by omega⟩

/-- In the binary seed an exact order of 2d for four lifts to 4d for two. -/
theorem four_progression {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) (seeds : PrimitiveSeeds 4 t) (hd : d∣t) (big : 1< d) :
    ∃ p : ℕ, p.Prime ∧ p∣4^t+1 ∧ n.factorization p=1 ∧
      orderOf (2:ZMod p)=4*d ∧ Nat.lcm 3 (4*d) ∣ p-1 := by
  obtain ⟨p,pp,p2,pseed,ord⟩ := seeds d hd
  push_cast at ord
  have sq : (2:ZMod p)^2=4 := by norm_num
  have di := orderOf_pow_dvd (x:=(2:ZMod p)) 2
  rw [sq,ord] at di
  have par : 2∣orderOf (2:ZMod p) := (dvd_mul_right 2 d).trans di
  have hx := orderOf_pow_of_dvd (x:=(2:ZMod p)) (by decide : (2:ℕ)≠0) par
  rw [sq,ord] at hx
  have lift : orderOf (2:ZMod p)=4*d := by omega
  have dp := order_dvd_pred (b:=2) pp (fun pd => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp pd))
  push_cast at dp
  rw [lift] at dp
  have large := Nat.le_of_dvd (show 0< p-1 by have := pp.two_le; omega) dp
  have not3 : p≠3 := by omega
  have not5 : p≠5 := by omega
  obtain ⟨one,dv3⟩ := source_residue h hs he pp p2 not3 not5
    (Or.inl (by rw [hm,pow_mul]; exact pseed))
  exact ⟨p,pp,pseed,one,lift,Nat.lcm_dvd dv3 dp⟩

end OddFiveSeeds

-- Module OddFiveDoublePrimitive
namespace OddFiveSeeds

/-- If a squarefree factor exceeds the entire preceding seed, it contains a
prime absent from that seed. -/
private theorem fresh_factor {x N : ℕ} (sq : Squarefree x) (n0 : 0< N) (larger : N< x) :
    ∃ p : ℕ, p.Prime ∧ p∣x ∧ ¬p∣N := by
  by_contra! none
  have sub : x.primeFactors ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,none p pp pd,n0.ne'⟩
  have dv := (Nat.prod_primeFactors_dvd_iff n0.ne').mpr sub
  rw [Nat.prod_primeFactors_of_squarefree sq] at dv
  exact (Nat.not_le_of_lt larger) (Nat.le_of_dvd n0 dv)

/-- The Sophie Germain factors at an odd prime-power index d exceed the
entire seed from the preceding index s, provided d≥5. -/
private theorem large_halves {s d : ℕ} (ho : Odd d) (large : 5≤ d) (gap : 2*s+2≤ d) :
    ∃ L R : ℕ, 4^d+1 = L*R ∧ 4^s+1< L ∧ 4^s+1< R := by
  let a := 2^d
  let b := 2^((d+1)/2)
  have de : 2*((d+1)/2)=d+1 := by have := Nat.odd_iff.mp ho; omega
  have bs : b*b=2*a := by dsimp [a,b]; rw [←pow_two,←pow_mul,Nat.mul_comm _ 2,de,pow_succ,Nat.mul_comm]
  have ae : 4^d=a*a := by dsimp [a]; rw [←pow_two,←pow_mul,Nat.mul_comm d 2,pow_mul]; rfl
  have se : 4^s=2^(2*s) := by rw [pow_mul]; rfl
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2*s≤ d-2 by omega)
  have hi := Nat.pow_le_pow_right (by decide : 0<2) (show (d+1)/2≤ d-2 by omega)
  have id : a=2^(d-2)*4 := by
    dsimp [a]
    conv_lhs => rw [show d=d-2+2 by omega,pow_add]
    rfl
  have pos : 0<2^(d-2) := by positivity
  have enough : 4^s+b< a := by rw [se,id]; dsimp [b]; omega
  let L := a+1-b
  let R := a+1+b
  have Lb : L+b=a+1 := Nat.sub_add_cancel (by omega)
  have arith (x y z : ℕ) (h : x+z< y) : x+1< y+1-z ∧ x+1< y+1+z := by omega
  obtain ⟨left,right⟩ := arith _ _ _ enough
  refine ⟨L,R,?_,left,right⟩
  rw [ae]
  dsimp [R]
  nlinarith only [congrArg (·*(a+1)) Lb,congrArg (·*b) Lb,bs]

private theorem exact_new_order {p r k : ℕ} (pp : p.Prime) (p2 : p≠2) (rr : r.Prime) (ro : Odd r)
    (cur : p∣4^(r^(k+1))+1) (old : ¬ p∣4^(r^k)+1) :
    orderOf (4:ZMod p)=2*r^(k+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact r.Prime := ⟨rr⟩
  have sig (j : ℕ) (od : Odd j) : (-4:ZMod p)^j=1 ↔ p∣4^j+1 := by
    rw [od.neg_pow,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have notprev := fun h => old ((sig _ ro.pow).mp h)
  have now := (sig _ ro.pow).mpr cur
  have ord := orderOf_eq_prime_pow (x:=(-4:ZMod p)) (p:=r) (n:=k) notprev now
  have negord : orderOf (-1:ZMod p)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  have cop : (orderOf (-1:ZMod p)).Coprime (orderOf (-4:ZMod p)) := by
    rw [negord,ord]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_two_left).mpr ro)
  have product := (Commute.all (-1:ZMod p) (-4)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  simpa only [neg_mul_neg,one_mul,negord,ord] using product

/-- For every prime-power divisor d≥5 of an odd exponent t, a squarefree
4^t+1 contains two different primes of exact order 2d for the base four. -/
theorem two_primitive_primes {t r k : ℕ} (to' : Odd t) (sq : Squarefree (4^t+1))
    (rr : r.Prime) (hd : r^(k+1) ∣ t) (big : 5≤ r^(k+1)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*r^(k+1) ∧ orderOf (4:ZMod q)=2*r^(k+1) := by
  let s := r^k
  let d := r^(k+1)
  have ro := to'.of_dvd_nat ((dvd_pow_self r (Nat.succ_ne_zero k)).trans hd)
  have od : Odd d := ro.pow
  have ss : 0< s := pow_pos rr.pos _
  have ge : 3≤ r := by have := rr.two_le; have := Nat.odd_iff.mp ro; omega
  have dval : d=s*r := pow_succ _ _
  have gap : 2*s+2≤ d := by
    by_cases hos : s=1
    · dsimp [d] at *; omega
    · have two : 2≤ s := by omega
      nlinarith only [two,dval,Nat.mul_le_mul_left s ge]
  obtain ⟨L,R,eq,left,right⟩ := large_halves od big gap
  have sd := odd_divisor_seed (b:=4) to' hd
  have base := sq.squarefree_of_dvd sd
  change Squarefree (4^d+1) at base
  rw [eq,Nat.squarefree_mul_iff] at base
  obtain ⟨cop,lSq,rSq⟩ := base
  obtain ⟨p,pp,pl,po⟩ := fresh_factor lSq (Nat.succ_pos _) left
  obtain ⟨q,qp,qr,qo⟩ := fresh_factor rSq (Nat.succ_pos _) right
  have lp : p ∣ 4^d+1 := eq ▸ pl.mul_right R
  have rq : q ∣ 4^d+1 := eq ▸ qr.mul_left L
  have ne : p≠q := by rintro rfl; exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pl qr)
  have tn : ¬2∣4^d+1 := by
    have d0 : d≠0 := by change 5≤ d at big; omega
    have dd := (show 2∣4 by decide).trans (dvd_pow_self 4 d0)
    omega
  exact ⟨p,q,pp,qp,ne,lp.trans sd,rq.trans sd,
    exact_new_order pp (fun e => tn (e ▸ lp)) rr ro lp po,
    exact_new_order qp (fun e => tn (e ▸ rq)) rr ro rq qo⟩

end OddFiveSeeds

-- Module OddFiveWeightedBudget
namespace OddFiveSeeds

/-- Each prime power at least five in the binary exponent costs one
additional odd primitive divisor. -/
def primePowerBonus (t : ℕ) := (t.divisors.filter (fun d => 5≤ d ∧ IsPrimePow d)).card

theorem weighted_seed_count {t : ℕ} (ht : Odd t) (seeds : PrimitiveSeeds 4 t)
    (extra : ℕ → Prop) [DecidablePred extra]
    (twice : ∀ d, d∣t → extra d → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d) :
    t.divisors.card+(t.divisors.filter extra).card ≤ ((4^t+1).primeFactors.erase 2).card := by
  classical
  let S := (4^t+1).primeFactors.erase 2
  let g (p : ℕ) := orderOf (4:ZMod p)/2
  let fiber (d : ℕ) := S.filter (fun p => g p=d)
  have oddseed : ¬2∣4^t+1 := by
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have hd := (by decide : 2∣4).trans (dvd_pow_self 4 tn)
    omega
  have in_fiber {p d : ℕ} (hp : p.Prime) (hs : p∣4^t+1) (o : orderOf (4:ZMod p)=2*d) :
      p∈fiber d := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨fun h => oddseed (h ▸ hs),Nat.mem_primeFactors.mpr ⟨hp,hs,Nat.succ_ne_zero _⟩⟩,?_⟩
    change orderOf (4:ZMod p)/2=d
    rw [o]; omega
  have cost (d : ℕ) (hd : d∈t.divisors) :
      1+(if extra d then 1 else 0)≤(fiber d).card := by
    have du := Nat.dvd_of_mem_divisors hd
    split_ifs with bonus
    · obtain ⟨p,q,hp,hq,ne,pseed,qseed,op,oq⟩ := twice d du bonus
      exact Finset.one_lt_card.mpr ⟨p,in_fiber hp pseed op,q,in_fiber hq qseed oq,ne⟩
    · obtain ⟨p,pp,_,pd,ord⟩ := seeds d du
      push_cast at ord
      exact Finset.card_pos.mpr ⟨p,in_fiber pp pd ord⟩
  calc t.divisors.card+(t.divisors.filter extra).card
         = ∑d∈t.divisors, (1+(if extra d then 1 else 0)) := by
           rw [Finset.sum_add_distrib]
           rw [Finset.card_filter]
           simp only [Finset.sum_const,smul_eq_mul,mul_one]
       _ ≤ ∑d∈t.divisors,(fiber d).card := Finset.sum_le_sum cost
       _ = (S.filter (fun p => g p∈t.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ S.card := Finset.card_le_card (Finset.filter_subset ..)

theorem binary_weighted_count {t : ℕ} (ht : Odd t) (sq : Squarefree (4^t+1))
    (seeds : PrimitiveSeeds 4 t) :
    t.divisors.card+primePowerBonus t ≤ ((4^t+1).primeFactors.erase 2).card := by
  apply weighted_seed_count ht seeds (fun d => 5≤ d ∧ IsPrimePow d)
  intro d hd bonus
  obtain ⟨r,k,pp,rfl⟩ := (isPrimePow_iff_pow_succ d).mp bonus.2
  exact two_primitive_primes ht sq (Nat.prime_iff.mpr pp) hd bonus.1

end OddFiveSeeds

-- Module OddFivePrimitiveDivisors

namespace OddFiveSeeds
open Polynomial

private theorem cyclotomic_dvd_plus {b d : ℕ} (hb : 4 ≤ b) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have proper : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have hp := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  exact eval_divides_plus hb hd _ hp

/-- A squarefree odd-exponent seed with base at least four supplies an odd
prime of exact order 2d for every d dividing the exponent. -/
theorem primitive_seeds {b u : ℕ} (hb : 4≤ b) (odd : Odd u) (sq : Squarefree (b^u+1)) :
    PrimitiveSeeds b u := by
  intro d hd
  have uz : u≠0 := by have := Nat.odd_iff.mp odd; omega
  have dpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero uz)
  let F := (cyclotomic (2*d) ℤ).eval (b:ℤ)
  have large := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega)
  have fs : F.natAbs ∣ b^u+1 := (cyclotomic_dvd_plus hb dpos).trans (odd_divisor_seed odd hd)
  obtain ⟨p,pp,p2,pf⟩ := odd_prime_factor (x:=F.natAbs) (by dsimp [F]; omega) (sq.squarefree_of_dvd fs)
  have ps := pf.trans fs
  have pn : ¬p∣2*d := by
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
    · have c := exponent_coprime odd sq
      exact pp.not_dvd_one (c ▸ Nat.dvd_gcd (h.trans hd) ps)
  letI : Fact p.Prime := ⟨pp⟩
  letI : NeZero (((2*d:ℕ):ZMod p)) := ⟨fun eq => pn ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (b:ZMod p) := by
    simpa only [map_cyclotomic_int] using root_of_eval_prime (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,ps,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

/-- Simultaneous order witnesses in both seed factors, with a global count. -/
theorem simultaneous_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      PrimitiveSeeds 5 (n.factorization 5) ∧ PrimitiveSeeds 4 t ∧
      (n.factorization 5).divisors.card+t.divisors.card ≤ padicValNat 2 n := by
  obtain ⟨t,hm,ho,h5,sq⟩ := joint_squarefree h hs he
  have b := primitive_seeds (by decide : 4≤4) ho (sq.squarefree_of_dvd (dvd_mul_right _ _))
  have a := primitive_seeds (by decide : 4≤5) he (sq.squarefree_of_dvd (dvd_mul_left _ _))
  exact ⟨t,hm,ho,h5,a,b,divisor_budget h hs he hm b a⟩

/-- Both primitive families and the extra binary prime at prime-power indices
are counted within the full odd-prime support of the unitary perfect number. -/
theorem weighted_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧
      (n.factorization 5).divisors.card+t.divisors.card+primePowerBonus t ≤ padicValNat 2 n ∧
      (∀ d, d∣n.factorization 5 → 1< d → ∃ p : ℕ, p.Prime ∧ p∣5^(n.factorization 5)+1 ∧
        n.factorization p=1 ∧ orderOf (5:ZMod p)=2*d ∧ 6*d ∣ p-1 ∧ 6*d+1≤ p) ∧
      (∀ d, d∣t → 1< d → ∃ p : ℕ, p.Prime ∧ p∣4^t+1 ∧ n.factorization p=1 ∧
        orderOf (2:ZMod p)=4*d ∧ Nat.lcm 3 (4*d) ∣ p-1) := by
  obtain ⟨t,hm,ho,_,sq⟩ := joint_squarefree h hs he
  have binSq := sq.squarefree_of_dvd (dvd_mul_right _ _)
  have bin := primitive_seeds (by decide : 4≤4) ho binSq
  have quin := primitive_seeds (by decide : 4≤5) he (sq.squarefree_of_dvd (dvd_mul_left _ _))
  have cost := (Nat.add_le_add (divisor_count_le_seed quin) (binary_weighted_count ho binSq bin)).trans
    (seed_support_budget h hs he hm)
  exact ⟨t,hm,by simpa only [Nat.add_assoc] using cost,
    fun _ hd big => five_progression h hs he quin hd big,
    fun _ hd big => four_progression h hs he hm bin hd big⟩

end OddFiveSeeds

-- Module EvenFiveGenericOrders

namespace EvenFiveOrders
open Polynomial OddFiveSeeds

/-- The even base two also has all its odd-index primitive divisors when
the positive seed is squarefree. No odd-prime factor can be lost at two. -/
theorem binary_primitive {u : ℕ} (hu : Odd u) (sq : Squarefree (2^u+1)) :
    PrimitiveSeeds 2 u := by
  intro d hd
  have up : 0< u := by have := Nat.odd_iff.mp hu; omega
  have dp := Nat.pos_of_dvd_of_pos hd up
  let F := (cyclotomic (2*d) ℤ).eval 2
  have proper : d∈(2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have pol := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := eval_dvd (x:=(2:ℤ)) pol
  simp only [eval_mul,eval_sub,eval_one,eval_X,eval_pow] at val
  have id : (2:ℤ)^(2*d)-1=(2^d-1)*(2^d+1) := by rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [id] at val
  have pos := one_lt_pow₀ (by decide : (1:ℤ)<2) dp.ne'
  have dv := (mul_dvd_mul_iff_left (sub_ne_zero.mpr pos.ne')).mp val
  have fs : F.natAbs∣2^d+1 := by
    simpa only [F,←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,←Nat.cast_one (R:=ℤ),←Nat.cast_add,
        Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  have lower := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=2) (by omega) (by decide)
  obtain ⟨p,pp,pf⟩ := Nat.exists_prime_and_dvd (n:=F.natAbs) (by change 1< F.natAbs at lower; omega)
  have seed := pf.trans (fs.trans (odd_divisor_seed hu hd))
  have p2 : p≠2 := by
    rintro rfl
    have two := dvd_pow_self 2 up.ne'
    omega
  have pnd : ¬p∣2*d := by
    intro bad
    rcases pp.dvd_mul.mp bad with a|a
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp a)
    · exact pp.not_dvd_one (exponent_coprime hu sq ▸ Nat.dvd_gcd (a.trans hd) seed)
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero ((2*d:ℕ):ZMod p) := ⟨fun eq => pnd ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot ((2:ℕ):ZMod p) := by
    simpa only [map_cyclotomic_int] using root_of_eval_prime (b:=2) (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,seed,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

theorem seeds_for_base {b u : ℕ} (hu : Odd u) (sq : Squarefree (b^u+1))
    (valid : b=2 ∨ 4≤ b) : PrimitiveSeeds b u := by
  rcases valid with rfl|hi
  · exact binary_primitive hu sq
  · exact primitive_seeds hi hu sq

private theorem lift_square {M : Type*} [Monoid M] {x : M} {k : ℕ}
    (ho : orderOf (x^2)=2*k) : orderOf x=2*(2*k) := by
  have dv := orderOf_pow_dvd (x:=x) 2
  rw [ho] at dv
  have even := (dvd_mul_right 2 k).trans dv
  have eq := orderOf_pow_of_dvd (x:=x) (by decide : (2:ℕ)≠0) even
  rw [ho] at eq
  omega

theorem lift_order {M : Type*} [Monoid M] (x : M) (r d : ℕ)
    (ho : orderOf (x^(2^r))=2*d) : orderOf x=2^(r+1)*d := by
  induction r generalizing x with
  | zero => simpa using ho
  | succ r ih =>
    have parent : orderOf ((x^2)^(2^r))=2*d := by
      rwa [←pow_mul,Nat.mul_comm 2 (2^r),←pow_succ]
    have lifted := ih (x^2) parent
    have mul : 2^(r+1)*d=2*(2^r*d) := by rw [pow_succ]; ring
    rw [mul] at lifted
    rw [lift_square lifted,pow_succ (2:ℕ) (r+1),mul_comm (2^(r+1)) 2,mul_assoc,mul]

/-- Order in the original base after separating the odd part of the exponent. -/
theorem binomial_orders {b r u : ℕ} (hu : Odd u) (sq : Squarefree (b^(2^r*u)+1))
    (base : b^(2^r)=2 ∨ 4≤ b^(2^r)) :
    ∀ d, d∣u → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^(2^r*u)+1 ∧ orderOf (b:ZMod p)=2^(r+1)*d := by
  rw [pow_mul] at sq ⊢
  intro d hd
  obtain ⟨p,pp,p2,s,ord⟩ := seeds_for_base hu sq base d hd
  push_cast at ord
  exact ⟨p,pp,p2,s,lift_order _ _ _ ord⟩

end EvenFiveOrders

-- Module EvenFiveCompanion
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem prime_three_mod_four (v : ℕ) (hv : v%4=3) :
    ∃ q, q.Prime ∧ q∣v ∧ q%4=3 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have pp := Nat.minFac_prime (show v≠1 by omega)
    have pd := Nat.minFac_dvd v
    have po := Nat.odd_iff.mp ((Nat.odd_iff.mpr (show v%2=1 by omega)).of_dvd_nat pd)
    by_cases good : v.minFac%4=3
    · exact ⟨_,pp,pd,good⟩
    obtain ⟨k,eq⟩ := pd
    have one : v.minFac%4=1 := by omega
    have modk : k%4=3 := by
      have a : (v.minFac*k)%4=3 := by rw [←eq]; exact hv
      rwa [Nat.mul_mod,one,one_mul,Nat.mod_mod] at a
    have small : k< v := by
      have two := pp.two_le
      have pos : 0< k := by omega
      rw [eq]
      nlinarith
    obtain ⟨q,qp,qd,qr⟩ := ih k small modk
    exact ⟨q,qp,qd.trans ⟨v.minFac,eq.trans (Nat.mul_comm _ _)⟩,qr⟩

private theorem binary_eight {p b j : ℕ} (pp : p.Prime) (p2 : p≠2) (four : 4∣j)
    (seed : p∣b^j+1) : p%8=1 := by
  obtain ⟨k,rfl⟩ := four
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := (b:ZMod p)^k
  have neg : x^4 = -1 := by
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at hv
    dsimp [x]
    rw [←pow_mul,Nat.mul_comm]
    linear_combination hv
  have ord4 : orderOf (x^4)=2*1 := by
    rw [neg]
    simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  have ord := EvenFiveOrders.lift_order x 2 1 ord4
  have nz : x≠0 := by
    rintro z
    rw [z,zero_pow (by decide : 4≠0)] at neg
    simp at neg
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
  change 8∣p-1 at dv
  have := pp.two_le
  omega

/-- A binary seed prime p=17 modulo 24 must spend its unique factor of 3
together with another simple prime q=7 modulo 12. Both 3 and q occur
outside the two seed numbers. -/
theorem companion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    ∃ p q : ℕ, p.Prime ∧ p%24=17 ∧ p∣2^(2^((padicValNat 2 n).factorization 2))+1 ∧
      p∣2^(padicValNat 2 n)+1 ∧ ¬9∣p+1 ∧
      q.Prime ∧ q%12=7 ∧ 6*q∣p+1 ∧ 3∣n ∧ q∣n ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣5^(n.factorization 5)+1 := by
  let m := padicValNat 2 n
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  obtain ⟨j,mj⟩ := four
  let r := m.factorization 2
  have high : 2≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp (show 2^2∣m from ⟨j,mj⟩)
  have step : 2∣2^r := dvd_pow_self 2 (by omega)
  obtain ⟨k,hk⟩ := step
  have mod3 : (2^(2^r)+1)%3=2 := by
    rw [hk,pow_mul]
    have M := ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).add (Nat.ModEq.refl 1)
    simpa [Nat.ModEq] using M
  obtain ⟨p,pp,pf,pr⟩ := exists_prime_mod3 _ mod3
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  have pd := pf.trans div
  have p2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 mp.ne'; change 2∣2^(padicValNat 2 n)+1 at pd; omega
  have mod8 := binary_eight pp p2 (show 4∣m from ⟨j,mj⟩) pd
  have p24 : p%24=17 := by omega
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,s6,_,s8⟩ := facts hP (hK5 _) E
  have pm := s2 p pp p2 (by simp only [Finset.mem_singleton]; omega) pd
  have th : 3∣p+1 := by omega
  have once := s6 3 Nat.prime_three (by decide) (by decide) p pm
  let z := (p+1)/6
  have pz : p+1=6*z := by dsimp [z]; omega
  obtain ⟨q,qp,qd,qr⟩ := prime_three_mod_four z (by dsimp [z]; omega)
  have q3 : q≠3 := by rintro rfl; omega
  have q2 : q≠2 := by omega
  have q5 : q∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have qp1 := qd.trans (show z∣p+1 from ⟨6,pz.trans (Nat.mul_comm _ _)⟩)
  have qm := s1 q qp q2 q5 p pm qp1
  have not2 : q%3≠2 := by
    intro two
    have eq := s3 3 Nat.prime_three (by decide) (by decide) p pm q qm th (by omega)
    omega
  have not0 : ¬3∣q := fun dq => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dq).symm
  have tm := s1 3 Nat.prime_three (by decide) (by decide) p pm th
  have q6 : 6*q∣p+1 := pz ▸ Nat.mul_dvd_mul_left 6 qd
  refine ⟨p,q,pp,p24,pf,pd,once,qp,by omega,q6,?_,?_,?_,?_⟩
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp tm).1)
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp qm).1)
  · intro sd; exact s4 q qp q2 q5 sd p pm qp1
  · intro sd; exact s8 q qp q2 q5 (by simpa only [Nat.add_comm 1] using sd) p pm qp1

end EvenFiveCompanion

-- Module EvenFiveFermatIndex
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def F (r : ℕ) := 2^(2^r)+1

/-- Passing to a multiple of the Fermat index preserves divisors of its
successor. This applies to a factor of p+1 when the Fermat seed is prime. -/
theorem successor_divides {j r : ℕ} (jr : j∣r) (rp : 0< r) :
    2^(2^j)+2 ∣ 2^(2^r)+2 := by
  have dv := Nat.pow_sub_one_dvd_pow_sub_one 2 jr
  obtain ⟨k,hk⟩ := dv
  have ro : Odd (2^r-1) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 rp.ne'
    have := Nat.two_pow_pos r
    omega)
  have ko := ro.of_dvd_nat (show k∣2^r-1 from ⟨_,hk.trans (Nat.mul_comm _ _)⟩)
  have powdiv := ko.nat_add_dvd_pow_add_pow (2^(2^j-1)) 1
  rw [one_pow,←pow_mul,←hk] at powdiv
  have id (a : ℕ) : 2^(2^a)+2 = 2*(2^(2^a-1)+1) := by
    have v := Nat.two_pow_pos a
    conv_lhs => lhs; rw [show 2^a=2^a-1+1 by omega,pow_succ]
    ring
  rw [id,id]
  exact Nat.mul_dvd_mul_left 2 powdiv

/-- If 4 divides m=v₂(n), a prime Fermat seed at r=v₂(m) requires
the index r to be indivisible by both 2 and 3. -/
theorem prime_index_filter {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (four : 4∣padicValNat 2 n) :
    let r := (padicValNat 2 n).factorization 2
    (2^(2^r)+1).Prime → ¬2∣r ∧ ¬3∣r := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  change (F r).Prime → ¬2∣r ∧ ¬3∣r
  intro hp
  obtain ⟨p,q,pp,modp,core,seed,no9,_⟩ := companion h hs four
  have eq := (Nat.prime_dvd_prime_iff_eq pp hp).mp core
  subst p
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have rp : 0< r := by omega
  constructor
  · intro even
    exact no9 ((show 9∣2^(2^2)+2 by decide).trans (successor_divides even rp))
  · intro three
    have d43 : 43∣F r+1 := (show 43∣2^(2^3)+2 by decide).trans (successor_divides three rp)
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨s1,s2,s3,_⟩ := facts hP (hK5 _) E
    have pm := s2 (F r) hp (by omega) (by simp only [Finset.mem_singleton]; omega) seed
    have h43 := s1 43 (by decide) (by decide) (by decide) _ pm d43
    have h11 := s1 11 (by decide) (by decide) (by decide) _ h43 (by decide)
    have same := s3 3 Nat.prime_three (by decide) (by decide) _ pm 11 h11 (by omega) (by decide)
    omega

end EvenFiveCompanion

-- Module EvenFiveCoreCertificate
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- A descending chain of simple prime components which would supply 3. -/
inductive ThreeChain : ℕ → Prop where
  | endAt {p : ℕ} (res : p%3=2) : ThreeChain p
  | fromNext {p q : ℕ} (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (small : q< p)
      (edge : q∣p+1) (tail : ThreeChain q) : ThreeChain p

private theorem chain_contradiction {P : Finset ℕ} {p a : ℕ}
    (closed : ∀ q, q.Prime → q≠2 → q≠5 → ∀ y∈P, q∣y+1 → q∈P)
    (only : ∀ y∈P, y%3=2 → y=p) (chain : ThreeChain a) (mem : a∈P) (lt : a< p) : False := by
  induction chain with
  | endAt res => exact lt.ne (only _ mem res)
  | fromNext qp q2 q5 small edge tail ih =>
    exact ih (closed _ qp q2 q5 _ mem edge) (small.trans lt)

/-- A finite obstruction using an odd prime q dividing 2^s+1, where
s divides 2^j−1. The proof uses only single-exponential certificates. -/
theorem obstruction {n j q s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (chain : ThreeChain q)
    (dv : q∣2^s+1) (sj : s∣2^j-1) (jr : j∣(padicValNat 2 n).factorization 2) :
    ¬(2^(2^((padicValNat 2 n).factorization 2))+1).Prime := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  change ¬F.Prime
  intro fp
  obtain ⟨p,_,pp,modp,core,seed,_⟩ := companion h hs four
  have eq := (Nat.prime_dvd_prime_iff_eq pp fp).mp core
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) seed
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have sr := sj.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 jr)
  obtain ⟨k,hk⟩ := sr
  have even : 2∣2^r := dvd_pow_self 2 (by omega)
  have pos := Nat.two_pow_pos r
  have odd := Nat.odd_iff.mpr (show (2^r-1)%2=1 by omega)
  have ko := odd.of_dvd_nat (show k∣2^r-1 from ⟨s,hk.trans (Nat.mul_comm _ _)⟩)
  have sd := ko.nat_add_dvd_pow_add_pow (2^s) 1
  rw [one_pow,←pow_mul,←hk] at sd
  have big : q∣F+1 := by
    have id : F+1=2*(2^(2^r-1)+1) := by
      dsimp [F]
      conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
      ring
    rw [id]
    exact (dv.trans sd).mul_left _
  have qm := s1 q qp q2 (by simpa using q5) F fm big
  have lt : q< F := by
    obtain ⟨a,fa⟩ := big
    have two : 2≤ a := by
      have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      by_contra! bad
      have fpos := fp.two_le
      rcases (show a=0 ∨ a=1 by omega) with h0|h1
      · rw [h0,mul_zero] at fa; omega
      · rw [h1,mul_one] at fa; omega
    have qpos := qp.two_le
    nlinarith
  apply chain_contradiction (p:=F) (a:=q) _ _ chain qm lt
  · intro u up u2 u5 y ym edge
    exact s1 u up u2 (by simpa using u5) y ym edge
  · intro y ym yr
    exact s3 3 Nat.prime_three (by decide) (by decide) y ym F fm (by omega) (by omega)

end EvenFiveCompanion

-- Module EvenFiveCoreFilters
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Indices whose successor constraints force a composite Fermat core in a
unitary perfect candidate. Each entry excludes every multiple of that index. -/
def blockedIndices : Finset ℕ := {2,3,11,23,29,35,113,155}

theorem composite_core {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mem : j∈blockedIndices) (jr : j∣(padicValNat 2 n).factorization 2) :
    ¬(2^(2^((padicValNat 2 n).factorization 2))+1).Prime := by
  simp only [blockedIndices,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun prime => (prime_index_filter h hs four prime).1 jr
  · exact fun prime => (prime_index_filter h hs four prime).2 jr
  · exact obstruction (q:=179) (s:=89) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=283) (s:=47) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.fromNext (q:=71) (by norm_num) (by decide) (by decide) (by decide) (by decide) (ThreeChain.endAt (by decide))) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=467) (s:=233) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=17609) (s:=2201) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=20347) (s:=3391) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.fromNext (q:=5087) (by norm_num) (by decide) (by decide) (by decide) (by decide) (ThreeChain.endAt (by decide))) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=64067) (s:=311) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr

private theorem fermat_order {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^(2^r)+1) :
    orderOf (2:ZMod p)=2^(r+1) := by
  let : Fact p.Prime := ⟨pp⟩
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at v
  have neg : (2:ZMod p)^(2^r) = -1 := by linear_combination v
  have ord : orderOf ((2:ZMod p)^(2^r))=2*1 := by
    rw [neg]; simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  simpa using EvenFiveOrders.lift_order (2:ZMod p) r 1 ord

/-- Both core primes have the full prescribed binary order, including on
pure-power exponent pairs with any of the excluded divisors of the index. -/
theorem two_core_primes {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mem : j∈blockedIndices) (jr : j∣(padicValNat 2 n).factorization 2) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%24=17 ∧ p∣2^(2^r)+1 ∧ q∣2^(2^r)+1 ∧
      orderOf (2:ZMod p)=2^(r+1) ∧ orderOf (2:ZMod q)=2^(r+1) := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := companion h hs four
  have np := composite_core h hs four mem jr
  obtain ⟨b,hb⟩ := (show p∣F from pf)
  have high : 1< b := by
    have pos : 0< F := Nat.succ_pos _
    by_contra! bad
    by_contra! bad
    rcases (show b=0 ∨ b=1 by omega) with h0|h1
    · rw [h0,mul_zero] at hb; omega
    · rw [h1,mul_one] at hb
      apply np
      change F.Prime
      rwa [hb]
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd high.ne'
  have qf : q∣F := qd.trans ⟨p,hb.trans (Nat.mul_comm _ _)⟩
  have q2 : q≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by positivity : 2^r≠0)
    change 2∣2^(2^r)+1 at qf
    omega
  refine ⟨p,q,pp,qp,?_,pr,pf,qf,fermat_order pp (by omega) pf,fermat_order qp q2 qf⟩
  rintro rfl
  have square : p*p∣F := hb ▸ Nat.mul_dvd_mul_left p qd
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,s5,_⟩ := facts hP (hK5 _) E
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  exact s5 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) (square.trans div)

end EvenFiveCompanion

-- Module EvenFiveCoreModNine
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem not_one_factor {b : ℕ} (bn : b≠0) (bad : b%9≠1) :
    ∃ q, q.Prime ∧ q∣b ∧ q%9≠1 := by
  by_contra! none
  apply bad
  have prod : ∀ b : ℕ, b≠0 → (∀ q, q.Prime → q∣b → q%9=1) → b%9=1 := by
    apply induction_on_primes
    · simp
    · intro _ _; decide
    · intro p a pp ih nz all
      have pa := all p pp (dvd_mul_right p a)
      have aa := ih (right_ne_zero_of_mul nz) (fun q qp qd => all q qp (qd.trans (dvd_mul_left a p)))
      rw [Nat.mul_mod,pa,aa]
  exact prod b bn none

/-- For every even Fermat index, the forced second core prime is 4 or 7
modulo nine. The first core prime is 17 modulo 24 and cannot be 8 modulo nine. -/
theorem second_residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (even : 2∣(padicValNat 2 n).factorization 2) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q : ℕ, p.Prime ∧ p%24=17 ∧ ¬9∣p+1 ∧ p∣2^(2^r)+1 ∧
      q.Prime ∧ (q%9=4 ∨ q%9=7) ∧ q∣2^(2^r)+1 ∧ p≠q := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,_,pp,pr,pF,pd,p9,_⟩ := companion h hs four
  obtain ⟨b,hb⟩ := (show p∣F from pF)
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have v9 : 9∣F+1 := (show 9∣2^(2^2)+2 by decide).trans (successor_divides even (by omega))
  have bn : b≠0 := by rintro rfl; rw [mul_zero] at hb; exact (Nat.succ_ne_zero _) hb
  have bad : b%9≠1 := by
    intro one
    have val : (p*b)%9=8 := by rw [←hb]; omega
    rw [Nat.mul_mod,one,mul_one,Nat.mod_mod] at val
    omega
  obtain ⟨q,qp,qd,qr⟩ := not_one_factor bn bad
  have qF : q∣F := qd.trans ⟨p,hb.trans (Nat.mul_comm _ _)⟩
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  have qd2 := qF.trans (show F∣2^m+1 from div)
  have q2 : q≠2 := by rintro rfl; have := dvd_pow_self 2 (show m≠0 from mp.ne'); omega
  have q5 : q≠5 := by
    rintro rfl
    obtain ⟨j,hj⟩ := (show 4∣m from four)
    rw [hj,pow_mul] at qd2
    have mod5 := ((show 2^4 ≡ 1 [MOD 5] by decide).pow j).add (Nat.ModEq.refl 1)
    simp only [one_pow,Nat.ModEq] at mod5
    omega
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,s3,_,s5,_⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have qm := s2 q qp q2 (by simpa using q5) qd2
  have ne : p≠q := by
    rintro rfl
    have sq : p*p∣F := hb ▸ Nat.mul_dvd_mul_left p qd
    exact s5 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) (sq.trans div)
  have non2 : q%3≠2 := by
    intro wrong
    exact ne (s3 3 Nat.prime_three (by decide) (by decide) p pm q qm (by omega) (by omega))
  have non0 : ¬3∣q := fun w => by have := w.trans qF; omega
  exact ⟨p,q,pp,pr,p9,pF,qp,by omega,qF,ne⟩

end EvenFiveCompanion

-- Module EvenFiveSourceBalance
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5}:Finset ℕ))

private theorem residue_product {x : ℕ} (nz : x≠0)
    (allowed : ∀ s, s.Prime → s∣x → s≠2 → s≠5 → s%3=1) :
    x ≡ 2^(x.factorization 2+x.factorization 5) [MOD 3] := by
  induction x using induction_on_primes with
  | zero => contradiction
  | one => simp [Nat.ModEq]
  | prime_mul p a pp ih =>
    have an := right_ne_zero_of_mul nz
    have ua := ih an (fun s sp sd => allowed s sp (sd.trans (dvd_mul_left a p)))
    have up : p ≡ 2^(p.factorization 2+p.factorization 5) [MOD 3] := by
      by_cases p2 : p=2
      · subst p
        rw [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2)]
        decide
      by_cases p5 : p=5
      · subst p
        rw [Nat.prime_five.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣5)]
        decide
      have res := allowed p pp (dvd_mul_right p a) p2 p5
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm),
          Nat.factorization_eq_zero_of_not_dvd (fun hd => p5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp hd).symm)]
      exact res
    rw [Nat.factorization_mul pp.ne_zero an,Finsupp.add_apply,Finsupp.add_apply,
        show p.factorization 2+a.factorization 2+(p.factorization 5+a.factorization 5)=
             (p.factorization 2+p.factorization 5)+(a.factorization 2+a.factorization 5) by omega,pow_add]
    exact up.mul ua

/-- Except at the unique prime supplying three and at three itself, each
simple prime's successor has v₂+v₅ odd. This is a local constraint on every
source of five even when the Fermat core is composite. -/
theorem source_parity {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5)
    (pr : p%24=17) (pp : p.Prime) (pd : p∣2^(padicValNat 2 n)+1)
    (qm : q∈simple n) (q3 : q≠3) (other : q≠p) :
    q%3=1 ∧ Odd ((q+1).factorization 2+(q+1).factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,_,_⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have only {y : ℕ} (ym : y∈simple n) (res : y%3=2) : y=p :=
    s3 3 Nat.prime_three (by decide) (by decide) y ym p pm (by omega) (by omega)
  have qp := (hP q qm).1
  have qn : ¬3∣q := fun dv => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv).symm
  have qr : q%3=1 := by by_contra! no; exact other (only qm (by omega))
  have allowed (s : ℕ) (sp : s.Prime) (sd : s∣q+1) (snp : s≠2) (snf : s≠5) : s%3=1 := by
    have sm := s1 s sp snp (by simpa using snf) q qm sd
    have no3 : ¬3∣s := by intro dv; have := dv.trans sd; omega
    have notp : s≠p := by rintro rfl; exact s4 s sp snp (by simpa using snf) pd q qm sd
    by_contra! no
    exact notp (only sm (by omega))
  have res := residue_product (Nat.succ_ne_zero q) allowed
  refine ⟨qr,Nat.not_even_iff_odd.mp ?_⟩
  rintro ⟨k,hk⟩
  rw [hk,←two_mul,pow_mul] at res
  have one := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  have fin := res.trans one
  simp only [one_pow,Nat.ModEq] at fin
  omega

/-- When 4 divides m, both seeds are coprime to 5 and the entire five
exponent is supplied by the successors of the simple prime components. -/
theorem five_accounting {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n) :
    ∑ q∈simple n, (q+1).factorization 5 = n.factorization 5 := by
  have eq := prod_eq_two_mul h
  have sum := congrArg (fun a : ℕ => a.factorization 5) eq
  change (∏ q∈n.primeFactors, (1+q^n.factorization q)).factorization 5 =
    (2*n).factorization 5 at sum
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply] at sum
  have f2 : (2:ℕ).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [f2,zero_add] at sum
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,h.2.ne'⟩
  have e0 : 0< n.factorization 5 := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD
  obtain ⟨k,mk⟩ := four
  have t0 : (1+2^n.factorization 2).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two,mk,pow_mul]
    have mod5 := ((show 2^4 ≡ 1 [MOD 5] by decide).pow k).add_left 1
    simp only [one_pow,Nat.ModEq] at mod5
    omega
  have f0 : (1+5^n.factorization 5).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 5 e0.ne'
    omega
  let g := fun q => (1+q^n.factorization q).factorization 5
  change ∑q∈n.primeFactors, g q = _ at sum
  rw [←Finset.add_sum_erase _ g two] at sum
  have fm : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,five⟩
  rw [←Finset.add_sum_erase _ g fm] at sum
  change g 2=0 at t0
  change g 5=0 at f0
  rw [t0,f0,zero_add,zero_add] at sum
  have setEq : simple n = (n.primeFactors.erase 2).erase 5 := by
    ext q; simp [simple,and_comm]
  rw [setEq]
  refine (Finset.sum_congr rfl ?_).trans sum
  intro q hh
  obtain ⟨not5,mem⟩ := Finset.mem_erase.mp hh
  obtain ⟨not2,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
  have pos := qp.factorization_pos_of_dvd h.2.ne' qd
  have small : n.factorization q=1 := by
    by_contra ne
    exact not5 ((hs q).mp ⟨qp,not2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  simp only [g,small,pow_one,Nat.add_comm 1]

end EvenFiveSource

-- Module FiveLeafProduct

/- The next three geometric-product bounds are by @adammcarter, reproduced
from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1. The
rectangle bound below combines the two exponent directions for kernel 5. -/
namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

def envelope (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

/-- A uniform tail for the two-exponent, summed over J possible five-exponents. -/
theorem wide_tail {T J : ℕ} (tbig : 3≤2^T) (L : Finset ℕ)
    (form : ∀ q∈L, ∃ k j : ℕ, T< k ∧ j< J ∧ q+1=2^k*5^j) :
    (∏ q∈L,envelope q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
  classical
  choose! k j spec using form
  rw [←Finset.prod_fiberwise_of_maps_to (g:=j) (t:=Finset.range J)
    (fun q qm => Finset.mem_range.mpr (spec q qm).2.1)]
  let u := 2^T
  have fiber (a : ℕ) (am : a∈Finset.range J) :
      (∏ q∈L.filter (fun q => j q=a),envelope q) ≤ (2:ℚ)^T/((2:ℚ)^T-2) := by
    have lo : u≤ u*5^a := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : 3≤ u*5^a := tbig.trans lo
    have bound := fiber_bound hu (L.filter (fun q => j q=a)) (by
      intro q qm
      obtain ⟨mem,ja⟩ := Finset.mem_filter.mp qm
      obtain ⟨tk,_,eq⟩ := spec q mem
      refine ⟨k q-T,by omega,?_⟩
      rw [eq,ja,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
      )
    have cap : (u:ℚ) ≤ ↑(u*5^a) := by exact_mod_cast lo
    have pos : (3:ℚ)≤ u := by exact_mod_cast tbig
    have uc : (u:ℚ)=(2:ℚ)^T := by simp [u]
    rw [←uc]
    exact bound.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith)
  have pos (a : ℕ) (am : a∈Finset.range J) :
      0≤ ∏ q∈L.filter (fun q => j q=a),envelope q := by
    apply Finset.prod_nonneg
    intro q qm
    obtain ⟨mem,_⟩ := Finset.mem_filter.mp qm
    obtain ⟨tk,_,eq⟩ := spec q mem
    have size := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt tk)
    have wide := Nat.le_mul_of_pos_right (2^(k q)) (by positivity : 0<5^(j q))
    exact B_nonneg (by omega)
  simpa only [Finset.prod_const,Finset.card_range] using Finset.prod_le_prod pos fiber

/-- Bound any finite set of smooth prime successors from a finite rectangle,
with a rational error bound for both infinite tails. -/
theorem rectangle {T J : ℕ} (tbig : 3≤2^T) (jpos : 1≤ J) (L K : Finset ℕ) (β : ℕ → ℚ)
    (form : ∀ q∈L, ∃ t a : ℕ, 1≤ t ∧ q+1=2^t*5^a)
    (small : ∀ q∈L, ∀ t a : ℕ, t≤ T → a< J → q+1=2^t*5^a → q∈K)
    (pos : ∀ q∈L, 0≤β q) (cap : ∀ q∈L, β q≤ envelope q) (unused : ∀ q∈K, 1≤β q) :
    (∏ q∈L,β q) ≤ (∏ q∈K,β q) * ((2:ℚ)^T/((2:ℚ)^T-2))^J * ((5:ℚ)^J/((5:ℚ)^J-3)) := by
  classical
  choose! t a spec using form
  let A := L.filter (fun q => a q< J)
  let B := L.filter (fun q => ¬a q< J)
  let S := A.filter (fun q => t q≤ T)
  let W := A.filter (fun q => ¬t q≤ T)
  have ab : (∏q∈A,β q)*(∏q∈B,β q)=∏q∈L,β q := Finset.prod_filter_mul_prod_filter_not .. 
  have sw : (∏q∈S,β q)*(∏q∈W,β q)=∏q∈A,β q := Finset.prod_filter_mul_prod_filter_not ..
  have sb : S⊆K := by
    intro q sm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp sm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact small q lm _ _ tm jm (spec q lm).2
  have ss := Finset.prod_le_prod_of_subset_of_one_le (f:=β) sb
    (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1) (fun q qm _ => unused q qm)
  have wb : (∏q∈W,β q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
    apply le_trans (Finset.prod_le_prod (g:=envelope)
      (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
      (fun q qm => cap q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1))
    apply wide_tail tbig
    intro q qm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact ⟨t q,a q,by omega,jm,(spec q lm).2⟩
  have bb : (∏q∈B,β q) ≤ (5:ℚ)^J/((5:ℚ)^J-3) := by
    apply le_trans (Finset.prod_le_prod (g:=envelope) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
      (fun q qm => cap q (Finset.mem_filter.mp qm).1))
    apply zleaf_bound (by decide : 4≤5) J jpos
    intro q qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp qm
    exact ⟨t q,a q,(spec q lm).1,by omega,(spec q lm).2⟩
  rw [←ab,←sw]
  have spos := Finset.prod_nonneg (s:=S) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have wpos := Finset.prod_nonneg (s:=W) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have bpos := Finset.prod_nonneg (s:=B) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
  exact mul_le_mul (mul_le_mul ss wb wpos (spos.trans ss)) bb bpos (mul_nonneg (spos.trans ss) (wpos.trans wb))

end FiveLeafProduct

-- Module FiveLeafTable

namespace FiveLeafProduct

def smallLeaves : Finset ℕ := {3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 8191, 12799, 20479, 49999, 51199, 79999, 81919, 199999, 799999}

private def divisors : List ℕ := [
  0, 2, 2, 2, 2, 2,
  0, 3, 7, 3, 0, 3,
  0, 0, 3, 0, 3, 29,
  0, 3, 0, 3, 0, 3,
  3, 0, 3, 0, 3, 0,
  0, 3, 17, 3, 7, 3,
  3, 11, 3, 19, 3, 0,
  0, 3, 7, 3, 0, 3,
  3, 0, 3, 11, 3, 0,
  7, 3, 0, 3, 23, 3,
  3, 0, 3, 31, 3, 11,
  23, 3, 0, 3, 7, 3,
  3, 0, 3, 79, 3, 2411,
  0, 3, 7, 3, 719, 3,
  3, 0, 3, 839, 3, 3251]

private def entry (t a : ℕ) : Bool :=
  let q := 2^t*5^a-1
  let d := divisors[t*6+a]?.getD 0
  decide (q∈smallLeaves ∨ q≤1 ∨ (2≤ d ∧ d< q ∧ d∣q))
  
set_option maxRecDepth 4096 in
private theorem smallTable : (List.range 15).all (fun t =>
    t==0 || (List.range 6).all (entry t))=true := by decide +kernel

theorem leaf_in_table {q t a : ℕ} (pp : q.Prime) (pos : 0< t) (lo : t≤14)
    (hi : a<6) (val : q+1=2^t*5^a) : q∈smallLeaves := by
  have row := List.all_eq_true.mp smallTable t (List.mem_range.mpr (by omega))
  have nonzero : (t==0)=false := by simp [Nat.ne_of_gt pos]
  simp only [nonzero,Bool.false_or] at row
  have cell := List.all_eq_true.mp row a (List.mem_range.mpr hi)
  have same : 2^t*5^a-1=q := by omega
  dsimp only [entry] at cell
  rw [same] at cell
  rcases of_decide_eq_true cell with good | tiny | ⟨lb,lt,dv⟩
  · exact good
  · have := pp.two_le;omega
  · exact (Nat.not_prime_of_dvd_of_lt dv lb lt pp).elim

end FiveLeafProduct

-- Module FiveLeafSource

namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem odd_period_excludes {p m L : ℕ} (pp : p.Prime) (p2 : p≠2)
    (odd : Odd L) (one : (16:ZMod p)^L=1) (four : 4∣m) : ¬p∣2^m+1 := by
  rintro dvd
  obtain ⟨k,rfl⟩ := four
  have neg : (2:ZMod p)^(4*k)= -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have inter : (16:ZMod p)^k= -1 := by
    rw [pow_mul] at neg;norm_num at neg;exact neg
  have bad := congrArg (fun v : ZMod p => v^L) inter
  rw [←pow_mul,Nat.mul_comm,pow_mul,one,one_pow,odd.neg_pow,one_pow] at bad
  have z : ((2:ℕ):ZMod p)=0 := by push_cast;linear_combination bad
  exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))

theorem large_parent_of_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    12≤ padicValNat 2 n ∧ ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 257≤ p := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_,_,s6,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨p,t,pp,pr,_,pd,p9,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have high : 257≤ p := by
    by_contra! small
    have list : p=17 ∨ p=41 ∨ p=65 ∨ p=89 ∨ p=113 ∨ p=137 ∨ p=161 ∨ p=185 ∨ p=209 ∨ p=233 := by omega
    rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p9 (by decide)
    · exact odd_period_excludes pp (by decide) (by decide : Odd 5) (by decide +kernel) four pd
    · exact (by norm_num : ¬Nat.Prime 65) pp
    · exact odd_period_excludes pp (by decide) (by decide : Odd 11) (by decide +kernel) four pd
    · exact odd_period_excludes pp (by decide) (by decide : Odd 7) (by decide +kernel) four pd
    · exact odd_period_excludes pp (by decide) (by decide : Odd 17) (by decide +kernel) four pd
    · exact (by norm_num : ¬Nat.Prime 161) pp
    · exact (by norm_num : ¬Nat.Prime 185) pp
    · exact (by norm_num : ¬Nat.Prime 209) pp
    · exact odd_period_excludes pp (by decide) (by decide : Odd 29) (by decide +kernel) four pd
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have no4 : padicValNat 2 n≠4 := by
    intro eq;rw [eq] at pd
    have cap := Nat.le_of_dvd (by decide : 0<2^4+1) pd
    omega
  have no8 : padicValNat 2 n≠8 := by
    intro eq
    have sd : 257∣2^(padicValNat 2 n)+1 := by rw [eq];decide
    have r := s2 257 (by norm_num) (by decide) (by decide) sd
    have child := s1 43 (by norm_num) (by decide) (by decide) _ r (by decide)
    have second := s1 11 (by norm_num) (by decide) (by decide) _ child (by decide)
    have eq' := s3 3 Nat.prime_three (by decide) (by decide) 257 r 11 second (by decide) (by decide)
    contradiction
  refine ⟨by omega,?_⟩
  intro q qm three
  have same := s3 3 Nat.prime_three (by decide) (by decide) q qm p pm three (by omega)
  omega

end FiveLeafProduct

-- Module FiveLeafWeights

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Weights for the branches through 3, 7 and 13. -/
def weight (skip13 : Bool) (q : ℕ) : ℚ :=
  if q=3 then (4/3)*(258/256)
  else if q=7 then if skip13 then (8/7)*(140/138) else (8/7)*(14/13)*(104/102)
  else if q=13 then (14/13)*(104/102)
  else envelope q

private theorem weight_bounds (mode : Bool) {p : ℕ} (pp : 2≤ p) :
    1+1/(p:ℚ)≤ weight mode p ∧ weight mode p≤ envelope p := by
  by_cases a : p=3
  · subst p;norm_num [weight,envelope]
  by_cases b : p=7
  · subst p;cases mode <;> norm_num [weight,envelope]
  by_cases c : p=13
  · subst p;norm_num [weight,envelope]
  simpa [weight,a,b,c,envelope] using And.intro (one_add_le_B pp) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem parent13 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : 13∣p+1) : 103≤ p := by
  by_contra! lo
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have small : p=25 ∨ p=51 ∨ p=77 := by omega
  rcases small with rfl|rfl|rfl <;> norm_num at pp

private theorem parent7 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : 7∣p+1) : p=13 ∨ 41≤ p := by
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have small : p=13 ∨ p=27 ∨ 41≤ p := by omega
  rcases small with a|rfl|b
  · exact Or.inl a
  · norm_num at pp
  · exact Or.inr b

private theorem well_weighted {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mode : Bool) (abs : mode=true → 13∉simple n) :
    ∀ p ∈ simple n, ∀ c ∈ simple n, c∣p+1 → weight mode c≠envelope c →
      (1+1/(c:ℚ))*weight mode p≤ weight mode c := by
  intro p pm c cm dv diff
  obtain ⟨hP,_,E⟩ := setup h hs
  have pp := hP p pm
  have upper := (weight_bounds mode pp.1.two_le).2
  have lower (t : ℕ) (big : 2≤ t) (low : t≤ p) :
      weight mode p≤((t:ℚ)+1)/((t:ℚ)-1) := upper.trans (B_anti big low)
  by_cases c3 : c=3
  · subst c
    have big := lower 257 (by decide) ((large_parent_of_three h hs four).2 p pm dv)
    apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/3)).trans
    norm_num [weight]
  by_cases c7 : c=7
  · subst c
    rcases parent7 pp.1 pp.2 dv with rfl|hi
    · have no : mode=false := by cases mode <;> simp_all
      rw [no];norm_num [weight]
    · have high : 139≤ p := by
        by_contra! low
        have odd := Nat.odd_iff.mp (pp.1.odd_of_ne_two pp.2)
        have list : p=41 ∨ p=55 ∨ p=69 ∨ p=83 ∨ p=97 ∨ p=111 ∨ p=125 := by omega
        obtain ⟨_,_,_,_,_,s6,_,_⟩ := facts hP (hK5 _) E
        rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have := (large_parent_of_three h hs four).2 41 pm (by decide);omega
        · exact (by norm_num : ¬Nat.Prime 55) pp.1
        · exact (by norm_num : ¬Nat.Prime 69) pp.1
        · have := (large_parent_of_three h hs four).2 83 pm (by decide);omega
        · exact s6 7 (by decide) (by decide) (by decide) 97 pm (by decide)
        · exact (by norm_num : ¬Nat.Prime 111) pp.1
        · exact (by norm_num : ¬Nat.Prime 125) pp.1
      have big := lower 139 (by decide) high
      apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/7)).trans
      cases mode <;> norm_num [weight]
  by_cases c13 : c=13
  · subst c
    have big := lower 103 (by decide) (parent13 pp.1 pp.2 dv)
    apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/13)).trans
    norm_num [weight]
  exact (diff (by simp [weight,c3,c7,c13])).elim

def tailFactor : ℚ := ((2:ℚ)^14/((2:ℚ)^14-2))^6 * ((5:ℚ)^6/((5:ℚ)^6-3))

/-- The right hand side uses only a finite list of smooth primes and
the explicit geometric tail. One missing prime may be discarded. -/
theorem leaf_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mode : Bool) (abs : mode=true → 13∉simple n) (q : ℕ) (missing : q∉simple n) :
    (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,weight mode s)*tailFactor := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨L,sub,leaf,abund⟩ := master_gen hP (hK5 _) (by positivity) E (weight mode)
    (fun p pm => weight_bounds mode (hP p pm).1.two_le)
    (fun p pm c cm dv _ diff => well_weighted h hs four mode abs p pm c cm dv diff)
  have form (p : ℕ) (mem : p∈L) : ∃ t a : ℕ, 1≤ t ∧ p+1=2^t*5^a := by
    obtain ⟨t,a,f⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=5) (Nat.succ_ne_zero p)
      (fun c cp c2 cd => Finset.mem_singleton.mp (leaf p mem c cp c2 cd))
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    refine ⟨t,a,?_,f⟩
    by_contra! zz
    rw [show t=0 by omega,pow_zero,one_mul] at f
    omega
  have small (p : ℕ) (mem : p∈L) (t a : ℕ) (bound : t≤14) (ab : a<6) (eq : p+1=2^t*5^a) :
      p∈smallLeaves.erase q := by
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    have pos : 0< t := by by_contra! zz;rw [Nat.eq_zero_of_le_zero zz,pow_zero,one_mul] at eq;omega
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ sub mem),leaf_in_table prime.1 pos bound ab eq⟩
  have lb : ∀ p∈smallLeaves.erase q,1≤ weight mode p := by
    intro p pm
    have mem := Finset.mem_of_mem_erase pm
    have pos : 2≤ p := by
      by_contra! sm
      have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> norm_num [smallLeaves] at mem
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))) (weight_bounds mode pos).1
  have rect := rectangle (by decide : 3≤2^14) (by decide : 1≤6) L (smallLeaves.erase q) (weight mode) form small
    (fun p pm => (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (weight_bounds mode (hP p (sub pm)).1.two_le).1)
    (fun p pm => (weight_bounds mode (hP p (sub pm)).1.two_le).2) lb
  have frac : ((1+5^n.factorization 5 : ℕ):ℚ)/((5^n.factorization 5:ℕ):ℚ)=1+1/(5:ℚ)^(n.factorization 5) := by
    push_cast; field_simp; ring
  rw [frac] at abund
  exact abund.trans (by
    simpa only [tailFactor,mul_assoc] using mul_le_mul_of_nonneg_left rect
      (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(5:ℚ)^n.factorization 5)))

end FiveLeafProduct

-- Module FiveSparseCertificate

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

structure WeightRow where
  child : ℕ
  numerator : ℕ
  cutoff : ℕ
  deriving Inhabited, Repr

def component (p : ℕ) : ℚ := 1+1/(p:ℚ)

def sparseWeight (rows : List WeightRow) (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(131074/131072) else
  match rows.find? (fun r => r.child==p) with
  | none => envelope p
  | some r => min (envelope p) (max (component p) ((r.numerator:ℚ)/100000000))

def validEdge (rows : List WeightRow) (missing c p : ℕ) : Bool :=
  decide (p≤2 ∨ p=missing ∨ component c*sparseWeight rows p≤ sparseWeight rows c) ||
  (List.range 255).any (fun j => let d := j+2;decide (d< p ∧ d∣p)) ||
  (List.range (min c 130)).any (fun j =>
    let d := j+2
    decide (d< c ∧ d%2=1 ∧ ¬5∣d ∧ d∣p+1))

def validRow (rows : List WeightRow) (missing : ℕ) (r : WeightRow) : Bool :=
  decide (2≤ r.cutoff ∧ component r.child*envelope r.cutoff ≤ sparseWeight rows r.child) &&
  (List.range (r.cutoff/r.child+2)).all (fun j => validEdge rows missing r.child (j*r.child-1))

def validRows (rows : List WeightRow) (missing : ℕ) : Bool := rows.all (validRow rows missing)

theorem sparse_bounds (rows : List WeightRow) {p : ℕ} (large : 2≤ p) :
    component p≤ sparseWeight rows p ∧ sparseWeight rows p≤ envelope p := by
  by_cases eq : p=3
  · subst p;norm_num [sparseWeight,envelope,component]
  have base := one_add_le_B large
  rw [sparseWeight,if_neg eq]
  split
  · exact ⟨base,le_refl _⟩
  · exact ⟨le_min base (le_max_left ..),min_le_left ..⟩

private theorem validEdge_sound {rows : List WeightRow} {missing c p : ℕ}
    (valid : validEdge rows missing c p=true) (pp : p.Prime) (odd : p≠2) (ne : p≠missing)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) :
    component c*sparseWeight rows p≤ sparseWeight rows c := by
  rw [validEdge,Bool.or_eq_true,Bool.or_eq_true] at valid
  rcases valid with (base|fail)|other
  · rcases of_decide_eq_true base with small|wrong|bound
    · have := pp.two_le;omega
    · exact (ne wrong).elim
    · exact bound
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp fail
    obtain ⟨lt,dv⟩ := of_decide_eq_true bad
    exact (Nat.not_prime_of_dvd_of_lt dv (by omega) lt pp).elim
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨lt,od,nfive,dv⟩ := of_decide_eq_true bad
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : j+2≠1)
    have r2 : r≠2 := by rintro rfl;omega
    have r5 : r≠5 := fun eq => nfive (eq ▸ rd)
    have enough := least r rp r2 (by simpa using r5) (rd.trans dv)
    have bound := Nat.le_of_dvd (by omega : 0< j+2) rd
    omega

theorem large_binary_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (core : 65536∣padicValNat 2 n) :
    ∀ p∈simple n, 3∣p+1 → 131073≤ p := by
  have four := (by decide : 4∣65536).trans core
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨_,s2,s3,_,_,_,_,_⟩ := facts hp (hK5 _) E
  obtain ⟨q,t,qp,qr,_,qd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have qm := s2 q qp (by omega) (by simp only [Finset.mem_singleton];omega) qd
  obtain ⟨k,eq⟩ := core
  have sd : q∣(2^k)^(2^16)+1 := by rw [eq,Nat.mul_comm 65536 k,pow_mul] at qd;exact qd
  obtain ⟨j,shape⟩ := Nat.pow_pow_add_primeFactors_one_lt qp (by omega) sd
  change q=j*131072+1 at shape
  intro p pm dv
  have same := s3 3 Nat.prime_three (by decide) (by decide) p pm q qm dv (by omega)
  have := qp.two_le
  omega

theorem sparse_ordinary_step {n missing : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (abs : missing∉simple n) (rows : List WeightRow) (valid : validRows rows missing=true) :
    ∀ p∈simple n, ∀ c∈simple n, c≠3 → c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      sparseWeight rows c≠envelope c → component c*sparseWeight rows p≤ sparseWeight rows c := by
  intro p pm c cm eq dv least diff
  obtain ⟨hP,_,_⟩ := setup h hs
  have pp := hP p pm
  have bound := (sparse_bounds rows pp.1.two_le).2
  have cp := (hP c cm).1
  cases find : rows.find? (fun r => r.child==c) with
  | none => exact (diff (by simp [sparseWeight,eq,find])).elim
  | some r =>
    have mem := List.mem_of_find?_eq_some find
    have same : r.child=c := by simpa using List.find?_some find
    have ok := List.all_eq_true.mp valid r mem
    unfold validRow at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨head,table⟩ := ok
    obtain ⟨cut,top⟩ := of_decide_eq_true head
    rw [same] at top
    by_cases high : r.cutoff≤ p
    · exact (mul_le_mul_of_nonneg_left (bound.trans (B_anti cut high)) (by dsimp [component];positivity)).trans top
    · obtain ⟨j,jp⟩ := dv
      have jp' : j*c=p+1 := by rw [Nat.mul_comm];exact jp.symm
      have floor : j≤ r.cutoff/c := (Nat.le_div_iff_mul_le cp.pos).mpr (by omega)
      have validAt := List.all_eq_true.mp table j (List.mem_range.mpr (by rw [same];omega))
      rw [same,jp',Nat.add_sub_cancel] at validAt
      exact validEdge_sound validAt pp.1 pp.2 (fun eq => abs (eq ▸ pm)) least

theorem sparse_steps {n missing : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤ p)
    (abs : missing∉simple n) (rows : List WeightRow) (valid : validRows rows missing=true) :
    ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      sparseWeight rows c≠envelope c → component c*sparseWeight rows p≤ sparseWeight rows c := by
  intro p pm c cm dv least diff
  obtain ⟨hP,_,_⟩ := setup h hs
  have pp := hP p pm
  have bound := (sparse_bounds rows pp.1.two_le).2
  have cp := (hP c cm).1
  by_cases eq : c=3
  · subst c
    have top := bound.trans (B_anti (by decide : 2≤131073) (source p pm dv))
    apply (mul_le_mul_of_nonneg_left top (by norm_num [component] : 0≤ component 3)).trans
    norm_num [component,sparseWeight]
  exact sparse_ordinary_step h hs abs rows valid p pm c cm eq dv least diff

end FiveLeafProduct

-- Module FiveSparseMass

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem mass_for_weight {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (missing : q∉simple n) (W : ℕ → ℚ)
    (bounds : ∀ p, 2≤ p → component p≤ W p ∧ W p≤ envelope p)
    (steps : ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      W c≠envelope c → component c*W p≤ W c) :
    (2:ℚ)≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,W s)*tailFactor := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨L,sub,leaf,abund⟩ := master_gen hP (hK5 _) (by positivity) E W
    (fun p pm => bounds p (hP p pm).1.two_le)
    steps
  have form (p : ℕ) (mem : p∈L) : ∃ t a : ℕ, 1≤ t ∧ p+1=2^t*5^a := by
    obtain ⟨t,a,f⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=5) (Nat.succ_ne_zero p)
      (fun c cp c2 cd => Finset.mem_singleton.mp (leaf p mem c cp c2 cd))
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    refine ⟨t,a,?_,f⟩
    by_contra! zz
    rw [show t=0 by omega,pow_zero,one_mul] at f
    omega
  have small (p : ℕ) (mem : p∈L) (t a : ℕ) (bound : t≤14) (ab : a<6) (eq : p+1=2^t*5^a) :
      p∈smallLeaves.erase q := by
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    have pos : 0< t := by by_contra! zz;rw [Nat.eq_zero_of_le_zero zz,pow_zero,one_mul] at eq;omega
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ sub mem),leaf_in_table prime.1 pos bound ab eq⟩
  have lb : ∀ p∈smallLeaves.erase q,1≤ W p := by
    intro p pm
    have mem := Finset.mem_of_mem_erase pm
    have pos : 2≤ p := by
      by_contra! sm
      have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> norm_num [smallLeaves] at mem
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))) (show 1+1/(p:ℚ)≤ W p from (bounds p pos).1)
  have rect := rectangle (by decide : 3≤2^14) (by decide : 1≤6) L (smallLeaves.erase q) W form small
    (fun p pm => (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (show 1+1/(p:ℚ)≤ W p from (bounds p (hP p (sub pm)).1.two_le).1))
    (fun p pm => (bounds p (hP p (sub pm)).1.two_le).2) lb
  have frac : ((1+5^n.factorization 5 : ℕ):ℚ)/((5^n.factorization 5:ℕ):ℚ)=1+1/(5:ℚ)^(n.factorization 5) := by
    push_cast; field_simp; ring
  rw [frac] at abund
  exact abund.trans (by
    simpa only [tailFactor,mul_assoc] using mul_le_mul_of_nonneg_left rect
      (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(5:ℚ)^n.factorization 5)))


theorem sparse_mass {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤ p)
    (missing : q∉simple n) (rows : List WeightRow) (valid : validRows rows q=true) :
    (2:ℚ)≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,sparseWeight rows s)*tailFactor := by
  exact mass_for_weight h hs missing (sparseWeight rows) (fun _ => sparse_bounds rows)
    (sparse_steps h hs source missing rows valid)

def sparseTest (rows : List WeightRow) (q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,sparseWeight rows p)*tailFactor

theorem force_of_rows {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤ p)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) (rows : List WeightRow) (valid : validRows rows q=true)
    (cert : sparseTest rows q<2) : q∈simple n := by
  by_contra missing
  have room := sparse_mass h hs source missing rows valid
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
  have posW : 0≤∏s∈smallLeaves.erase q,sparseWeight rows s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤ s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    exact (by dsimp [component];positivity : 0≤ component s).trans (sparse_bounds rows lb).1
  have tail : 0≤ tailFactor := by decide +kernel
  exact (not_le_of_gt cert) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) posW) tail))

end FiveLeafProduct

-- Module FiveSparseRows103

namespace FiveLeafProduct
private def rows : List WeightRow := [
  ⟨7, 123640651, 26⟩,
  ⟨13, 108185569, 438⟩,
  ⟨19, 109715143, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104229385, 136⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101486506, 1740⟩,
  ⟨79, 102289753, 199⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨337, 100458028, 1245⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨673, 100160814, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1459, 100115066, 4303⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨2917, 100046494, 16384⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks : validRows rows 103=true ∧ sparseTest rows 103<2 := by decide +kernel

theorem force_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (source : ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 131073≤ p)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    103∈EvenFiveSource.simple n := force_of_rows h hs source big large rows checks.1 checks.2
def certificate103 : List WeightRow := rows

theorem valid103 : validRows certificate103 103=true := checks.1

end FiveLeafProduct

-- Module FiveSparseResidues

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem odd_binary_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (odd : Odd (padicValNat 2 n)) :
    ∀ p∈simple n, 3∣p+1 → 131073≤ p := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,s4,_,_,_,_⟩ := facts hP (hK5 _) E
  have seed : 3∣2^(padicValNat 2 n)+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  intro p pm edge
  exact (s4 3 Nat.prime_three (by decide) (by decide) seed p pm edge).elim

theorem no_103_when_five_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2) :
    103∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  let j := n.factorization 5/4
  have eq : n.factorization 5=2*(2*j+1) := by dsimp [j];omega
  have seed : 13∣1+5^n.factorization 5 := by
    rw [eq,pow_mul,Nat.add_comm]
    exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
      (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)
  exact s8 13 (by decide) (by decide) (by decide) seed 103 pm (by decide)

def forbiddenBinaryIndices : Finset ℕ :=
  {2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}

theorem core_of_binary_sieve {m : ℕ} (four : 4∣m)
    (sieve : ∀ r∈forbiddenBinaryIndices, m%2^(r+1)≠2^r) : 65536∣m := by
  have step {t : ℕ} (pos : 0< t) (dv : t∣m) (nt : m%(2*t)≠t) : 2*t∣m := by
    obtain ⟨k,rfl⟩ := dv
    by_cases ev : 2∣k
    · obtain ⟨u,rfl⟩ := ev;exact ⟨u,by ring⟩
    · have eq : t*k=t+(2*t)*(k/2) := calc
          t*k = t*(2*(k/2)+1) := congrArg (t*·) (by omega)
          _ = _ := by ring
      exact (nt (by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)])).elim
  have h2 : 8∣m := step (t:=4) (by decide) four (sieve 2 (by decide +kernel))
  have h3 : 16∣m := step (t:=8) (by decide) h2 (sieve 3 (by decide +kernel))
  have h4 : 32∣m := step (t:=16) (by decide) h3 (sieve 4 (by decide +kernel))
  have h5 : 64∣m := step (t:=32) (by decide) h4 (sieve 5 (by decide +kernel))
  have h6 : 128∣m := step (t:=64) (by decide) h5 (sieve 6 (by decide +kernel))
  have h7 : 256∣m := step (t:=128) (by decide) h6 (sieve 7 (by decide +kernel))
  have h8 : 512∣m := step (t:=256) (by decide) h7 (sieve 8 (by decide +kernel))
  have h9 : 1024∣m := step (t:=512) (by decide) h8 (sieve 9 (by decide +kernel))
  have h10 : 2048∣m := step (t:=1024) (by decide) h9 (sieve 10 (by decide +kernel))
  have h11 : 4096∣m := step (t:=2048) (by decide) h10 (sieve 11 (by decide +kernel))
  have h12 : 8192∣m := step (t:=4096) (by decide) h11 (sieve 12 (by decide +kernel))
  have h13 : 16384∣m := step (t:=8192) (by decide) h12 (sieve 13 (by decide +kernel))
  have h14 : 32768∣m := step (t:=16384) (by decide) h13 (sieve 14 (by decide +kernel))
  have h15 : 65536∣m := step (t:=32768) (by decide) h14 (sieve 15 (by decide +kernel))
  exact h15

/-- In the large-exponent branch only one residue class of the binary
exponent survives when the exponent of five is two modulo four. -/
theorem binary_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (sieve : ∀ r∈forbiddenBinaryIndices, padicValNat 2 n%2^(r+1)≠2^r)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) (res : n.factorization 5%4=2) :
    padicValNat 2 n%4=2 := by
  by_contra wrong
  have source : ∀ p∈simple n, 3∣p+1 → 131073≤ p := by
    by_cases odd : Odd (padicValNat 2 n)
    · exact odd_binary_source h hs odd
    · rw [Nat.odd_iff] at odd
      exact large_binary_source h hs (core_of_binary_sieve (by omega) sieve)
  exact no_103_when_five_two_mod_four h hs res (force_103 h hs source big large)

end FiveLeafProduct

-- Module FiveRootThirteenWeights

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- With thirteen already supplied by the five-seed, the chain above seven has exactly two terms. -/
def seedWeight (rows : List WeightRow) (T : ℚ) (a K p : ℕ) : ℚ :=
  if p=3 then component 3*T else if p=7 then component 7*component 13
  else if p=13 then component 13 else if p=a then min (sparseWeight rows p) (component p*envelope K)
  else sparseWeight rows p

theorem seed_bounds {rows : List WeightRow} {T : ℚ} {a K p : ℕ} (tl : 1≤ T) (tu : T≤3/2)
    (kl : 2≤ K) (pl : 2≤ p) :
    component p≤ seedWeight rows T a K p ∧ seedWeight rows T a K p≤ envelope p := by
  have orig := sparse_bounds rows pl
  have bc : 1≤ envelope K := (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(K:ℚ))).trans (one_add_le_B kl)
  unfold seedWeight
  split_ifs with e3 e7 e13 ea
  · subst p; norm_num [component,envelope] at * <;> constructor <;> linarith
  · subst p; norm_num [component,envelope]
  · subst p;exact ⟨le_rfl,orig.1.trans orig.2⟩
  · exact ⟨le_min orig.1 (le_mul_of_one_le_right (by dsimp [component];positivity) bc),(min_le_left ..).trans orig.2⟩
  · exact orig

theorem seed_thirteen {e : ℕ} (res : e%4=2) : 13∣1+5^e := by
  let j := e/4
  have eq : e=2*(2*j+1) := by dsimp [j];omega
  rw [eq,pow_mul,Nat.add_comm]
  exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
    (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)

theorem seed_steps {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (rows : List WeightRow) (missing : q∉simple n) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤ T) (tu : T≤3/2) (kl : 2≤ K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤ T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p) :
    ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      seedWeight rows T a K c≠envelope c → component c*seedWeight rows T a K p≤ seedWeight rows T a K c := by
  intro p pm c cm dv least diff
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have nn : 0≤ component c := by dsimp [component];positivity
  by_cases c3 : c=3
  · subst c;rw [show seedWeight rows T a K 3=component 3*T by simp [seedWeight]]
    exact mul_le_mul_of_nonneg_left (source p pm dv) nn
  by_cases c7 : c=7
  · subst c
    have eq := s3 7 (by decide) (by decide) (by decide) p pm 13 root dv (by decide)
    subst p;simp [seedWeight]
  by_cases c13 : c=13
  · subst c;exact (s8 13 (by decide) (by decide) (by decide) seed p pm dv).elim
  have cp := hP c cm
  have pp := hP p pm
  have twice := two_mul_le cp.1 cp.2 pp.1 pp.2 dv
  have p3 : p≠3 := by intro eq;subst p;have := cp.1.two_le;omega
  have p7 : p≠7 := by
    rintro rfl
    have cd : c∣2^3 := dv
    exact cp.2 ((Nat.prime_dvd_prime_iff_eq cp.1 Nat.prime_two).mp (cp.1.dvd_of_dvd_pow cd))
  have oldp : seedWeight rows T a K p≤ sparseWeight rows p := by
    rw [seedWeight,if_neg p3,if_neg p7]
    split_ifs with eq _
    · subst p;exact (sparse_bounds rows (by decide : 2≤13)).1
    · exact min_le_left ..
    · exact le_rfl
  have ordinary : component c*seedWeight rows T a K p≤ sparseWeight rows c := by
    by_cases sat : sparseWeight rows c=envelope c
    · rw [sat];exact (mul_le_mul_of_nonneg_left (oldp.trans (sparse_bounds rows pp.1.two_le).2) nn).trans (B_step cp.1.two_le twice)
    exact (mul_le_mul_of_nonneg_left oldp nn).trans (sparse_ordinary_step h hs missing rows valid p pm c cm c3 dv least sat)
  conv_rhs => rw [seedWeight,if_neg c3,if_neg c7,if_neg c13]
  split_ifs with eq
  · subst c
    exact le_min ordinary (mul_le_mul_of_nonneg_left ((seed_bounds tl tu kl pp.1.two_le).2.trans (B_anti kl (extra p pm dv))) nn)
  · exact ordinary

end FiveLeafProduct

-- Module FiveSparseRows37

namespace FiveLeafProduct
private def rows37 : List WeightRow := [
  ⟨7, 124438035, 24⟩,
  ⟨13, 108883280, 182⟩,
  ⟨19, 106030485, 276⟩,
  ⟨31, 105155064, 109⟩,
  ⟨61, 101868968, 887⟩,
  ⟨79, 102289753, 199⟩,
  ⟨103, 101105902, 1497⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨151, 100728960, 3019⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨823, 100133729, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks37 : validRows rows37 37=true ∧ sparseTest rows37 37<2 := by decide +kernel

theorem force_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (source : ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 131073≤ p)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    37∈EvenFiveSource.simple n := force_of_rows h hs source big large rows37 checks37.1 checks37.2
def certificate37 : List WeightRow := rows37

theorem valid37 : validRows certificate37 37=true := checks37.1

end FiveLeafProduct

-- Module FiveFiniteSupplier

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def seedTest (rows : List WeightRow) (T : ℚ) (a K q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,seedWeight rows T a K p)*tailFactor

theorem force_seed {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5)
    (rows : List WeightRow) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤ T) (tu : T≤3/2) (kl : 2≤ K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤ T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p) (cert : seedTest rows T a K q<2) : q∈simple n := by
  by_contra missing
  have room := mass_for_weight h hs missing (seedWeight rows T a K) (fun _ => seed_bounds tl tu kl)
    (seed_steps h hs res rows missing valid T tl tu kl source extra)
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
  have posW : 0≤∏s∈smallLeaves.erase q,seedWeight rows T a K s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤ s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    exact (by dsimp [component];positivity : 0≤ component s).trans (seed_bounds tl tu kl lb).1
  have tail : 0≤ tailFactor := by decide +kernel
  exact (not_le_of_gt cert) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) posW) tail))

set_option maxRecDepth 8192 in
private theorem first_test : seedTest certificate103 (envelope 283) 0 2 103<2 := by decide +kernel

theorem exists_small_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈simple n, 3∣p+1 ∧ p<283 := by
  by_contra! allLarge
  obtain ⟨hP,_,_⟩ := setup h hs
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 (envelope 283) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ first_test
  · intro p pm edge
    exact (seed_bounds (by decide +kernel : 1≤ envelope 283) (by decide +kernel : envelope 283≤3/2) (by decide : 2≤2) (hP p pm).1.two_le).2.trans
      (B_anti (by decide : 2≤283) (allLarge p pm edge))
  · intro p pm _;exact (hP p pm).1.two_le

end FiveLeafProduct

-- Module FiveSupplierCases

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def others : List ℕ := [11,17,23,29,47]
private def candidates : Finset ℕ := {11,23,29,47,59,113,149,191,227,239,257}

private theorem finite_check : ∀ i : Fin 283, let p := i.val
    p.Prime → p≠2 → p≠5 → 3∣p+1 → ¬9∣p+1 → ¬7∣p+1 → ¬13∣p+1 →
    (others.all (fun v => decide (¬v∣p+1)))=true → p∈candidates := by decide +kernel

private theorem initial_supplier_list {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (pm : p∈simple n) (edge : 3∣p+1) (limit : p<283) : p∈candidates := by
  obtain ⟨hP,not5,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,s6,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have ne5 : p≠5 := by rintro rfl; exact not5 pm
  refine finite_check ⟨p,limit⟩ (hP p pm).1 (hP p pm).2 ne5 edge
    (s6 3 (by decide) (by decide) (by decide) p pm) ?_ (s8 13 (by decide) (by decide) (by decide) seed p pm) ?_
  · intro sev
    have := s3 7 (by decide) (by decide) (by decide) p pm 13 root sev (by decide)
    omega
  · apply List.all_eq_true.mpr
    intro v mem
    apply decide_eq_true
    intro dv
    have opts : ∀ v∈others, v.Prime ∧ v≠2 ∧ v≠5 ∧ 3∣v+1 := by
      intro v vm; simp [others] at vm
      rcases vm with rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨vp,v2,v5,ve⟩ := opts v mem
    have vm := s1 v vp v2 (by simpa using v5) p pm dv
    have eq := s3 3 (by decide) (by decide) (by decide) p pm v vm edge ve
    subst v;have small := two_mul_le (hP p pm).1 (hP p pm).2 (hP p pm).1 (hP p pm).2 dv
    have := (hP p pm).1.two_le;omega

private theorem no_257 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) : 257∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have a := s1 43 (by decide) (by decide) (by decide) 257 pm (by decide)
  have b := s1 11 (by decide) (by decide) (by decide) 43 a (by decide)
  have := s3 3 (by decide) (by decide) (by decide) 257 pm 11 b (by decide) (by decide)
  omega

set_option maxRecDepth 8192 in
private theorem test_113 : seedTest certificate37 (envelope 113) 0 2 37<2 := by decide +kernel

private theorem no_113 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) : 113∉simple n := by
  intro mem
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have q37 : 37∈simple n := by
    apply force_seed h hs res big large certificate37 valid37 (envelope 113) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ test_113
    · intro p pm edge
      have eq := s3 3 (by decide) (by decide) (by decide) p pm 113 mem edge (by decide)
      subst p;exact (seed_bounds (by decide +kernel : 1≤ envelope 113) (by decide +kernel : envelope 113≤3/2) (by decide : 2≤2) (by decide : 2≤113)).2
    · intro p pm _;exact (hP p pm).1.two_le
  have := s3 19 (by decide) (by decide) (by decide) 113 mem 37 q37 (by decide) (by decide)
  omega

private theorem exclude_with_parent {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5)
    (ae : 3∣a+1) (amin : 13< a) (kl : 2≤ K)
    (tl : 1≤ component a*envelope K) (tu : component a*envelope K≤3/2)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p)
    (cert : seedTest certificate103 (component a*envelope K) a K 103<2) : a∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 _ tl tu kl _ extra cert
  intro p pm edge
  have eq := s3 3 (by decide) (by decide) (by decide) p pm a am edge ae
  subst p
  simp only [seedWeight,if_neg (by omega : a≠3),if_neg (by omega : a≠7),if_neg (by omega : a≠13) ]
  exact min_le_right ..

private theorem parent_cutoff {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (am : a∈simple n) (ae : 3∣a+1) (amin : 13< a)
    (cert : ∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) :
    ∀ y∈simple n, a∣y+1 → K≤ y := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  intro y ym dv
  by_contra! low
  have yp := hP y ym
  have twice := two_mul_le (hP a am).1 (hP a am).2 yp.1 yp.2 dv
  have oth : ¬3∣y+1 := by
    intro edge
    have := s3 3 (by decide) (by decide) (by decide) y ym a am edge ae
    omega
  have un : ¬3∣y := by
    intro by3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp.1).mp by3
    omega
  have rem : y%3=1 := by omega
  exact cert ⟨y,low⟩ dv yp.2 rem yp.1

set_option maxRecDepth 8192 in
private theorem last_three (a : ℕ) (inset : a∈({191,227,239}:Finset ℕ)) :
    ∃ K : ℕ, 2≤ K ∧ (∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) ∧
      1≤ component a*envelope K ∧ component a*envelope K≤3/2 ∧
      seedTest certificate103 (component a*envelope K) a K 103<2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at inset
  rcases inset with rfl|rfl|rfl
  · exact ⟨1909,by decide +kernel⟩
  · exact ⟨907,by decide +kernel⟩
  · exact ⟨955,by decide +kernel⟩

/-- Every candidate with both exponents at least 16 and the exponent of five
two modulo four has a unique simple supplier of three from an explicit list. -/
theorem six_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈({11,23,29,47,59,149}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pm,edge,limit⟩ := exists_small_supplier h hs res big large
  have list := initial_supplier_list h hs res pm edge limit
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have excluded (z : ℕ) (zm : z∈({191,227,239}:Finset ℕ)) (ze : 3∣z+1) (hi : 13< z) : z∉simple n := by
    intro zmem
    obtain ⟨K,kl,par,tl,tu,cert⟩ := last_three z zm
    exact exclude_with_parent h hs res big large ze hi kl tl tu (parent_cutoff h hs zmem ze hi par) cert zmem
  refine ⟨p,?_,pm,edge,fun y ym yedge => s3 3 (by decide) (by decide) (by decide) y ym p pm yedge edge⟩
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at list ⊢
  rcases list with ok|ok|ok|ok|ok|rfl|ok|rfl|rfl|rfl|rfl
  all_goals first | tauto | exact (no_113 h hs res big large pm).elim | exact (no_257 h hs pm).elim |
    exact (excluded _ (by decide) (by decide) (by decide) pm).elim

end FiveLeafProduct

-- Module FiveFinalSuppliers

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def fixedRows : List WeightRow := [
  ⟨19, 109705098, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104219843, 137⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101477215, 1890⟩,
  ⟨79, 102285500, 200⟩,
  ⟨127, 100850036, 3220⟩,
  ⟨149, 100741826, 2850⟩,
  ⟨157, 101006931, 546⟩,
  ⟨199, 100766676, 762⟩,
  ⟨313, 100367646, 4168⟩,
  ⟨397, 100262842, 18308⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100354293, 1304⟩,
  ⟨997, 100153584, 3759⟩,
  ⟨1249, 100088078, 24978⟩,
  ⟨1279, 100141803, 3148⟩,
  ⟨1459, 100105901, 5358⟩,
  ⟨1489, 100070213, 65537⟩,
  ⟨1993, 100053229, 65535⟩,
  ⟨1999, 100062465, 16087⟩,
  ⟨2383, 100046163, 47651⟩,
  ⟨2503, 100048003, 24853⟩,
  ⟨2539, 100062145, 8793⟩,
  ⟨2557, 100063567, 8182⟩,
  ⟨2917, 100037335, 65529⟩,
  ⟨4999, 100023057, 65524⟩,
  ⟨5077, 100022750, 65517⟩,
  ⟨5113, 100024449, 40901⟩,
  ⟨5119, 100022588, 65525⟩,
  ⟨8191, 100021367, 21842⟩,
  ⟨12703, 100010925, 65519⟩,
  ⟨12799, 100010866, 65518⟩,
  ⟨15991, 100012433, 32369⟩,
  ⟨16381, 100009157, 65528⟩,
  ⟨20023, 100008047, 65520⟩,
  ⟨20479, 100007935, 65537⟩,
  ⟨31981, 100006179, 65531⟩]

private def cost := sparseWeight fixedRows 149

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem checked149 : validRows fixedRows 103=true ∧ 1≤ cost ∧ cost≤3/2 ∧
    seedTest fixedRows cost 0 2 103<2 := by decide +kernel

theorem exclude_supplier_149 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) : 149∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨table,tl,tu,num⟩ := checked149
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large fixedRows table cost tl tu (by decide : 2≤2) _ _ num
  · intro p pm edge
    have eq := s3 3 (by decide) (by decide) (by decide) p pm 149 am edge (by decide)
    subst p;simp [seedWeight,cost]
  · intro p pm _;exact (hP p pm).1.two_le

theorem five_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈({11,23,29,47,59}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pin,pm,edge,only⟩ := six_suppliers h hs res big large
  refine ⟨p,?_,pm,edge,only⟩
  have ne : p≠149 := fun eq => exclude_supplier_149 h hs res big large (eq ▸ pm)
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin ⊢
  tauto

end FiveLeafProduct

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h hs big large res
  obtain ⟨p, hpin, hpm, _, _⟩ := FiveLeafProduct.five_suppliers h hs res big large
  exact ⟨p, hpin, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpm).1)⟩

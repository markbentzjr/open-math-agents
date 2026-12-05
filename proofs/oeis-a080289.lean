import OMAStatements.S_oeis_a080289

-- Problem: A080289: Integers n for which the ratio phi(n)/pi(n) is smaller than for any subsequent n. Here phi(n) is Euler's totient function and pi(n) is the number of primes that are at most n.
-- Credit: @sobrien032

/-!
Every even integer greater than 210 is the sum of two coprime composite integers.
Jon Perry posed the question. Luke Pebody recorded the sharp threshold in A080289.

For large n we choose two distinct primes p and q that do not divide n. Congruences
force p to divide the first summand and q the second. If n has k distinct prime
divisors, k+1 choices of summands suffice to avoid every common factor.
-/

/- Size bounds for the two primes, starting with fewer than 64 distinct prime divisors. -/

namespace Perry
open Finset

private theorem two_missing {n m : ℕ} (hn : n ≠ 0)
    (hc : n.primeFactors.card + 2 ≤ (Nat.primesLE m).card) :
    ∃ p ∈ Nat.primesLE m, ∃ q ∈ Nat.primesLE m, p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n := by
  let s := Nat.primesLE m \ n.primeFactors
  have h := Finset.le_card_sdiff n.primeFactors (Nat.primesLE m)
  have hs : 1 < s.card := by dsimp [s]; omega
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hpm,hpn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqm,hqn⟩ := Finset.mem_sdiff.mp hq
  exact ⟨p,hpm,q,hqm,hpq,
    fun hd => hpn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpm).2,hd,hn⟩),
    fun hd => hqn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hqm).2,hd,hn⟩)⟩

private def cap (k : ℕ) : ℕ := if k ≤ 8 then 29 else if k ≤ 15 then 59 else 317

set_option maxRecDepth 4000 in
private theorem numerical :
    ∀ i : Fin 64, 8 ≤ i.val →
      i.val+2 ≤ (Nat.primesLE (cap i.val)).card ∧
      (i.val+3) * (cap i.val)^2 ≤
        (i.val+2)^(i.val-(Nat.primesLE (i.val+1)).card) := by decide +kernel

private theorem mid_primes {n : ℕ} (hn : 1000000 ≤ n) (hk : n.primeFactors.card < 64) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n ∧
      (n.primeFactors.card+3) * (∏ r ∈ n.primeFactors.filter (· ≤ n.primeFactors.card+1), r)
        * p * q ≤ n := by
  let k := n.primeFactors.card
  let small := n.primeFactors.filter (· ≤ k+1)
  have hn₀ : n ≠ 0 := by omega
  by_cases hk₈ : k < 8
  · have ht : (Nat.primesLE 23).card = 9 := by decide
    obtain ⟨p,hp,q,hq,hd,hpn,hqn⟩ := two_missing hn₀ (m := 23) (by change k+2 ≤ _; omega)
    have h23 : ∀ x ∈ Nat.primesLE 23, ∀ y ∈ Nat.primesLE 23, x ≠ y → x*y ≤ 437 := by decide
    have hpq := h23 p hp q hq hd
    have hsmall : small ⊆ Nat.primesLE 8 := by
      intro r hr
      obtain ⟨hr,hk'⟩ := mem_filter.mp hr
      exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hr⟩
    have hprod : (∏ r ∈ small, r) ≤ ∏ r ∈ Nat.primesLE 8, r :=
      prod_le_prod_of_subset_of_one_le' hsmall fun x hx _ => (Nat.mem_primesLE.mp hx).2.one_le
    have ht8 : (∏ r ∈ Nat.primesLE 8, r) = 210 := by decide
    rw [ht8] at hprod
    refine ⟨p,q,(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hq).2,hd,hpn,hqn,?_⟩
    change (k+3) * (∏ r ∈ small, r) * p * q ≤ n
    rw [Nat.mul_assoc _ p q]
    calc
      _ ≤ (10 * 210) * 437 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hprod) hpq
      _ ≤ n := by omega
  · obtain ⟨hcard,hscale⟩ := numerical ⟨k,hk⟩ (by simpa using Nat.le_of_not_gt hk₈)
    obtain ⟨p,hp,q,hq,hd,hpn,hqn⟩ := two_missing hn₀ hcard
    have hple : p ≤ cap k := Nat.le_of_mem_primesLE hp
    have hqle : q ≤ cap k := Nat.le_of_mem_primesLE hq
    let big := n.primeFactors.filter (fun r => ¬r ≤ k+1)
    have hs : small ⊆ Nat.primesLE (k+1) := by
      intro r hr
      obtain ⟨hr,hrk⟩ := mem_filter.mp hr
      exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hr⟩
    have hc : small.card + big.card = k := Finset.card_filter_add_card_filter_not ..
    have hcount : k - (Nat.primesLE (k+1)).card ≤ big.card := by
      have := card_le_card hs
      omega
    have hbig : (k+2)^big.card ≤ ∏ r ∈ big, r := Finset.pow_card_le_prod big id (k+2)
      fun x hx => by have := (mem_filter.mp hx).2; dsimp; omega
    have hprod : (∏ r ∈ small, r)*(∏ r ∈ big, r) = ∏ r ∈ n.primeFactors, r :=
      Finset.prod_filter_mul_prod_filter_not ..
    have hpq : p*q ≤ (cap k)^2 := by rw [pow_two]; exact Nat.mul_le_mul hple hqle
    have hscale' : (k+3)*(p*q) ≤ ∏ r ∈ big, r := calc
      _ ≤ (k+3)*(cap k)^2 := Nat.mul_le_mul_left _ hpq
      _ ≤ _ := hscale
      _ ≤ (k+2)^big.card := Nat.pow_le_pow_right (by omega) hcount
      _ ≤ _ := hbig
    refine ⟨p,q,(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hq).2,hd,hpn,hqn,?_⟩
    change (k+3)*(∏ r ∈ small, r)*p*q ≤ n
    calc
      _ = (∏ r ∈ small, r)*((k+3)*(p*q)) := by ring
      _ ≤ (∏ r ∈ small, r)*(∏ r ∈ big, r) := Nat.mul_le_mul_left _ hscale'
      _ ≤ n := by rw [hprod]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)

end Perry

/- Bertrand’s postulate supplies the missing primes when k is at least 64. -/

namespace Perry

private theorem dyadic_card (m : ℕ) : m ≤ (2 ^ m).primesLE.card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2^m) (by positivity)
    have hstep : 2 ^ (m+1) = 2 * 2^m := by rw [pow_succ, Nat.mul_comm]
    have hinc : insert p ((2^m).primesLE) ⊆ (2^(m+1)).primesLE := by
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hm
      · exact Nat.mem_primesLE.mpr ⟨hstep ▸ he ▸ hle, he ▸ hp⟩
      · obtain ⟨hxl,hxp⟩ := Nat.mem_primesLE.mp hm
        exact Nat.mem_primesLE.mpr ⟨by rw [hstep]; omega,hxp⟩
    have hnew : p ∉ (2^m).primesLE := fun h => (Nat.not_le_of_gt hgt) (Nat.le_of_mem_primesLE h)
    have hc := Finset.card_le_card hinc
    rw [Finset.card_insert_of_notMem hnew] at hc
    omega

private theorem missing_primes (n : ℕ) (hn : n ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n ∧
      p ≤ 2^(n.primeFactors.card+2) ∧ q ≤ 2^(n.primeFactors.card+2) := by
  obtain ⟨p, hp, q, hq, hpq, hpn, hqn⟩ := two_missing (n := n) hn (dyadic_card (n.primeFactors.card + 2))
  obtain ⟨hple, hp⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqle, hq⟩ := Nat.mem_primesLE.mp hq
  exact ⟨p, q, hp, hq, hpq, hpn, hqn, hple, hqle⟩

private theorem small_card (n k : ℕ) :
    (n.primeFactors.filter (· ≤ k+1)).card ≤ (k+1)/2+1 := by
  let f (x : ℕ) := if x=2 then 0 else x/2
  have h := Finset.card_le_card_of_injOn (s:=n.primeFactors.filter (· ≤ k+1))
    (t:=Finset.range ((k+1)/2+1)) f (by
      intro x hx
      obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
      change f x ∈ Finset.range _
      apply Finset.mem_range.mpr
      simp only [f]
      split <;> omega) (by
      intro x hx y hy he
      have px := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
      have py := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1
      have hx2 := px.two_le
      have hy2 := py.two_le
      have ox := px.eq_two_or_odd
      have oy := py.eq_two_or_odd
      by_cases hx' : x = 2 <;> by_cases hy' : y = 2 <;> simp [f,hx',hy'] at he <;> omega)
  simpa using h

private theorem linear_le_pow_two (l : ℕ) (hl : 5 ≤ l) : 2*l+6 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem pow_bounds (k l : ℕ) (hk : 64 ≤ k) (hl : k ≤ 2*l+3) :
    (k+3) * 2^(k+2) * 2^(k+2) ≤ 64^l := by
  have hx : k+3 ≤ 2^l := (show k+3 ≤ 2*l+6 by omega).trans (linear_le_pow_two l (by omega))
  calc
    _ ≤ 2^l * 2^(k+2) * 2^(k+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
    _ = 2^(l+(k+2)+(k+2)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2^(6*l) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 64^l := by rw [pow_mul]; norm_num

private theorem large_primes (n : ℕ) (hk : 64 ≤ n.primeFactors.card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬p ∣ n ∧ ¬q ∣ n ∧
      (n.primeFactors.card+3) * (∏ r ∈ n.primeFactors.filter (· ≤ n.primeFactors.card+1), r) *
        p * q ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  let k := n.primeFactors.card
  let small := n.primeFactors.filter (· ≤ k+1)
  let large := n.primeFactors.filter (fun r => ¬r ≤ k+1)
  let B := ∏ r ∈ small, r
  have htot : small.card + large.card = k := Finset.card_filter_add_card_filter_not _
  have hs : small.card ≤ (k+1)/2+1 := small_card n k
  have hlen : k ≤ 2*large.card+3 := by omega
  have hprod : 64^large.card ≤ ∏ p ∈ large, p := by
    calc
      _ = ∏ _ ∈ large, (64:ℕ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod' fun r hr => by
        have hh := (Finset.mem_filter.mp hr).2
        change ¬r ≤ k+1 at hh
        change 64 ≤ k at hk
        omega
  obtain ⟨p,q,hp,hq,hpq,hpn,hqn,hp',hq'⟩ := missing_primes n hn
  refine ⟨p,q,hp,hq,hpq,hpn,hqn,?_⟩
  change (k+3)*B*p*q ≤ n
  calc
    _ = B*((k+3)*p*q) := by ring
    _ ≤ B*((k+3)*2^(k+2)*2^(k+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp') hq')
    _ ≤ B*64^large.card := Nat.mul_le_mul_left _ (pow_bounds k large.card hk hlen)
    _ ≤ B*(∏ r ∈ large, r) := Nat.mul_le_mul_left _ hprod
    _ = ∏ r ∈ n.primeFactors, r := Finset.prod_filter_mul_prod_filter_not _ _ _
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

end Perry

/- Construct the summands and exclude common divisors by the pigeonhole principle. -/

namespace Perry

open Finset

theorem crt_rep {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : ¬p ∣ n) (hqn : ¬q ∣ n)
    (hsize : (n.primeFactors.card+3) * (∏ r ∈ n.primeFactors.filter (· ≤ n.primeFactors.card+1), r) * p * q ≤ n) :
    ∃ a b : ℕ, 1 < a ∧ ¬ Nat.Prime a ∧ 1 < b ∧ ¬ Nat.Prime b ∧
      Nat.Coprime a b ∧ a+b=n := by
  classical
  let k := n.primeFactors.card
  let S := n.primeFactors.filter (· ≤ k+1)
  let B := ∏ r ∈ S, r
  have hb : B ∣ n := (Finset.prod_dvd_prod_of_subset S n.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hB := Nat.pos_of_dvd_of_pos hb hn
  have hpc := (hp.coprime_iff_not_dvd.mpr hpn).coprime_dvd_right hb
  have hqc := (hq.coprime_iff_not_dvd.mpr hqn).coprime_dvd_right hb
  have hpair := (Nat.coprime_primes hp hq).mpr hpq
  let t := Nat.chineseRemainder hpair 0 n
  have hcross : B.Coprime (p*q) := hpc.symm.mul_right hqc.symm
  let x := Nat.chineseRemainder hcross 1 t
  let M := B*(p*q)
  have hM : 0 < M := Nat.mul_pos hB (Nat.mul_pos hp.pos hq.pos)
  have hbl : B ∣ M := dvd_mul_right _ _
  have hpql : p*q ∣ M := dvd_mul_left _ _
  have hpl : p ∣ M := (dvd_mul_right p q).trans hpql
  have hql : q ∣ M := (dvd_mul_left q p).trans hpql
  have hxlt : (x:ℕ) < M := Nat.chineseRemainder_lt_mul hcross 1 t hB.ne' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hbound : (k+3)*M ≤ n := by simpa [k,B,S,M,mul_assoc] using hsize
  have hpM : p < M := by
    have hh := Nat.le_of_dvd hM hpql
    have hmul := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    omega
  have hqM : q ≤ M := Nat.le_of_dvd hM hql
  let F (i : Fin (k+1)) : ℕ := x.val+(i.val+1)*M
  have hfm (i) : F i ≡ x.val [MOD M] := Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl
  have hfb (i) : F i ≡ 1 [MOD B] := ((hfm i).of_dvd hbl).trans x.property.1
  have hfp (i) : p ∣ F i := Nat.modEq_zero_iff_dvd.mp <|
    ((hfm i).of_dvd hpl).trans ((x.property.2.of_dvd (dvd_mul_right p q)).trans t.property.1)
  have hfq (i) : F i ≡ n [MOD q] :=
    ((hfm i).of_dvd hql).trans ((x.property.2.of_dvd (dvd_mul_left q p)).trans t.property.2)
  have exists_good : ∃ i, (F i).Coprime n := by
    by_contra! hall
    have bad (i : Fin (k+1)) : ∃ r : n.primeFactors, (r:ℕ) ∣ F i := by
      obtain ⟨r,hr,hri,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hall i)
      exact ⟨⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.ne'⟩⟩,hri⟩
    choose badPrime badDvd using bad
    obtain ⟨i,j,hinj,he⟩ := Fintype.exists_ne_map_eq_of_card_lt badPrime (by simp [k])
    let r := (badPrime i : ℕ)
    have hri : r ∣ F i := badDvd i
    have hrj : r ∣ F j := by
      change (badPrime i : ℕ) ∣ F j
      rw [he]
      exact badDvd j
    have hrmem : r ∈ n.primeFactors := (badPrime i).property
    obtain ⟨hr,hrn,_⟩ := Nat.mem_primeFactors.mp hrmem
    have hrB : ¬r ∣ B := by
      intro hd
      have h1 : r ∣ 1 := Nat.modEq_zero_iff_dvd.mp (((hfb i).of_dvd hd).symm.trans hri.modEq_zero_nat)
      exact hr.not_dvd_one h1
    have hrl : k+1 < r := by
      by_contra! hle
      exact hrB (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hrmem,hle⟩))
    have hrp : r ≠ p := by rintro rfl; exact hpn hrn
    have hrq : r ≠ q := by rintro rfl; exact hqn hrn
    have hrM : r.Coprime M := (hr.coprime_iff_not_dvd.mpr hrB).mul_right
      (((Nat.coprime_primes hr hp).mpr hrp).mul_right ((Nat.coprime_primes hr hq).mpr hrq))
    have heq : F i ≡ F j [MOD r] := hri.modEq_zero_nat.trans hrj.zero_modEq_nat
    have he1 : (i.val+1)*M ≡ (j.val+1)*M [MOD r] := Nat.ModEq.add_left_cancel' x.val heq
    have he2 : i.val+1 ≡ j.val+1 [MOD r] := Nat.ModEq.cancel_right_of_coprime hrM he1
    have he3 := Nat.ModEq.add_right_cancel' 1 he2
    exact hinj (Fin.ext <| he3.eq_of_lt_of_lt (i.isLt.trans hrl) (j.isLt.trans hrl))
  obtain ⟨i,hc⟩ := exists_good
  have hlo : p < F i := by
    have hi := Nat.mul_le_mul_right M (show 1 ≤ i.val+1 by omega)
    dsimp [F]
    simp only [one_mul] at hi
    omega
  have hi := Nat.mul_le_mul_right M (show i.val+1 ≤ k+1 by have := i.isLt; omega)
  have hup : F i < (k+2)*M := by
    calc
      x.val+(i.val+1)*M < M+(i.val+1)*M := Nat.add_lt_add_right hxlt _
      _ ≤ M+(k+1)*M := Nat.add_le_add_left hi _
      _ = (k+2)*M := by ring
  have hmore : q < n-F i := by
    change ((k+2)+1)*M ≤ n at hbound
    rw [Nat.add_mul,one_mul] at hbound
    omega
  have hsmall : F i ≤ n := by omega
  have hqdiv : q ∣ n - F i := (Nat.modEq_iff_dvd' hsmall).mp (hfq i)
  exact ⟨F i,n-F i,hp.one_lt.trans hlo,Nat.not_prime_of_dvd_of_lt (hfp i) hp.two_le hlo,
    hq.one_lt.trans hmore,Nat.not_prime_of_dvd_of_lt hqdiv hq.two_le hmore,
    (Nat.coprime_sub_self_right hsmall).mpr hc,by omega⟩

end Perry

/- A finite residue table covers all integers from 5000 to 999999. -/

namespace Perry

private abbrev Representation (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ ¬a.Prime ∧ 1 < b ∧ ¬b.Prime ∧ a.Coprime b ∧ a+b=n

private theorem list_prod_dvd (n : ℕ) (xs : List ℕ) (hp : xs.Pairwise Nat.Coprime)
    (hd : ∀ a ∈ xs, a ∣ n) : xs.prod ∣ n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.pairwise_cons.mp hp
    exact (Nat.coprime_list_prod_right_iff.mpr ha).mul_dvd_of_dvd_of_dvd
      (hd a (by simp)) (ih hx (fun b hb => hd b (by simp [hb])))

private theorem min_pow_le_prod (t : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, t ≤ a) :
    t^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, pow_succ, List.prod_cons]
    rw [Nat.mul_comm (t ^ xs.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private def moduli : List ℕ := [3,5,7,11,13,17,19]

private theorem choose_modulus (n : ℕ) (hn : 0 < n) (hu : n < 1000000) :
    ∃ q ∈ moduli, n % q ≠ 0 := by
  by_contra! h
  have hd := list_prod_dvd n moduli (by decide) fun q hq => Nat.dvd_of_mod_eq_zero (h q hq)
  have hh := Nat.le_of_dvd hn hd
  change 4849845 ≤ n at hh
  omega

private theorem coprime_row_member (n : ℕ) (xs : List ℕ) (hn : 0<n) (hu : n<1000000)
    (hlen : xs.length=5) (hp : xs.Pairwise Nat.Coprime)
    (hmin : ∀ a ∈ xs, ∀ d : Fin 17, 2 ≤ d.val → a % d.val ≠ 0) : ∃ a ∈ xs, a.Coprime n := by
  by_contra! h
  let gs := xs.map (fun a => a.gcd n)
  have hpair : gs.Pairwise Nat.Coprime := by
    apply List.pairwise_map.mpr
    apply hp.imp
    intro a b hab
    exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left b n)
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left a n) hab)
  have hd : gs.prod ∣ n := by
    apply list_prod_dvd n gs hpair
    intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact Nat.gcd_dvd_right _ _
  have hbig := min_pow_le_prod 17 gs (by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have hne : a.gcd n ≠ 1 := h a ha
    have hgpos := Nat.gcd_pos_of_pos_right a hn
    by_contra! hlt
    exact hmin a ha ⟨a.gcd n,hlt⟩ (by change 2 ≤ a.gcd n; omega)
      (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a n)))
  have hle := Nat.le_of_dvd hn hd
  simp only [gs,List.length_map,hlen] at hbig
  dsimp only [gs] at hle
  omega

/-- Five pairwise coprime composites in each nonzero residue class used below. -/
private def coverRow : ℕ → ℕ → List ℕ
  | 3, 1 => [289, 361, 529, 841, 961]
  | 3, 2 => [323, 713, 1073, 1763, 2867]
  | 5, 1 => [361, 391, 841, 961, 1591]
  | 5, 2 => [437, 527, 1247, 1517, 2867]
  | 5, 3 => [323, 713, 1073, 1763, 2773]
  | 5, 4 => [289, 529, 589, 1189, 1369]
  | 7, 1 => [323, 841, 1219, 1457, 1681]
  | 7, 2 => [289, 667, 779, 961, 1591]
  | 7, 3 => [437, 493, 1333, 1739, 2173]
  | 7, 4 => [361, 529, 697, 1369, 1537]
  | 7, 5 => [551, 901, 943, 2021, 2077]
  | 7, 6 => [391, 1007, 1147, 1189, 3149]
  | 11, 1 => [529, 551, 1343, 1739, 1849]
  | 11, 2 => [629, 893, 1333, 1817, 2059]
  | 11, 3 => [289, 817, 1081, 1147, 2291]
  | 11, 4 => [323, 851, 961, 1247, 2501]
  | 11, 5 => [731, 841, 1369, 1457, 1501]
  | 11, 6 => [391, 589, 1073, 2173, 3053]
  | 11, 7 => [667, 799, 1349, 1591, 2449]
  | 11, 8 => [437, 899, 1207, 2021, 2747]
  | 11, 9 => [361, 493, 713, 1681, 2209]
  | 11, 10 => [527, 703, 989, 1363, 2419]
  | 13, 1 => [391, 703, 1457, 1769, 2419]
  | 13, 2 => [899, 1003, 1081, 1159, 2173]
  | 13, 3 => [289, 1121, 1147, 1537, 1849]
  | 13, 4 => [589, 667, 901, 1369, 1681]
  | 13, 5 => [551, 629, 1357, 1643, 2501]
  | 13, 6 => [799, 851, 1007, 1189, 1891]
  | 13, 7 => [527, 943, 1073, 1957, 2867]
  | 13, 8 => [437, 697, 1711, 2257, 2491]
  | 13, 9 => [529, 841, 893, 1517, 1751]
  | 13, 10 => [361, 1037, 1219, 1271, 1739]
  | 13, 11 => [323, 713, 1363, 1961, 3053]
  | 13, 12 => [493, 779, 961, 1403, 2183]
  | 17, 1 => [817, 851, 1769, 2449, 2993]
  | 17, 2 => [529, 1073, 1957, 2263, 2501]
  | 17, 3 => [989, 1159, 1363, 2077, 3403]
  | 17, 4 => [361, 667, 1517, 1891, 2537]
  | 17, 5 => [1501, 1739, 1909, 1943, 2419]
  | 17, 6 => [703, 1247, 1927, 2369, 2573]
  | 17, 7 => [551, 1333, 2047, 2183, 3713]
  | 17, 8 => [841, 943, 1147, 1691, 2881]
  | 17, 9 => [893, 961, 1369, 1403, 2117]
  | 17, 10 => [1081, 1387, 1591, 1829, 2407]
  | 17, 11 => [589, 1541, 1711, 2867, 3071]
  | 17, 12 => [437, 1457, 1763, 2987, 3293]
  | 17, 13 => [1271, 1577, 1679, 1849, 2257]
  | 17, 14 => [779, 1357, 2479, 2581, 3193]
  | 17, 15 => [899, 1273, 1681, 1817, 2021]
  | 17, 16 => [713, 1121, 1189, 2209, 2923]
  | 19, 1 => [799, 989, 1369, 1711, 3193]
  | 19, 2 => [629, 667, 2263, 2491, 3403]
  | 19, 3 => [1219, 1333, 1751, 2701, 2929]
  | 19, 4 => [289, 1961, 2759, 2911, 2987]
  | 19, 5 => [841, 1411, 1829, 2209, 2323]
  | 19, 6 => [899, 1241, 1849, 2419, 3293]
  | 19, 7 => [1147, 1679, 1717, 2021, 2059]
  | 19, 8 => [901, 1357, 1927, 2117, 2573]
  | 19, 9 => [731, 1073, 1643, 1681, 1909]
  | 19, 10 => [713, 1207, 1739, 2537, 2993]
  | 19, 11 => [391, 961, 1189, 3127, 3431]
  | 19, 12 => [943, 1247, 1513, 3071, 3337]
  | 19, 13 => [697, 1457, 2369, 2407, 3053]
  | 19, 14 => [527, 1363, 1591, 2047, 4897]
  | 19, 15 => [851, 1003, 1763, 3131, 4727]
  | 19, 16 => [529, 1517, 2201, 2581, 2771]
  | 19, 17 => [1081, 1271, 1537, 2183, 3247]
  | 19, 18 => [493, 1633, 2279, 2773, 4141]
  | _, _ => []

private abbrev ValidRow (q r : ℕ) : Prop :=
  (coverRow q r).length = 5 ∧ (coverRow q r).Pairwise Nat.Coprime ∧
    ∀ a ∈ coverRow q r, 1 < a ∧
      (∃ d ∈ List.range 80, 2 ≤ d ∧ d < a ∧ a % d = 0) ∧
      a+q < 5000 ∧ a%q = r ∧ (∀ d : Fin 17, 2 ≤ d.val → a % d.val ≠ 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private theorem checked_rows : ∀ q r : Fin 20,
    q.val ∈ moduli → 0 < r.val → r.val < q.val → ValidRow q.val r.val := by decide

theorem modular_rep (n : ℕ) (hn : 5000 ≤ n) (hu : n < 1000000) : Representation n := by
  obtain ⟨q, hq, hr⟩ := choose_modulus n (by omega) hu
  have hqs : 2 ≤ q ∧ q < 20 := by
    simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hq
    omega
  have hlt := Nat.mod_lt n (by omega : 0 < q)
  let r := n % q
  have hv : ValidRow q r := checked_rows ⟨q,hqs.2⟩ ⟨r, hlt.trans hqs.2⟩ hq (by dsimp [r]; omega) hlt
  obtain ⟨hlen,hpair,hrow⟩ := hv
  obtain ⟨a,ha,hcop⟩ := coprime_row_member n (coverRow q r) (by omega) hu hlen hpair
    (fun x hx => (hrow x hx).2.2.2.2)
  obtain ⟨hal, hap, haq, har, _⟩ := hrow a ha
  have hdiv : q ∣ n-a := (Nat.modEq_iff_dvd' (by omega)).mp har
  obtain ⟨d,_,hd,hda,hmod⟩ := hap
  have haNot : ¬a.Prime := by
    intro hprime
    rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hmod) with e | e <;> omega
  refine ⟨a,n-a,hal,haNot,by omega,?_,(Nat.coprime_sub_self_right (by omega)).mpr hcop,by omega⟩
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with heq | heq <;> omega

end Perry

/- Thirty-eight factor triples cover the remaining even integers, starting at 212. -/

namespace Perry

/-- In a triple (u,v,d), the first summand is u*v and d divides the second. -/
private def smallWitnesses : List (ℕ × ℕ × ℕ) := [
  (17,17,3), (17,19,3), (13,13,5), (11,11,5), (11,13,5), (11,37,5),
  (19,19,7), (11,11,7), (13,13,7), (19,29,7), (23,31,7), (17,29,7),
  (7,23,3), (29,37,5), (7,7,3), (11,19,7), (11,17,5), (11,19,5),
  (13,19,7), (13,19,11), (13,23,3), (19,29,17), (23,43,13), (11,11,17),
  (19,23,5), (7,29,17), (11,11,13), (11,19,31), (13,29,11), (13,37,11),
  (17,29,19), (17,37,13), (7,7,13), (7,31,11), (11,13,23), (11,29,31),
  (11,37,23), (13,37,31)]

private def smallWitnessOK (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (u, v, d) := w
  let a := u*v
  let b := n-a
  decide (2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ d ∧ d < b ∧ b%d = 0 ∧ a.gcd n = 1)

private theorem smallWitness_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : smallWitnessOK n w = true) :
    Representation n := by
  obtain ⟨u,v,d⟩ := w
  let a := u*v
  let b := n-a
  have hh : 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ d ∧ d < b ∧ b%d = 0 ∧ a.Coprime n :=
    of_decide_eq_true h
  obtain ⟨hu,hv,hd,hdb,hdvd,hcop⟩ := hh
  have hua : u < a := by
    have := Nat.mul_lt_mul_of_pos_left (show 1 < v by omega) (show 0 < u by omega)
    simpa [a] using this
  have han : a ≤ n := by dsimp [b] at hdb; omega
  refine ⟨a,b,by omega,Nat.not_prime_of_dvd_of_lt (dvd_mul_right u v) hu hua,
    by omega,Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd) hd hdb,
    (Nat.coprime_sub_self_right han).mpr hcop,?_⟩
  dsimp [b]
  omega

private theorem small_coverage : ∀ i : Fin 2394,
    smallWitnesses.any (smallWitnessOK (2*(106+i.val))) = true := by decide +kernel

theorem small_rep (n : ℕ) (hn : 210 < n) (he : Even n) (hu : n < 5000) :
    Representation n := by
  obtain ⟨k, rfl⟩ := he
  let i : Fin 2394 := ⟨k-106,by omega⟩
  have h := small_coverage i
  have hindex : 2*(106+i.val) = k+k := by dsimp [i]; omega
  rw [hindex] at h
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  exact smallWitness_sound hw

end Perry

theorem OMA.solution : type_of% @OMA.S_oeis_a080289.main := by
  intro n hn he
  by_cases hfinite : n < 1000000
  · by_cases hsmall : n < 5000
    · exact Perry.small_rep n hn he hsmall
    · exact Perry.modular_rep n (by omega) hfinite
  obtain ⟨p, q, hp, hq, hpq, hpn, hqn, hsize⟩ :=
    if hk : n.primeFactors.card < 64 then Perry.mid_primes (n := n) (by omega) hk
    else Perry.large_primes n (by omega)
  exact Perry.crt_rep (by omega) hp hq hpq hpn hqn hsize

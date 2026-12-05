import OMAStatements.S_oeis_a359416
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.Cofinite

/-! # The right-to-left indexing of open dyadic blocks -/
namespace Conjectures.ReverseDoudna

export OMA.S_oeis_a359416 (base mirror)

theorem base_pos (n : ℕ) : 0<base n := Nat.pow_pos (by decide)

theorem base_le {n : ℕ} (hn : 0<n) : base n ≤ n := Nat.pow_log_le_self _ hn.ne'

theorem upper (n : ℕ) : n < 2*base n := by
  simpa [base,pow_succ'] using Nat.lt_pow_succ_log_self (b:=2) (by decide) n

theorem base_eq {n d : ℕ} (h : 2^d ≤ n) (u : n < 2*2^d) : base n = 2^d := by
  have := Nat.log_eq_of_pow_le_of_lt_pow h (by simpa [pow_succ'] using u)
  simp [base,this]

theorem base_pow (d : ℕ) : base (2^d)=2^d := by simp [base,Nat.log_pow (by decide : 1<2)]

theorem mirror_pow (d : ℕ) : mirror (2^d)=2^d := by simp [mirror,base_pow]

theorem mirror_interior {n : ℕ} (hn : 0<n) (he : n≠base n) :
    base n<mirror n ∧ mirror n<2*base n := by
  have h₁ := base_le hn
  have h₂ := upper n
  simp only [mirror,hn.ne',he,or_self, ↓reduceIte]
  omega

theorem mirror_base (n : ℕ) : base (mirror n)=base n := by
  by_cases h : n=0 ∨ n=base n
  · simp [mirror,h]
  · push_neg at h
    have b := mirror_interior (Nat.pos_of_ne_zero h.1) h.2
    exact base_eq b.1.le b.2

theorem mirror_involutive (n : ℕ) : mirror (mirror n)=n := by
  by_cases h : n=0 ∨ n=base n
  · have e : mirror n=n := if_pos h
    rw [e,e]
  · push_neg at h
    have b := mirror_interior (Nat.pos_of_ne_zero h.1) h.2
    have pos := base_pos n
    have h0 : mirror n≠0 := by omega
    have hb : mirror n≠base (mirror n) := by rw [mirror_base]; omega
    rw [mirror,if_neg (not_or.mpr ⟨h0,hb⟩),mirror_base]
    rw [mirror,if_neg (not_or.mpr h)]
    have := upper n
    omega

theorem mirror_pos {n : ℕ} (hn : 0<n) : 0<mirror n := by
  by_cases h : n=base n
  · rw [mirror,if_pos (Or.inr h)]; exact hn
  · exact (base_pos _).trans (mirror_interior hn h).1

theorem mirror_lt_twice (n : ℕ) : mirror n<2*base n := by
  rw [← mirror_base n]
  exact upper _

theorem base_double {n : ℕ} (hn : 0<n) : base (2*n)=2*base n := by
  unfold base
  rw [Nat.mul_comm 2 n,Nat.log_mul_base (by decide) hn.ne',pow_succ']

theorem mirror_double (n : ℕ) : mirror (2*n)=2*mirror n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · decide
  have hd := base_double hn
  by_cases h : n=base n
  · have e : 2*n=base (2*n) := by omega
    rw [mirror,if_pos (Or.inr e),mirror,if_pos (Or.inr h)]
  · have hd' : 2*n≠base (2*n) := by omega
    rw [mirror,if_neg (not_or.mpr ⟨by omega,hd'⟩),mirror,if_neg (not_or.mpr ⟨hn.ne',h⟩),hd]
    omega

theorem mirror_odd {n : ℕ} (hn : n%2=1) : mirror n%2=1 := by
  by_contra! h
  have e : mirror n=2*(mirror n/2) := by omega
  have eq := congrArg mirror e
  rw [mirror_involutive,mirror_double] at eq
  omega

theorem base_even {n : ℕ} (hn : 2 ≤ n) : base n%2=0 := by
  have hd : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hn)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.log 2 n≠0 by omega)
  simp [base,hk,pow_succ]

theorem mirror_below {k d : ℕ} (hk : k<2^d) : mirror k<2^d := by
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · simpa [mirror] using Nat.pow_pos (n:=d) (by decide : 0<2)
  · have he : Nat.log 2 k < d := Nat.log_lt_of_lt_pow hp.ne' hk
    exact (mirror_lt_twice k).trans_le (by
      rw [base,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) he)

theorem parent_lt {t : ℕ} (ht : 0<t) (hi : t≠base t) : mirror (t-base t)<t := by
  have hb := base_le ht
  have hu := upper t
  have hk : t-base t<base t := by omega
  exact (mirror_below hk).trans_le hb

end Conjectures.ReverseDoudna

/-! # A constructive recursion in the chronological order of A359416 -/
namespace Conjectures.ReverseDoudna
open Finset Filter
noncomputable section

export OMA.S_oeis_a359416 (usable next value sequence)

def seen (t : ℕ) := Finset.univ.image (fun i : Fin t => value i.val)

theorem mem_seen {m t : ℕ} : m ∈ seen t ↔ ∃ i<t, value i=m := by
  simp only [seen,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩

theorem value_zero : value 0=0 := by rw [value]; rfl

theorem value_power (d : ℕ) : value (2^d)=2^d := by
  rw [value,base_pow]
  simp [Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2))]

theorem value_rest {t : ℕ} (ht : 0<t) (he : t≠base t) :
    value t = next (seen t) (value (mirror (t-base t))) := by
  rw [value,dif_neg ht.ne',dif_neg he,dif_pos (parent_lt ht he)]
  rfl

private theorem next_spec (s : Finset ℕ) {x : ℕ} (hx : 0<x) :
    usable s x (next s x) ∧ ∀ m, usable s x m → next s x ≤ m := by
  classical
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (s.sup id+3)
  have hb : p ≤ x*p := Nat.le_mul_of_pos_left _ hx
  have ex : ∃ m, usable s x m := ⟨x*p,fun h => by
    have : x*p ≤ s.sup id := Finset.le_sup (f:=id) h
    omega,p,hprime,by omega,rfl⟩
  rw [next,dif_pos ex]
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

theorem value_pos {t : ℕ} (ht : 0<t) : 0<value t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t=base t
    · rw [value,dif_neg ht.ne',dif_pos he]; exact ht
    · have hb := base_le ht
      have hpos := ih _ (parent_lt ht he) (mirror_pos (by omega))
      obtain ⟨p,hp,_,e⟩ := (next_spec (seen t) hpos).1.2
      rw [value_rest ht he,e]
      exact Nat.mul_pos hpos hp.pos

theorem step {t : ℕ} (ht : 0<t) (he : t≠base t) :
    usable (seen t) (value (mirror (t-base t))) (value t) ∧
    ∀ m, usable (seen t) (value (mirror (t-base t))) m → value t ≤ m := by
  have hb := base_le ht
  rw [value_rest ht he]
  exact next_spec _ (value_pos (mirror_pos (by omega)))

theorem fixed {t : ℕ} (he : t=base t) : value t=t := by
  calc value t = value (2^Nat.log 2 t) := congrArg value he
       _ = _ := (value_power _).trans he.symm

theorem power_preimage {i d : ℕ} (h : value i=2^d) : i=2^d := by
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [value_zero] at h
    exact h
  by_cases e : i=base i
  · rwa [fixed e] at h
  obtain ⟨p,hp,hp2,he⟩ := (step hi e).1.2
  have hd : p ∣ 2^d := h ▸ he ▸ dvd_mul_left _ _
  exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))).elim

theorem fresh {i t : ℕ} (hit : i<t) : value i≠value t := by
  intro eq
  have ht : 0<t := by omega
  by_cases he : t=base t
  · rw [fixed he] at eq
    have h : i=base t := power_preimage (eq.trans he)
    omega
  · exact (step ht he).1.1 (mem_seen.mpr ⟨i,hit,eq⟩)

theorem value_injective : Function.Injective value := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (fresh h eq).elim
  · exact h
  · exact (fresh h eq.symm).elim

end
end Conjectures.ReverseDoudna

/-! # Coverage by repeated visits to every parent in the reversed Doudna tree -/
namespace Conjectures.ReverseDoudna
open Finset Filter

theorem lift_odd_prime {i p : ℕ} (hi : 0<i) (hp : p.Prime) (hp2 : p≠2) :
    ∃ t, value t=value i*p := by
  by_contra! absent
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (value_injective.nat_tendsto_atTop.eventually_gt_atTop (value i*p))
  let k := mirror i
  let d := N+k+1
  have hk : 0<k := mirror_pos hi
  have hd : d<2^d := Nat.lt_pow_self (by decide)
  have hdk : k<2^d := by dsimp [d] at *; omega
  let t := 2^d+k
  have hb : base t=2^d := base_eq (Nat.le_add_right _ _) (by dsimp [t]; omega)
  have ht : 0<t := by dsimp [t]; omega
  have he : t≠base t := by rw [hb]; dsimp [t]; omega
  have hparent : mirror (t-base t)=i := by rw [hb]; simp [t,k,mirror_involutive]
  have h := (step ht he).2
  rw [hparent] at h
  have bound := h _ ⟨fun H => by obtain ⟨j,_,ej⟩ := mem_seen.mp H;exact absent j ej,
    p,hp,hp2,rfl⟩
  have htN : N≤t := by dsimp [t]; dsimp [d] at *; omega
  exact (Nat.not_le_of_lt (hN t htN)) bound

private theorem multiples_of_power (m : ℕ) (hm : 0<m) : ∀ d, ∃ t, value t=2^d*m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d
    by_cases e : m=1
    · exact ⟨2^d,by rw [e,mul_one,value_power]⟩
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime e
    obtain ⟨j,hj⟩ := Nat.minFac_dvd m
    change m=p*j at hj
    have hjpos : 0<j := by
      by_contra! h
      have e0 : j=0 := by omega
      simp [e0] at hj
      omega
    have hlt : j<m := by rw [hj]; exact lt_mul_of_one_lt_left hjpos hp.one_lt
    by_cases hp2 : p=2
    · obtain ⟨t,ht⟩ := ih j hlt hjpos (d+1)
      exact ⟨t,by rw [ht,hj,hp2,pow_succ,Nat.mul_assoc]⟩
    · obtain ⟨i,hi⟩ := ih j hlt hjpos d
      have hip : 0<i := by
        by_contra! h
        rw [show i=0 by omega,value_zero] at hi
        exact (Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) hjpos)) hi.symm
      obtain ⟨t,ht⟩ := lift_odd_prime hip hp hp2
      exact ⟨t,by rw [ht,hi,hj]; ac_rfl⟩

theorem coverage (m : ℕ) (hm : 0<m) : ∃ n, 0<n ∧ sequence n=m := by
  obtain ⟨t,ht⟩ := multiples_of_power m hm 0
  simp only [pow_zero,one_mul] at ht
  have hp : 0<t := by
    by_contra! h
    rw [show t=0 by omega,value_zero] at ht
    omega
  exact ⟨mirror t,mirror_pos hp,by simpa [sequence,mirror_involutive] using ht⟩

theorem sequence_injective : Function.Injective sequence :=
  value_injective.comp (Function.LeftInverse.injective mirror_involutive)

end Conjectures.ReverseDoudna

/-! # Prime order in the printed, reversed index order -/
namespace Conjectures.ReverseDoudna
open Finset

theorem value_one : value 1=1 := by simpa using value_power 0
theorem value_two : value 2=2 := by simpa using value_power 1

private theorem prime_parent {t : ℕ} (h : (value t).Prime) (h₂ : value t≠2) :
    0<t ∧ t≠base t ∧ mirror (t-base t)=1 ∧ t=base t+1 := by
  have ht : 0<t := by
    by_contra! hz
    rw [show t=0 by omega,value_zero] at h
    exact Nat.not_prime_zero h
  have he : t≠base t := by
    intro e
    have eq : value t=2^Nat.log 2 t := (fixed e).trans e
    have hd : value t ∣ 2^Nat.log 2 t := eq ▸ dvd_rfl
    exact h₂ ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow hd))
  obtain ⟨p,hp,_,eq⟩ := (step ht he).1.2
  have e : p=value t := (Nat.prime_dvd_prime_iff_eq hp h).mp (eq ▸ dvd_mul_left _ _)
  have hv : value (mirror (t-base t))=1 :=
    Nat.eq_of_mul_eq_mul_right hp.pos (by rw [← eq,one_mul,e])
  have hm := value_injective (hv.trans value_one.symm)
  have hmirror1 : mirror 1=1 := by decide
  have eb := congrArg mirror hm
  rw [mirror_involutive,hmirror1] at eb
  exact ⟨ht,he,hm,by omega⟩

private theorem earlier_prime {t p : ℕ} (hp : p.Prime) (hq : (value t).Prime)
    (hlt : p<value t) : ∃ j<t, value j=p := by
  have h₂ : value t≠2 := by have := hp.two_le; omega
  obtain ⟨ht,he,hm,_⟩ := prime_parent hq h₂
  by_cases ep : p=2
  · have h2t : 2<t := by
      by_contra! hb
      have : t=1 ∨ t=2 := by omega
      rcases this with rfl|rfl
      · rw [value_one] at hq
        exact Nat.not_prime_one hq
      · exact h₂ value_two
    exact ⟨2,h2t,value_two.trans ep.symm⟩
  by_contra! no
  have min := (step ht he).2
  rw [hm,value_one] at min
  exact (Nat.not_le_of_lt hlt) (min p ⟨fun H => by
    obtain ⟨j,hj,ej⟩ := mem_seen.mp H
    exact no j hj ej,p,hp,ep,(one_mul _).symm⟩)

private theorem chrono_primes {i j : ℕ} (hij : i<j) (hi : (value i).Prime) (hj : (value j).Prime) :
    value i<value j := by
  rcases lt_trichotomy (value i) (value j) with h|h|h
  · exact h
  · exact (fresh hij h).elim
  · obtain ⟨k,hk,eq⟩ := earlier_prime hj hi h
    have := value_injective eq
    omega

theorem printed_prime_order {i j : ℕ} (hij : i<j) (hi : (sequence i).Prime)
    (hj : (sequence j).Prime) : sequence i<sequence j := by
  by_cases ei : sequence i=2
  · have en := sequence_injective.ne hij.ne
    have := hj.two_le
    omega
  by_cases ej : sequence j=2
  · have em : mirror 2=2 := by decide
    have eq : j=2 := sequence_injective (ej.trans (show sequence 2=2 by simpa [sequence,em] using value_two).symm)
    have dis : i=0 ∨ i=1 := by omega
    rcases dis with rfl|rfl
    · change (value (mirror 0)).Prime at hi
      rw [show mirror 0=0 by decide,value_zero] at hi
      exact (Nat.not_prime_zero hi).elim
    · change (value (mirror 1)).Prime at hi
      rw [show mirror 1=1 by decide,value_one] at hi
      exact (Nat.not_prime_one hi).elim
  have et := (prime_parent hi ei).2.2.2
  have eu := (prime_parent hj ej).2.2.2
  rw [mirror_base] at et eu
  have hlog : Nat.log 2 i ≤ Nat.log 2 j := Nat.log_mono_right hij.le
  have hne : base i≠base j := fun e => hij.ne ((Function.LeftInverse.injective mirror_involutive)
    (by omega))
  have hbase : base i ≤ base j := Nat.pow_le_pow_right (by decide) hlog
  exact chrono_primes (by omega) hi hj

end Conjectures.ReverseDoudna

/-! # Scaling even indices commutes with the reversed greedy construction -/
namespace Conjectures.ReverseDoudna
open Finset

private theorem odd_value {t : ℕ} (ht : t%2=1) : value t%2=1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t=base t
    · rwa [fixed he]
    have ht1 : 2 ≤ t := by
      by_contra! h
      have e : t=1 := by omega
      exact he (e ▸ (show 1=base 1 by decide))
    have hbe := base_even ht1
    have hl := base_le (show 0<t by omega)
    have hparent : (t-base t)%2=1 := by omega
    have hx := ih _ (parent_lt (by omega) he) (mirror_odd hparent)
    obtain ⟨p,hp,h2,eq⟩ := (step (by omega) he).1.2
    have hodd := hp.odd_of_ne_two h2
    obtain ⟨k,hk⟩ := hodd
    rw [eq,Nat.mul_mod,hx,hk]
    omega

private theorem seen_scaled {t : ℕ} (ih : ∀ j<t, value (2*j)=2*value j) (m : ℕ) :
    2*m ∈ seen (2*t) ↔ m ∈ seen t := by
  rw [mem_seen,mem_seen]
  constructor
  · rintro ⟨i,hi,ei⟩
    have he : i=2*(i/2) := by
      by_contra! h
      have odd := odd_value (t:=i) (by omega)
      omega
    have ej := ih (i/2) (by omega)
    rw [← he] at ej
    exact ⟨i/2,by omega,by omega⟩
  · rintro ⟨j,hj,e⟩
    exact ⟨2*j,by omega,by rw [ih j hj,e]⟩

theorem value_double (t : ℕ) : value (2*t)=2*value t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases Nat.eq_zero_or_pos t with rfl|hp
    · simp [value_zero]
    have hb := base_double hp
    by_cases e : t=base t
    · rw [fixed e, fixed (t:=2*t) (by omega)]
    have e2 : 2*t≠base (2*t) := by omega
    have ha := step hp e
    have hc := step (t:=2*t) (by omega) e2
    have par : mirror (2*t-base (2*t))=2*mirror (t-base t) := by
      rw [hb,← Nat.mul_sub_left_distrib,mirror_double]
    have x := ih _ (parent_lt hp e)
    rw [par,x] at hc
    obtain ⟨p,hp',hp2,ep⟩ := ha.1.2
    obtain ⟨q,hq,hq2,eq⟩ := hc.1.2
    apply le_antisymm
    · apply hc.2
      refine ⟨fun hm => ha.1.1 ((seen_scaled ih _).mp hm),p,hp',hp2,?_⟩
      rw [ep,Nat.mul_assoc]
    · have et : value (2*t)=2*(value (mirror (t-base t))*q) := by simpa [Nat.mul_assoc] using eq
      have hv := ha.2 _ ⟨fun hm => hc.1.1 (et ▸ (seen_scaled ih _).mpr hm),q,hq,hq2,rfl⟩
      rw [et]
      exact Nat.mul_le_mul_left _ hv

theorem even_bisection (n : ℕ) : sequence (2*n)=2*sequence n := by
  simp [sequence,mirror_double,value_double]

end Conjectures.ReverseDoudna

/-! # Sycamore's right-to-left variant of the Doudna sequence -/
namespace Conjectures.ReverseDoudna

theorem permutation_order_bisection :
    (Function.Injective sequence ∧ ∀ m, 0<m → ∃ n, 0<n ∧ sequence n=m) ∧
    (∀ i j, i<j → (sequence i).Prime → (sequence j).Prime → sequence i<sequence j) ∧
    ∀ n, sequence (2*n)=2*sequence n :=
  ⟨⟨sequence_injective,coverage⟩,fun _ _ => printed_prime_order,even_bisection⟩

end Conjectures.ReverseDoudna

theorem OMA.solution : type_of% @OMA.S_oeis_a359416.main := Conjectures.ReverseDoudna.permutation_order_bisection

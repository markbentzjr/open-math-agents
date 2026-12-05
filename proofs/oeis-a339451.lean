import OMAStatements.S_oeis_a339451
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! # Indexing the variable-length rows of the mergesort ruler

Row j, numbered from one, lists the exponents 0 through the
2-adic valuation of j. These are the sizes of the successive merges
forced on insertion of item j, with a singleton counted first.
-/

namespace Conjectures.GreedyGray
noncomputable section

def level (j : ℕ) := j.factorization 2
def start : ℕ → ℕ
  | 0 => 0
  | r+1 => start r+level (r+1)+1
theorem start_strict : StrictMono start := strictMono_nat_of_lt_succ fun r => by rw [start];omega
theorem start_ge (r : ℕ) : r≤start r := by
  induction r with
  | zero => simp [start]
  | succ r ih => rw [start];omega

theorem next_exists (n : ℕ) : ∃ r,n<start (r+1) :=
  ⟨n,by have :=start_ge (n+1);omega⟩

def row (n : ℕ) := Nat.find (next_exists n)
def button (n : ℕ) := n-start (row n)
def vertex (n : ℕ) := row n+1-2^button n

theorem in_row (n : ℕ) : start (row n)≤n ∧ n<start (row n+1) := by
  refine ⟨?_,Nat.find_spec (next_exists n)⟩
  cases h : row n with
  | zero => simp [start]
  | succ r =>
    have e : r<row n := by omega
    exact Nat.le_of_not_gt (Nat.find_min (next_exists n) e)

theorem row_at {n r : ℕ} (lo : start r≤n) (hi : n<start (r+1)) : row n=r := by
  have h:=in_row n
  apply le_antisymm
  · exact Nat.find_min' (next_exists n) hi
  · by_contra! bad
    have :=start_strict.monotone (show row n+1≤r by omega)
    omega

theorem button_le (n : ℕ) : button n≤level (row n+1) := by
  obtain ⟨a,b⟩:=in_row n
  rw [start] at b
  unfold button
  omega

theorem event_dvd (n : ℕ) : 2^button n∣row n+1 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (button_le n)

theorem event_pow_le (n : ℕ) : 2^button n≤row n+1 :=
  Nat.le_of_dvd (Nat.succ_pos _) (event_dvd n)

theorem event_sum (n : ℕ) : vertex n+2^button n=row n+1 := by
  have :=event_pow_le n;unfold vertex;omega

theorem event_vertex_dvd (n : ℕ) : 2^button n∣vertex n := by
  rw [vertex];exact Nat.dvd_sub (event_dvd n) (dvd_refl _)

theorem earlier_row {u n : ℕ} (h : row u<row n) : u<n := by
  have a:=in_row u;have b:=in_row n
  have := start_strict.monotone (show row u+1≤row n by omega)
  omega

theorem event_at {j k : ℕ} (hj : 0<j) (hk : 2^k∣j) :
    ∃ n,row n+1=j ∧ button n=k ∧ vertex n=j-2^k := by
  let r:=j-1
  have e : r+1=j := by dsimp [r];omega
  have lim : k≤level j := (Nat.prime_two.pow_dvd_iff_le_factorization hj.ne').mp hk
  let n:= start r+k
  have h : row n=r := row_at (by dsimp [n];omega) (by rw [start,e];dsimp [n];omega)
  have b : button n=k := by simp [button,h,n]
  exact ⟨n,h ▸ e,b,by rw [vertex,h,e,b]⟩

theorem button_prior (n b : ℕ) :
    (∃ u,u<n ∧ vertex u=vertex n ∧ button u=b) ↔ b<button n := by
  constructor
  · rintro ⟨u,hu,hv,hb⟩
    have a:=event_sum u;rw [hv,hb] at a
    have c:=event_sum n
    by_contra! h
    by_cases eq : b=button n
    · have r : row u=row n := by rw [eq] at a;omega
      have su:=in_row u;have sn:=in_row n
      unfold button at hb eq
      rw [r] at hb su;omega
    · have lt : 2^button n<2^b := Nat.pow_lt_pow_right (by decide) (by omega)
      have := earlier_row (u:=n) (n:=u) (by omega)
      omega
  · intro lt
    let j:=vertex n+2^b
    have small : 2^b∣vertex n := (pow_dvd_pow 2 lt.le).trans (event_vertex_dvd n)
    obtain ⟨u,hr,hb,hv⟩:=event_at (j:=j) (k:=b) (by dsimp [j];positivity)
      (dvd_add small (dvd_refl _))
    have a:=event_sum n
    have ls : 2^b<2^button n := Nat.pow_lt_pow_right (by decide) lt
    refine ⟨u,earlier_row (by dsimp [j] at hr;omega),?_,hb⟩
    simpa [j] using hv

end
end Conjectures.GreedyGray

/-! # The least-unused-bit walk

At step k of the increment ending at j the current value is j−2^k.
A departure toggling bit b from this same value x can only occur in
row x+2^b. Those rows occur in increasing order of b, so all smaller
buttons have been used and the proposed button is fresh.
-/

namespace Conjectures.GreedyGray
noncomputable section

theorem next_inside {n : ℕ} (more : button n<level (row n+1)) :
    row (n+1)=row n ∧ button (n+1)=button n+1 := by
  have h:=in_row n
  have e : row (n+1)=row n := row_at (by omega) (by rw [start];unfold button at more;omega)
  exact ⟨e,by simp only [button,e];omega⟩

theorem next_last {n : ℕ} (last : ¬button n<level (row n+1)) :
    row (n+1)=row n+1 ∧ button (n+1)=0 := by
  have lim:=button_le n;have h:=in_row n
  have e : n+1=start (row n+1) := by rw [start];unfold button at last lim;omega
  have r : row (n+1)=row n+1 := row_at e.ge (by rw [e];exact start_strict (Nat.lt_succ_self _))
  exact ⟨r,by rw [button,r,e,Nat.sub_self]⟩

theorem at_zero : row 0=0 ∧ button 0=0 ∧ vertex 0=0 := by
  have a : row 0=0 := row_at (by decide) (by simp [start])
  simp [a,button,vertex]

theorem xor_scale (q k : ℕ) : (q*2^k) ^^^ (2^k)=(q ^^^ 1)*2^k := by
  simpa only [Nat.shiftLeft_eq,one_mul] using (@Nat.shiftLeft_xor_distrib k q 1).symm

theorem quotient (n : ℕ) : ∃ q, row n+1=(q+1)*2^button n ∧ vertex n=q*2^button n := by
  obtain ⟨d,hd⟩:=event_dvd n
  cases d with
  | zero => simp at hd
  | succ q =>
    have e : row n+1=(q+1)*2^button n := by rw [hd,Nat.mul_comm]
    exact ⟨q,e,by rw [vertex,e,Nat.add_mul,one_mul];omega⟩

theorem more_iff {n q : ℕ} (h : row n+1=(q+1)*2^button n) :
    button n<level (row n+1) ↔ Odd q := by
  have p : 0<2^button n := by positivity
  rw [level,← Nat.succ_le_iff,← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _),pow_succ]
  change 2^button n*2∣row n+1 ↔ Odd q
  rw [h]
  rw [Nat.mul_comm (2^button n) 2,Nat.mul_dvd_mul_iff_right p]
  rw [Nat.odd_iff]
  omega

theorem toggle (n : ℕ) : vertex (n+1)=vertex n ^^^ 2^button n := by
  obtain ⟨q,hj,hx⟩:=quotient n
  rw [hx,xor_scale]
  by_cases more : button n<level (row n+1)
  · obtain ⟨r,b⟩:=next_inside more
    rw [vertex,r,b,pow_succ,hj,Nat.xor_one_of_odd ((more_iff hj).mp more),
      Nat.mul_comm (2^button n) 2,← Nat.sub_mul]
    <;> congr 1 <;> omega
  · obtain ⟨r,b⟩:=next_last more
    have ev : Even q := Nat.not_odd_iff_even.mp ((more_iff hj).not.mp more)
    rw [vertex,r,b,pow_zero,Nat.add_sub_cancel,hj,Nat.xor_one_of_even ev]

theorem difference (n : ℕ) : ((vertex (n+1):ℤ)-(vertex n:ℤ)).natAbs=2^button n := by
  obtain ⟨q,hj,hx⟩:=quotient n
  rw [toggle,hx,xor_scale]
  rcases Nat.even_or_odd q with ev|od
  · rw [Nat.xor_one_of_even ev,Nat.add_mul,one_mul,Nat.cast_add,add_sub_cancel_left];rfl
  · obtain ⟨v,e⟩:=od
    rw [Nat.xor_one_of_odd (show Odd q from ⟨v,e⟩)]
    have h : q=(q-1)+1 := by omega
    have e : q*2^button n=(q-1)*2^button n+2^button n := by
      nth_rw 1 [h];rw [Nat.add_mul,one_mul]
    conv_lhs => arg 1;rhs;rw [e]
    rw [Nat.cast_add,sub_add_cancel_left]
    simp

def Used (a b : ℕ → ℕ) (n k : ℕ) := ∃ u,u<n ∧ a u=a n ∧ b u=k
def Greedy (a b : ℕ → ℕ) := a 0=0 ∧ ∀ n,
  a (n+1)=a n ^^^ 2^b n ∧ ¬Used a b n (b n) ∧ ∀ k<b n,Used a b n k

theorem is_greedy : Greedy vertex button :=
  ⟨at_zero.2.2,fun n => ⟨toggle n,fun h => (Nat.lt_irrefl _) ((button_prior ..).mp h),
    fun k h => (button_prior n k).mpr h⟩⟩

theorem greedy_unique {a b : ℕ → ℕ} (g : Greedy a b) : ∀ n,a n=vertex n ∧ b n=button n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih
  have v : a n=vertex n := by
    cases n with
    | zero => exact g.1.trans at_zero.2.2.symm
    | succ t =>
      obtain ⟨a',b'⟩:=ih t (by omega)
      rw [(g.2 t).1,a',b',← toggle]
  have seen (k : ℕ) : Used a b n k ↔ k<button n := by
    rw [← button_prior]
    constructor <;> rintro ⟨u,hu,e,f⟩ <;> refine ⟨u,hu,?_,?_⟩ <;>
      simp_all only [v,(ih u hu).1,(ih u hu).2]
  refine ⟨v,le_antisymm ?_ ?_⟩
  · by_contra! h
    exact Nat.lt_irrefl _ ((seen _).mp ((g.2 n).2.2 _ h))
  · by_contra! h
    exact (g.2 n).2.1 ((seen _).mpr h)

end
end Conjectures.GreedyGray

/-! # The skew-binary carry at each step of the walk

Skew digit i has weight 2^(i+1)−1. At most one digit is two, and every
less significant digit is then zero. Incrementing clears that two and
increments the next digit, or increments digit zero if no two is
present. The bit selected by the greedy walk is exactly the highest
position changed by this ordinary skew-binary increment.
-/

namespace Conjectures.GreedyGray
open Finset
noncomputable section

def digit (n i : ℕ) := if i+1=button n then 2 else ((vertex n).testBit i).toNat
def weight (i : ℕ) := 2^(i+1)-1
def updateDigit (d : ℕ → ℕ) (k i : ℕ) := if i=k then d i+1 else if i+1=k then 0 else d i

theorem digit_two (n i : ℕ) : digit n i=2 ↔ i+1=button n := by
  unfold digit;split_ifs with h
  · simp [h]
  · cases (vertex n).testBit i <;> simp [h]

theorem low_bit {n i : ℕ} (lt : i<button n) : (vertex n).testBit i=false := by
  obtain ⟨q,_,e⟩:=quotient n
  rw [e,Nat.testBit_mul_two_pow];simp [Nat.not_le.mpr lt]

theorem selected_bit (n : ℕ) :
    (vertex n).testBit (button n)=decide (button n<level (row n+1)) := by
  obtain ⟨q,h,e⟩:=quotient n
  rw [e,Nat.testBit_mul_two_pow]
  simp only [more_iff h]
  simp [Nat.testBit_eq_decide_div_mod_eq,Nat.odd_iff]

theorem digit_bound (n i : ℕ) : digit n i≤2 := by
  unfold digit;split_ifs <;> cases (vertex n).testBit i <;> decide

theorem low_digits {n i b : ℕ} (two : digit n i=2) (lt : b < i) : digit n b=0 := by
  have eq:=(digit_two n i).mp two
  simp [digit,show b+1≠button n by omega,low_bit (show b<button n by omega)]

theorem digit_init (i : ℕ) : digit 0 i=0 := by simp [digit,at_zero.2.1,at_zero.2.2]

theorem digit_next (n i : ℕ) : digit (n+1) i=updateDigit (digit n) (button n) i := by
  have bit := selected_bit n
  by_cases more : button n<level (row n+1)
  · have b:=(next_inside more).2
    simp only [more,decide_true] at bit
    by_cases eq : i=button n
    · subst i;simp [updateDigit,digit,b,bit]
    · have h : i+1≠button n+1 := by omega
      by_cases prev : i+1=button n
      · have low:=low_bit (show i<button n by omega)
        simp [updateDigit,digit,b,h,eq,prev,toggle,Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm eq,low]
      · simp [updateDigit,digit,b,h,eq,prev,toggle,Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm eq]
  · have b:=(next_last more).2
    simp only [more,decide_false] at bit
    by_cases eq : i=button n
    · subst i;simp [updateDigit,digit,b,bit,toggle,Nat.testBit_xor,Nat.testBit_two_pow]
    · by_cases prev : i+1=button n
      · have low:=low_bit (show i<button n by omega)
        simp [show button n≠0 by omega,updateDigit,digit,b,eq,prev,toggle,Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm eq,low]
      · simp [updateDigit,digit,b,eq,prev,toggle,Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm eq]

theorem highest_change (n : ℕ) : digit (n+1) (button n)=digit n (button n)+1 ∧
    ∀ i,button n < i → digit (n+1) i=digit n i := by
  refine ⟨by rw [digit_next];simp [updateDigit],?_⟩
  intro i h;rw [digit_next];simp [updateDigit,show i≠button n by omega,show i+1≠button n by omega]

theorem weight_succ (k : ℕ) : weight (k+1)=2*weight k+1 := by
  unfold weight
  have h : 0<2^(k+1) := by positivity
  rw [pow_succ 2 (k+1)];omega

theorem represents (n N : ℕ) (hn : n≤N) :
    ∑ i∈range N,digit n i*weight i=n := by
  induction n with
  | zero => simp [digit_init]
  | succ n ih =>
    let k:=button n
    have hk : k<N := by dsimp [k,button];omega
    have point (i : ℕ) :
        digit (n+1) i*weight i+(if i+1=k then 2*weight i else 0)=
        digit n i*weight i+(if i=k then weight i else 0) := by
      rw [digit_next]
      by_cases e : i=k
      · subst i;simp [updateDigit,k,Nat.add_mul]
      · by_cases h : i+1=k
        · have two:=(digit_two n i).mpr h;simp [updateDigit,show button n=k from rfl,e,h,two]
        · simp [updateDigit,show button n=k from rfl,e,h]
    have h:=sum_congr (s₁:=range N) rfl (fun i _ => point i)
    simp only [sum_add_distrib] at h
    rw [ih (by omega),Finset.sum_ite_eq',if_pos (mem_range.mpr hk)] at h
    by_cases z : k=0
    · have zero : (∑ i∈range N,if i+1=k then 2*weight i else 0)=0 := by simp [z]
      rw [zero,add_zero,show weight k=1 by rw [z];decide] at h
      exact h
    · have le : k-1<N := by omega
      simp_rw [show ∀ i : ℕ,i+1=k ↔ i=k-1 by intro i;omega] at h
      rw [Finset.sum_ite_eq',if_pos (mem_range.mpr le)] at h
      have successor_weight :=weight_succ (k-1)
      rw [show k-1+1=k by omega] at successor_weight
      omega

end
end Conjectures.GreedyGray

/-! # Wechsler's least-unused-bit conjecture

The second coordinate of Knuth's mergesort counter is A182105; its
base-two logarithm is A215020. These sequences are indexed from one
in OEIS, so counter time n describes the move from a(n) to a(n+1).
The final conjunction identifies the highest changed skew-binary digit.
-/

namespace Conjectures.GreedyGray
open Finset
noncomputable section

/-- Knuth's row counter. Its stop value is the largest power of two
dividing the positive row number. -/
def merge : ℕ → ℕ×ℕ
  | 0 => (1,1)
  | n+1 => let p:=merge n
           if p.2=2^level p.1 then (p.1+1,1) else (p.1,2*p.2)

theorem merge_eq (n : ℕ) : merge n=(row n+1,2^button n) := by
  induction n with
  | zero => simp [merge,at_zero.1,at_zero.2.1]
  | succ n ih =>
    rw [merge,ih]
    by_cases h : button n<level (row n+1)
    · obtain ⟨a,b⟩:=next_inside h
      have ne : 2^button n≠2^level (row n+1) :=
        (Nat.pow_lt_pow_right (by decide) h).ne
      simp [ne,a,b,pow_succ,Nat.mul_comm]
    · obtain ⟨a,b⟩:=next_last h
      have e : button n=level (row n+1) := by have :=button_le n;omega
      simp [e,a,b]

theorem knuth_size (n : ℕ) : (merge n).2=2^button n := by rw [merge_eq]

def canonical (d : ℕ → ℕ → ℕ) := (∀ i,d 0 i=0) ∧
  (∀ n i,d n i≤2) ∧ (∀ n i j,d n i=2 → j < i → d n j=0) ∧
  (∀ n i j,d n i=2 → d n j=2 → i=j) ∧
  ∀ n N,n≤N → ∑ i∈range N,d n i*(2^(i+1)-1)=n

theorem digit_canonical : canonical digit :=
  ⟨digit_init,digit_bound,fun _ _ _ a b => low_digits a b,
    fun n i j a b => by have h:=(digit_two n i).mp a;have k:=(digit_two n j).mp b;omega,
    represents⟩

theorem wechsler : (∃ a b,Greedy a b) ∧ ∀ a b,Greedy a b →
    (∀ n,b n=(merge n).2.log2 ∧ ((a (n+1):ℤ)-(a n:ℤ)).natAbs=(merge n).2) ∧
    ∃ d : ℕ → ℕ → ℕ,canonical d ∧ ∀ n,
      d (n+1) (b n)=d n (b n)+1 ∧
      (∀ i,b n < i → d (n+1) i=d n i) ∧
      (∀ i,d n i=2 ↔ i+1=b n) ∧
      ∀ i,d (n+1) i=updateDigit (d n) (b n) i := by
  refine ⟨⟨vertex,button,is_greedy⟩,?_⟩
  intro a b g
  have ab:=greedy_unique g
  have eq₁ : a=vertex := funext fun n => (ab n).1
  have eq₂ : b=button := funext fun n => (ab n).2
  subst a;subst b
  refine ⟨fun n => ⟨by rw [knuth_size,Nat.log2_two_pow],by rw [difference,knuth_size]⟩,
    digit,digit_canonical,fun n => ⟨(highest_change n).1,(highest_change n).2,digit_two n,digit_next n⟩⟩

end
end Conjectures.GreedyGray

namespace Conjectures.GreedyGray
theorem upstream_level (j : ℕ) : OMA.S_oeis_a339451.level j=level j := rfl
theorem upstream_merge_eq (n : ℕ) : OMA.S_oeis_a339451.merge n=(row n+1,2^button n) := by
  induction n with
  | zero => simp [OMA.S_oeis_a339451.merge,upstream_level,at_zero.1,at_zero.2.1]
  | succ n ih =>
    rw [OMA.S_oeis_a339451.merge,upstream_level,ih]
    by_cases h : button n<level (row n+1)
    · obtain ⟨a,b⟩:=next_inside h
      have ne : 2^button n≠2^level (row n+1) :=
        (Nat.pow_lt_pow_right (by decide) h).ne
      simp [ne,a,b,pow_succ,Nat.mul_comm]
    · obtain ⟨a,b⟩:=next_last h
      have e : button n=level (row n+1) := by have :=button_le n;omega
      simp [e,a,b]

theorem upstream_merge (n : ℕ) : OMA.S_oeis_a339451.merge n=merge n := (upstream_merge_eq n).trans (merge_eq n).symm
end Conjectures.GreedyGray
theorem OMA.solution : type_of% @OMA.S_oeis_a339451.main := by
  simpa only [Conjectures.GreedyGray.upstream_merge,OMA.S_oeis_a339451.Greedy,OMA.S_oeis_a339451.Used,OMA.S_oeis_a339451.updateDigit,OMA.S_oeis_a339451.canonical,Conjectures.GreedyGray.Greedy,Conjectures.GreedyGray.Used,Conjectures.GreedyGray.updateDigit,Conjectures.GreedyGray.canonical] using Conjectures.GreedyGray.wechsler

import OMAStatements.S_oeis_a380739
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-! # Greedy matching for a symmetric relation on the natural numbers

If each row takes its least eligible unused column and the eligibility
matrix is symmetric, the resulting assignment is an involution.
-/

namespace Conjectures.GreedyMatching

theorem involution (f : ℕ → ℕ) (r : ℕ → ℕ → Prop)
    (symm : ∀ {i j}, r i j → r j i) (rel : ∀ i, r i (f i))
    (inj : Function.Injective f)
    (least : ∀ i j, r i j → (∀ k < i, f k ≠ j) → f i ≤ j) :
    Function.Involutive f := by
  have inverseBelow (n : ℕ) : ∀ i < n, f i < n → f (f i)=i := by
    induction n with
    | zero => omega
    | succ n ih =>
      have close (i : ℕ) (hi : i < n) (e : f i=n) : f n=i := by
        have avail : ∀ k < n, f k≠i := by
          intro k hk eq
          have h:=ih k hk (eq ▸ hi)
          rw [eq,e] at h
          omega
        have le:=least n i (e ▸ symm (rel i)) avail
        by_contra he
        have lt : f n < i := by omega
        have q:=least (f n) n (symm (rel n)) (by
          intro k hk eq
          have := inj (eq.trans e.symm)
          omega)
        rcases lt_or_eq_of_le q with small|eq
        · have hh:=ih (f n) (by omega) small
          have same:=inj hh
          omega
        · have := inj (eq.trans e.symm)
          omega
      intro i hi hout
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|hei
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hout) with h|h
        · exact ih i hi h
        · simpa [h] using close i hi h
      · subst i
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hout) with h|h
        · have existsEarlier : ∃ k < n, f k=n := by
            by_contra! missing
            have le:=least (f n) n (symm (rel n)) (fun k hk => missing k (by omega))
            have strict : f (f n)<n := lt_of_le_of_ne le (missing _ h)
            have eq:=inj (ih (f n) h strict)
            omega
          obtain ⟨k,hk,e⟩:=existsEarlier
          rw [close k hk e,e]
        · rw [h,h]
  intro i
  exact inverseBelow (max i (f i)+1) i (by omega) (by omega)

end Conjectures.GreedyMatching

/-! # Binary weights and the greedy sequence of Sycamore

The sequence definitions follow Sudharsan Rajendiran’s LeftToSolve #58006.
-/

namespace Conjectures.BinaryGreedy

export OMA.S_oeis_a380739 (wt next terms a)

def PowTwo (n : ℕ) := ∃ k : ℕ, n=2^k

theorem wt_double (n : ℕ) : wt (2*n)=wt n := by
  rcases eq_or_ne n 0 with rfl|hn
  · rfl
  · simp [wt,Nat.digits_base_mul (b:=2) (by decide) (Nat.pos_of_ne_zero hn)]

theorem wt_odd (n : ℕ) : wt (2*n+1)=wt n+1 := by
  unfold wt
  rw [add_comm (2*n) 1,Nat.digits_add 2 (by decide)]
  all_goals simp <;> omega

theorem wt_shift (t n : ℕ) : wt (2^t*n)=wt n := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',mul_assoc,wt_double,ih]

theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b k hn' ih =>
    cases b
    · change 0 < wt (2*k)
      rw [wt_double]
      exact ih (by change 0 < 2*k at hn;omega)
    · change 0 < wt (2*k+1)
      rw [wt_odd];omega

theorem power_iff (n : ℕ) : PowTwo n ↔ wt n=1 := by
  constructor
  · rintro ⟨k,rfl⟩
    simpa only [mul_one,show wt 1=1 by decide] using wt_shift k 1
  · induction n using Nat.binaryRec' with
    | zero => intro h; contradiction
    | bit b k hn ih =>
      cases b
      · change wt (2*k)=1 → _
        rw [wt_double]
        rintro hk
        obtain ⟨t,e⟩:=ih hk
        exact ⟨t+1,by change 2*k=_;rw [e,pow_succ']⟩
      · change wt (2*k+1)=1 → _
        rw [wt_odd]
        intro h
        have eq : k=0 := by
          by_contra ne
          have := wt_pos (Nat.pos_of_ne_zero ne)
          omega
        exact ⟨0,by subst k;rfl⟩

theorem a_succ (k : ℕ) : a (k+1)=next (k+1) (terms k) := rfl

theorem mem_terms {k v : ℕ} : v∈terms k ↔ ∃ i, 0 < i ∧ i ≤ k ∧ a i=v := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms,List.mem_cons,← a_succ,ih]
    constructor
    · rintro (e|⟨i,hi,hle,e⟩)
      · exact ⟨k+1,by omega,by omega,e.symm⟩
      · exact ⟨i,hi,by omega,e⟩
    · rintro ⟨i,hi,h,e⟩
      rcases lt_or_eq_of_le h with lt|rfl
      · exact Or.inr ⟨i,hi,by omega,e⟩
      · exact Or.inl e.symm

theorem specs {k : ℕ} (hp : ¬ PowTwo (k+1)) :
    let n:=k+1
    a n ∉ terms k ∧ a n ≠ n ∧ wt (a n)=wt n ∧ 1 < Nat.gcd n (a n) := by
  classical
  let n:=k+1
  let B:=(terms k).sum+n+1
  let v:=2^B*n
  have grow : B < v := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (by dsimp [n];omega))
  have fresh : v∉terms k := by
    intro h
    have := List.le_sum_of_mem h
    dsimp [B] at grow
    omega
  have ne : v≠n := by dsimp [B] at grow;omega
  have hn : 1 < n := by
    by_contra! le
    have eq : n=1 := by dsimp [n] at *;omega
    exact hp ⟨0,eq⟩
  have div : n∣v := ⟨2^B,Nat.mul_comm _ _⟩
  have ex : ∃ v, v∉terms k ∧ v≠n ∧ wt v=wt n ∧ 1 < Nat.gcd n v :=
    ⟨v,fresh,ne,wt_shift _ _,by rwa [Nat.gcd_eq_left div]⟩
  change _ ∉ _ ∧ _ ≠ _ ∧ _ = _ ∧ _ < _
  unfold PowTwo at hp
  simp only [a_succ,next,if_neg hp]
  exact Nat.sInf_mem ex

theorem fixed_power {k : ℕ} (h : PowTwo (k+1)) : a (k+1)=k+1 := by
  unfold PowTwo at h
  rw [a_succ,next,if_pos h]

end Conjectures.BinaryGreedy

/-! # The binary-weight greedy sequence is its own inverse -/

namespace Conjectures.BinaryGreedy

theorem weight_eq (i : ℕ) : wt (a i)=wt i := by
  cases i with
  | zero => rfl
  | succ k =>
    by_cases hp : PowTwo (k+1)
    · rw [fixed_power hp]
    · exact (specs hp).2.2.1

theorem positive {i : ℕ} (h : 0 < i) : 0 < a i := by
  have hw : 0 < wt (a i) := weight_eq i ▸ wt_pos h
  by_contra! he
  have eq : a i=0 := by omega
  rw [eq] at hw
  exact Nat.lt_irrefl 0 hw

theorem ordinary_fresh {i j : ℕ} (h : i < j) : a i≠a j := by
  cases j with
  | zero => omega
  | succ j =>
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · change 0≠a (j+1)
      exact (positive (Nat.zero_lt_succ _)).ne'
         |>.symm
    · by_cases hp : PowTwo (j+1)
      · intro eq
        have val : a i=j+1 := eq.trans (fixed_power hp)
        have pi : PowTwo i := (power_iff i).mpr (by rw [← weight_eq i,val];exact (power_iff _).mp hp)
        cases i with
        | zero => omega
        | succ i => rw [fixed_power pi] at val;omega
      · intro eq
        apply (specs hp).1
        exact mem_terms.mpr ⟨i,hi,by omega,eq⟩

theorem injective : Function.Injective a := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (ordinary_fresh h eq)
  · exact h
  · exact False.elim (ordinary_fresh h eq.symm)

def eligible (i j : ℕ) : Prop :=
  (i=j ∧ (i=0 ∨ PowTwo i)) ∨
  (0 < i ∧ 0 < j ∧ i≠j ∧ wt i=wt j ∧ 1 < Nat.gcd i j)

theorem rel_symm {i j : ℕ} : eligible i j → eligible j i := by
  rintro (⟨rfl,h⟩|⟨hi,hj,hn,hw,hg⟩)
  · exact Or.inl ⟨rfl,h⟩
  · exact Or.inr ⟨hj,hi,hn.symm,hw.symm,Nat.gcd_comm i j ▸ hg⟩

theorem rel_actual (i : ℕ) : eligible i (a i) := by
  cases i with
  | zero => exact Or.inl ⟨rfl,Or.inl rfl⟩
  | succ i =>
    by_cases hp : PowTwo (i+1)
    · exact Or.inl ⟨(fixed_power hp).symm,Or.inr hp⟩
    · have h:=specs hp
      exact Or.inr ⟨by omega,positive (by omega),h.2.1.symm,h.2.2.1.symm,h.2.2.2⟩

theorem greedy_le (i j : ℕ) (rel : eligible i j) (avail : ∀ k < i,a k≠j) : a i ≤ j := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    by_cases hp : PowTwo (i+1)
    · rw [fixed_power hp]
      rcases rel with ⟨e,_⟩|⟨_,_,_,hw,_⟩
      · omega
      · have pj:=(power_iff j).mpr (hw ▸ (power_iff _).mp hp)
        by_contra! lt
        cases j with
        | zero => omega
        | succ j => exact avail _ lt (fixed_power pj)
    · rcases rel with ⟨_,hz|h⟩|⟨_,_,hne,hw,hg⟩
      · omega
      · contradiction
      · have fresh : j∉terms i := by
          intro mem
          obtain ⟨k,_,hle,e⟩:=mem_terms.mp mem
          exact avail k (by omega) e
        unfold PowTwo at hp
        rw [a_succ,next,if_neg hp]
        exact Nat.sInf_le ⟨fresh,hne.symm,hw.symm,hg⟩

theorem involutive : Function.Involutive a :=
  GreedyMatching.involution a eligible rel_symm rel_actual injective greedy_le

theorem bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  ⟨fun _ h => positive h,injective.injOn,fun j hj => ⟨a j,positive hj,involutive j⟩⟩

end Conjectures.BinaryGreedy

/-! # Location of primes in Sycamore's sequence -/

namespace Conjectures.BinaryGreedy

private theorem first_weight (n : ℕ) (hn : 0 < n) :
    ∃ s, 0 < s ∧ wt s=wt n ∧ (∀ i, 0 < i → wt i=wt n → s ≤ i) := by
  let ex : ∃ i, 0 < i ∧ wt i=wt n := ⟨n,hn,rfl⟩
  classical
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun i hi hw => Nat.find_min' ex ⟨hi,hw⟩⟩

theorem even_bound (u : ℕ) : a (2*u) ≤ 2*(2*u) := by
  classical
  let n:=2*u
  change a n ≤ 2*n
  by_contra! bad
  have hu : 0 < u := by
    by_contra! zero
    have : u=0 := by omega
    subst u;exact Nat.lt_irrefl 0 bad
  have hn : 0 < n := by dsimp [n];omega
  have nong : ¬PowTwo n := by
    intro h
    obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hp : PowTwo (k+1) := by simpa only [e] using h
    rw [e,fixed_power hp] at bad
    omega
  obtain ⟨s,hs,hw,first⟩:=first_weight n hn
  have us : s ≤ u := first u hu (wt_double u).symm
  have odd : ¬2∣s := by
    rintro ⟨v,eq⟩
    have vpos : 0 < v := by omega
    have smaller:=first v vpos (by rw [← wt_double v,← eq,hw])
    omega
  have sgt : 1 < s := by
    by_contra! le
    have eq : s=1 := by omega
    exact nong ((power_iff n).mpr (by rw [← hw,eq];decide))
  have fresh_s : ∀ k < s, a k≠2*s := by
    intro k hk eq
    have pos : 0 < k := by
      by_contra! z
      have : k=0 := by omega
      subst k
      change 0=2*s at eq
      omega
    have := first k pos (by rw [← weight_eq k,eq,wt_double,hw])
    omega
  have s2 : a s ≤ 2*s := greedy_le s (2*s) (Or.inr
    ⟨hs,by omega,by omega,(wt_double s).symm,by rwa [Nat.gcd_eq_left (dvd_mul_left _ _)]⟩) fresh_s
  have early : a s < n := by
    dsimp [n] at *
    by_contra! ge
    have eq : a s=2*u := by omega
    have small:=involutive s
    rw [eq] at small
    omega
  let T:=(Finset.range n).filter (fun i => 0 < i ∧ wt i=wt n)
  let S:=insert n T
  let A:=S.image (fun i => 2*i)
  let B:=insert n (T.image a)
  have inc : A ⊆ B := by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    have props : 0 < i ∧ i ≤ n ∧ wt i=wt n := by
      rcases Finset.mem_insert.mp hi with eq|ht
      · simpa only [eq] using (show 0 < n ∧ n ≤ n ∧ wt n=wt n from ⟨hn,le_rfl,rfl⟩)
      · obtain ⟨hr,hpos,hw'⟩:=Finset.mem_filter.mp ht
        exact ⟨hpos,(Finset.mem_range.mp hr).le,hw'⟩
    obtain ⟨hip,hin,hiw⟩:=props
    by_cases eq : 2*i=n
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · by_contra miss
      have avail : ∀ k < n, a k≠2*i := by
        intro k hk e
        apply miss
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,?_,?_⟩,e⟩
        · by_contra! z
          have : k=0 := by omega
          subst k;change 0=2*i at e;omega
        · rw [← weight_eq k,e,wt_double,hiw]
      have gcdge : 2 ≤ Nat.gcd n (2*i) := Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ hn) (Nat.dvd_gcd ⟨u,rfl⟩ ⟨i,rfl⟩)
      have le:=greedy_le n (2*i) (Or.inr
        ⟨hn,by omega,Ne.symm eq,hiw.symm.trans (wt_double i).symm,gcdge⟩) avail
      omega
  have sin : s∈B := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨a s,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr early,positive hs,(weight_eq s).trans hw⟩,involutive s⟩
  have sout : s∉A := by
    intro h
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp h
    exact odd ⟨i,eq.symm⟩
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨inc,fun eq => sout (eq ▸ sin)⟩)
  have ca : A.card=T.card+1 := by
    rw [Finset.card_image_of_injective _ (by intro x y e;dsimp at e;omega : Function.Injective (fun i : ℕ => 2*i))]
    exact Finset.card_insert_of_notMem (by simp [T])
  have cb : B.card ≤ T.card+1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _)
  omega

end Conjectures.BinaryGreedy

/-! # A380739. Involution and exact positions of primes

For odd primes p the terms at positions p and 2p are 2p and p.
The prime 2 is fixed by the power-of-two clause.
-/

namespace Conjectures.BinaryGreedy

theorem prime_term {p : ℕ} (prime : p.Prime) (big : 2 < p) : a p=2*p := by
  have avail : ∀ k < p, a k≠2*p := by
    intro k hk eq
    rcases rel_actual k with ⟨e,_⟩|⟨hpos,_,_,_,hg⟩
    · omega
    · by_cases even : 2∣k
      · obtain ⟨u,rfl⟩:=even
        have := even_bound u
        omega
      · have c2 : k.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm
        have cp : k.Coprime p := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hk)).symm
        have one:=c2.mul_right cp
        change Nat.gcd k (2*p)=1 at one
        rw [eq,one] at hg
        omega
  have le:=greedy_le p (2*p) (Or.inr
    ⟨prime.pos,by omega,by omega,(wt_double p).symm,by rw [Nat.gcd_eq_left (dvd_mul_left _ _)];exact prime.one_lt⟩) avail
  have nopow : ¬PowTwo p := by
    rintro ⟨k,e⟩
    cases k with
    | zero => simp at e;omega
    | succ k =>
      have d : 2∣p := ⟨2^k,by rw [e,pow_succ']⟩
      rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
  rcases rel_actual p with ⟨_,hz|hp⟩|⟨_,pos,ne,_,hg⟩
  · omega
  · contradiction
  · have d : p∣a p := by
      by_contra nd
      have g:=(prime.coprime_iff_not_dvd.mpr nd)
      exact (by change Nat.gcd p (a p)=1 at g;omega)
    obtain ⟨v,e⟩:=d
    rcases v with _|v
    · simp [e] at pos
    · rcases v with _|v
      · simp [e] at ne
      · have lower : 2*p ≤ a p := by rw [e];nlinarith
        omega

theorem prime_position {p : ℕ} (prime : p.Prime) (big : 2 < p) : a (2*p)=p := by
  rw [← prime_term prime big,involutive]

theorem prime_two_fixed : a 2=2 := fixed_power (k:=1) ⟨1,rfl⟩

end Conjectures.BinaryGreedy

theorem OMA.solution : type_of% @OMA.S_oeis_a380739.main := Conjectures.BinaryGreedy.bijective

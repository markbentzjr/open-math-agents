import OMAStatements.S_oeis_a257310

/-!
For a multidigit number whose digits and squared digits lie between 2 and 5,
the two leading digits bound its square tightly enough to force a leading 2.
At the other end, a final 2 forces every higher digit to be 3. This rules out a
final 2 in the multidigit case. The remaining possible unit is 5, whose square
ends in 25. Counting the two one-digit exceptions gives the index shift.
-/

open OMA.S_oeis_a257310
namespace SharedDigits

private def Good (n : ℕ) := ∀ d ∈ Nat.digits 10 n, 2 ≤ d ∧ d ≤ 5

private theorem divSub (n : ℕ) : Nat.digits 10 (n/10) ⊆ Nat.digits 10 n := by
  by_cases h : n = 0
  · subst n; simp
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]
    exact fun d hd => List.mem_cons_of_mem _ hd

private theorem digitMem {n : ℕ} (h : 0 < n) : n%10 ∈ Nat.digits 10 n := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h.ne']
  simp

private theorem divGood {n : ℕ} (h : Good n) : Good (n/10) :=
  fun d hd => h d (divSub n hd)

private theorem divPowSub (n k : ℕ) : Nat.digits 10 (n/10^k) ⊆ Nat.digits 10 n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact fun d hd => ih (divSub _ hd)

private theorem scale (n : ℕ) (hn : 10 ≤ n) :
    ∃ k : ℕ, 10 ≤ n/10^k ∧ n/10^k < 100 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 100
    · exact ⟨0, by simpa, by simpa⟩
    · obtain ⟨k,hk,hl⟩ := ih (n/10) (by omega) (by omega)
      exact ⟨k+1, by simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hk,
        by simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hl⟩

private theorem prefixCheck (s t : ℕ) (hs : 10 ≤ s) (hs' : s < 100) (hd : Good s)
    (ht : s^2 ≤ t) (ht' : t < (s+1)^2) (hg : Good t) : s/10 = 2 := by
  have h1 := hd _ (digitMem (by omega))
  have h2 := divGood hd _ (digitMem (by omega))
  have ht100 : 100 ≤ t := (show 10^2 ≤ s^2 from Nat.pow_le_pow_left hs 2).trans ht
  have h3 := divGood (divGood hg) _ (digitMem (n := t/10/10) (by omega))
  have h4 : 1000 ≤ t → 2 ≤ t/1000%10 := by
    intro h
    have := divGood (divGood (divGood hg)) _ (digitMem (by omega))
    omega
  have bounds (a b : ℕ) (ha : a ≤ s) (hb : s < b) : a^2 ≤ t ∧ t < b^2 := by
    constructor
    · exact (Nat.pow_le_pow_left ha 2).trans ht
    · exact ht'.trans_le (Nat.pow_le_pow_left (by omega) 2)
  have := bounds 32 46
  have := bounds 52 56
  norm_num at *
  omega

private theorem hasLeadingTwo (n : ℕ) (hn : 10 ≤ n) (h : Good n) (hg : Good (n^2)) :
    2 ∈ Nat.digits 10 (n/10) := by
  obtain ⟨k,ha,hb⟩ := scale n hn
  let u := 10^k
  let s := n/u
  let t := n^2/u^2
  have hu : 0 < u := by dsimp [u]; positivity
  have hs : s*u ≤ n := Nat.div_mul_le_self ..
  have hs' : n < (s+1)*u := by
    change n < (n/u+1)*u
    have := Nat.mod_lt n hu
    have := Nat.mod_add_div n u
    nlinarith
  have ht : s^2 ≤ t := (Nat.le_div_iff_mul_le (by positivity : 0 < u^2)).2 (by
    have := Nat.pow_le_pow_left hs 2
    nlinarith)
  have ht' : t < (s+1)^2 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < u^2)).2 (by
    have := Nat.pow_lt_pow_left hs' (by decide : 2 ≠ 0)
    nlinarith)
  have gs : Good s := fun d hd => h d (divPowSub n k hd)
  have gt : Good t := by
    intro d hd
    apply hg d
    apply divPowSub (n^2) (k*2)
    simpa only [pow_mul] using hd
  have he := prefixCheck s t ha hb gs ht ht' gt
  have hd : 2 ∈ Nat.digits 10 (s/10) := by rw [he]; decide
  apply divPowSub (n/10) k
  simpa only [s, u, Nat.div_div_eq_div_mul, Nat.mul_comm (10^k) 10] using hd

/-- If the unit is 2, admissible higher digits are forced to be 3. At decimal
place u, t and q are the unexamined parts of n and its square, and w is the
remainder of the square modulo u. -/
private theorem forced (t : ℕ) : ∀ n u q w : ℕ, 10 ≤ u → u%10 = 0 →
    3*n+4 = u*(3*t+1) → n^2 = u*q+w → 9*w = 2*u+16 →
    Good t → Good q → 2 ∉ Nat.digits 10 t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro n u q w hu hz he hs hw ht hq
    by_cases h0 : t = 0
    · subst t; simp
    have eq : 9*q+24*t+10 = u*(3*t+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<u)
      nlinarith only [he, hs, hw, congrArg (fun x : ℕ => x^2) he]
    have hqpos : 0 < q := by
      by_contra! hh
      have hb := Nat.mul_le_mul_right ((3*t+1)^2) hu
      have htpos : 0 < t := by omega
      nlinarith [Nat.zero_le (t^2)]
    have hz' : (9*q+24*t+10)%10 = 0 := by rw [eq, Nat.mul_mod, hz]; simp
    have td := ht _ (digitMem (by omega))
    have qd := hq _ (digitMem hqpos)
    have rem : (9*(q%10)+24*(t%10)+10)%10 = 0 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hz'
    have digits (a b : ℕ) (ha : 2 ≤ a ∧ a ≤ 5) (hb : 2 ≤ b ∧ b ≤ 5)
        (e : (9*b+24*a+10)%10 = 0) : a = 3 ∧ b = 2 := by
      obtain ⟨_,_⟩ := ha
      obtain ⟨_,_⟩ := hb
      interval_cases a <;> interval_cases b <;> norm_num at *
    obtain ⟨vt,vq⟩ := digits _ _ td qd rem
    have tform : t = 10*(t/10)+3 := by omega
    have qform : q = 10*(q/10)+2 := by omega
    have hh := ih (t/10) (by omega) n (10*u) (q/10) (w+2*u) (by omega) (by omega)
      (by rw [he]; nth_rw 1 [tform]; ring)
      (by rw [hs]; nth_rw 1 [qform]; ring)
      (by omega) (divGood ht) (divGood hq)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) h0, vt]
    simpa using hh

private theorem same {n : ℕ} (hn : 10 ≤ n) : P n ↔ Q n := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by omega, h.1, g.1⟩
  · rintro ⟨hp,h,g⟩
    have lead := hasLeadingTwo n hn h g
    have hsq : 0 < n^2 := by positivity
    have hd := h _ (digitMem hp)
    have hds := g _ (digitMem hsq)
    have rem : n^2%10 = (n%10)^2%10 := Nat.pow_mod ..
    have branches : n%10 = 2 ∨ n%10 = 5 := by
      rw [rem] at hds
      generalize n%10 = d at hd hds ⊢
      obtain ⟨_,_⟩ := hd
      interval_cases d <;> norm_num at *
    rcases branches with v|v
    · have vs : n^2%10 = 4 := by rw [rem,v]; decide
      exact False.elim ((forced (n/10) n 10 (n^2/10) 4 (by decide) rfl
        (by omega) (by omega) rfl (divGood h) (divGood g)) lead)
    · have form : n = 10*(n/10)+5 := by omega
      have sq : n^2 = 100*((n/10)^2+n/10)+25 := by nth_rw 1 [form]; ring
      have dig : (n^2/10)%10 = 2 := by omega
      have last : n^2%10 = 5 := by omega
      refine ⟨⟨h, divSub n lead, v ▸ digitMem hp⟩, g, divSub _ ?_, last ▸ digitMem hsq⟩
      have hm := digitMem (n := n^2/10) (by omega)
      rwa [dig] at hm

private instance decP : DecidablePred P := fun n => by unfold P D; infer_instance
private instance decQ : DecidablePred Q := fun n => by unfold Q; infer_instance

private theorem counts {x : ℕ} (h : 10 ≤ x) : Nat.count Q x = Nat.count P x + 2 := by
  induction x, h using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases hp : P x
    · simp [hp, (same hx).1 hp, Nat.add_right_comm]
    · have hq : ¬ Q x := fun h => hp ((same hx).2 h)
      rw [if_neg hp, if_neg hq]

private theorem shift (k : ℕ) : Nat.nth P k = Nat.nth Q (k+2) := by
  by_cases hp : Nat.nth P k = 0
  · by_contra ne
    have hq : Nat.nth Q (k+2) ≠ 0 := by omega
    let x := Nat.nth Q (k+2)
    have hx : Q x := Nat.nth_mem_of_ne_zero hq
    have hc : Nat.count Q x = k+2 := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hq)
    have big : 10 ≤ x := by
      by_contra! small
      have base : ∀ y : Fin 10, Q y.val → Nat.count Q y.val < 2 := by decide
      have hlt : Nat.count Q x < 2 := base ⟨x, small⟩ hx
      omega
    have px := (same big).2 hx
    have idx : Nat.count P x = k := by have := counts big; omega
    have hv := Nat.nth_count px
    rw [idx, hp] at hv
    exact hq hv.symm
  · let x := Nat.nth P k
    have hx : P x := Nat.nth_mem_of_ne_zero hp
    have hc : Nat.count P x = k := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hp)
    have big : 10 ≤ x := by
      by_contra! small
      have base : ∀ y : Fin 10, ¬ P y.val := by decide
      exact base ⟨x,small⟩ hx
    have hv := Nat.nth_count ((same big).1 hx)
    rw [counts big, hc] at hv
    exact hv.symm
end SharedDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a257310.main := by
  intro n hn
  exact (show n-1+2 = n+1 by omega) ▸ SharedDigits.shift (n-1)

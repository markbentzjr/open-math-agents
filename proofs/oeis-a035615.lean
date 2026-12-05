import OMAStatements.S_oeis_a035615

namespace Antigravity2_oeis_a035615

open OMA.S_oeis_a035615 PowerSeries Finset BigOperators

-- Part 1: Run-length encoding and decoding

def decodeRuns (c : Bool) : List ℕ → List Bool
  | [] => []
  | r :: rs => List.replicate r c ++ decodeRuns (!c) rs

def encodeRunsAux (c : Bool) (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | b :: t =>
    if b = c then encodeRunsAux c (acc + 1) t
    else acc :: encodeRunsAux b 1 t

def encodeRuns : List Bool → List ℕ
  | [] => []
  | b :: t => encodeRunsAux b 1 t

lemma decodeRuns_length (c : Bool) (rs : List ℕ) :
    (decodeRuns c rs).length = rs.sum := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp [decodeRuns, ih]

lemma encodeRunsAux_pos (c : Bool) (acc : ℕ) (hacc : 1 ≤ acc) (t : List Bool) :
    ∀ r ∈ encodeRunsAux c acc t, 1 ≤ r := by
  induction t generalizing c acc with
  | nil =>
    intro r hr
    simp only [encodeRunsAux, List.mem_singleton] at hr
    omega
  | cons b t ih =>
    intro r hr
    simp only [encodeRunsAux] at hr
    split_ifs at hr with hbc
    · exact ih c (acc + 1) (by omega) r hr
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hacc
      · exact ih b 1 le_rfl r hr

lemma encodeRuns_pos (w : List Bool) : ∀ r ∈ encodeRuns w, 1 ≤ r := by
  cases w with
  | nil => intro r hr; cases hr
  | cons b t => exact encodeRunsAux_pos b 1 le_rfl t

lemma decode_encodeRunsAux (c : Bool) (acc : ℕ) (t : List Bool) :
    decodeRuns c (encodeRunsAux c acc t) = List.replicate acc c ++ t := by
  induction t generalizing c acc with
  | nil => simp [encodeRunsAux, decodeRuns]
  | cons b t ih =>
    simp only [encodeRunsAux]
    split_ifs with hbc
    · rw [hbc, ih c (acc + 1), List.replicate_succ', List.append_assoc]
      rfl
    · simp only [decodeRuns]
      cases c <;> cases b <;> simp_all

lemma decode_encodeRuns (w : List Bool) (hw : w ≠ []) :
    decodeRuns (w.head hw) (encodeRuns w) = w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b t =>
    simp only [List.head_cons, encodeRuns, decode_encodeRunsAux]
    simp

lemma encodeRunsAux_ne_nil (c : Bool) (acc : ℕ) (t : List Bool) :
    encodeRunsAux c acc t ≠ [] := by
  induction t generalizing c acc with
  | nil => simp [encodeRunsAux]
  | cons b t ih =>
    simp only [encodeRunsAux]
    split_ifs
    · exact ih _ _
    · exact List.cons_ne_nil _ _

lemma encodeRuns_ne_nil {w : List Bool} (hw : w ≠ []) : encodeRuns w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b t => exact encodeRunsAux_ne_nil b 1 t

lemma decodeRuns_head {c : Bool} {r : ℕ} {rs : List ℕ} (hr : 1 ≤ r) :
    (decodeRuns c (r :: rs)).head? = some c := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [decodeRuns, List.replicate_succ]

lemma decodeRuns_injective :
    ∀ {rs1 rs2 : List ℕ},
      (∀ r ∈ rs1, 1 ≤ r) → (∀ r ∈ rs2, 1 ≤ r) →
      ∀ {c1 c2 : Bool}, decodeRuns c1 rs1 = decodeRuns c2 rs2 →
      rs1 = rs2 ∧ (rs1 ≠ [] → c1 = c2) := by
  intro rs1
  induction rs1 with
  | nil =>
    intro rs2 _ hpos2 c1 c2 heq
    cases rs2 with
    | nil => exact ⟨rfl, fun h => absurd rfl h⟩
    | cons r2 rs2 =>
      exfalso
      have hr2 : 1 ≤ r2 := hpos2 r2 List.mem_cons_self
      have hlen := congrArg List.length heq
      simp only [decodeRuns, List.length_nil, List.length_append, List.length_replicate] at hlen
      omega
  | cons r1 rs1 ih =>
    intro rs2 hpos1 hpos2 c1 c2 heq
    cases rs2 with
    | nil =>
      exfalso
      have hr1 : 1 ≤ r1 := hpos1 r1 List.mem_cons_self
      have hlen := congrArg List.length heq
      simp only [decodeRuns, List.length_nil, List.length_append, List.length_replicate] at hlen
      omega
    | cons r2 rs2 =>
      have hr1 : 1 ≤ r1 := hpos1 r1 List.mem_cons_self
      have hr2 : 1 ≤ r2 := hpos2 r2 List.mem_cons_self
      have hc : c1 = c2 := by
        have hh := congrArg List.head? heq
        rw [decodeRuns_head hr1, decodeRuns_head hr2] at hh
        exact Option.some.inj hh
      subst hc
      have htake : ∀ (c : Bool) (r : ℕ) (rs : List ℕ), (∀ x ∈ rs, 1 ≤ x) →
          (decodeRuns c (r :: rs)).takeWhile (· = c) = List.replicate r c := by
        intro c r rs hpos
        simp only [decodeRuns]
        cases rs with
        | nil =>
          simp only [decodeRuns, List.append_nil]
          induction r with
          | zero => simp
          | succ r ihr => simp [List.replicate_succ, ihr]
        | cons r' rs' =>
          have hr' : 1 ≤ r' := hpos r' List.mem_cons_self
          obtain ⟨r'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' ≠ 0)
          simp only [decodeRuns, List.replicate_succ, List.cons_append]
          induction r with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.takeWhile_cons]
            cases c <;> simp
          | succ r ihr =>
            simp [List.replicate_succ]
      have hpos1' : ∀ x ∈ rs1, 1 ≤ x := fun x hx => hpos1 x (List.mem_cons_of_mem _ hx)
      have hpos2' : ∀ x ∈ rs2, 1 ≤ x := fun x hx => hpos2 x (List.mem_cons_of_mem _ hx)
      have htw := congrArg (fun l => (l.takeWhile (· = c1)).length) heq
      rw [htake c1 r1 rs1 hpos1', htake c1 r2 rs2 hpos2', List.length_replicate,
        List.length_replicate] at htw
      subst htw
      simp only [decodeRuns, List.append_cancel_left_eq] at heq
      have hrec := ih hpos1' hpos2' heq
      exact ⟨congrArg (r1 :: ·) hrec.1, fun _ => rfl⟩

lemma decodeRuns_append (c : Bool) (rs1 rs2 : List ℕ) :
    decodeRuns c (rs1 ++ rs2) =
      decodeRuns c rs1 ++ decodeRuns (if rs1.length % 2 = 0 then c else !c) rs2 := by
  induction rs1 generalizing c with
  | nil => simp [decodeRuns]
  | cons r rs1 ih =>
    simp only [List.cons_append, decodeRuns, List.append_assoc, ih, List.length_cons]
    congr 2
    by_cases h : rs1.length % 2 = 0
    · have h1 : (rs1.length + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (rs1.length + 1) % 2 = 0 := by omega
      simp [h, h0]

-- Part 2: Pattern and LosingPat characterization

def pat (rs : List ℕ) : List Bool :=
  rs.map fun r => decide (2 ≤ r)

lemma pat_length (rs : List ℕ) : (pat rs).length = rs.length := List.length_map _

def LosingPat (p : List Bool) : Prop :=
  if p.length = 0 then False
  else if p.length % 2 = 1 then
    let k := p.length / 2
    if k = 0 then p[0]! = false
    else ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∀ t < k, p[j + t]! = false
  else
    let k := p.length / 2
    ∃ j < p.length, ∀ t < k, p[(j + t) % p.length]! = false

instance (p : List Bool) : Decidable (LosingPat p) := by
  unfold LosingPat
  by_cases h0 : p.length = 0
  · simp only [h0, if_true]; infer_instance
  · simp only [h0, if_false]
    by_cases hodd : p.length % 2 = 1
    · simp only [hodd, if_true]
      by_cases hk0 : p.length / 2 = 0
      · simp only [hk0, if_true]; infer_instance
      · simp only [hk0, if_false]
        exact decidable_of_iff
          (∃ j < p.length / 2 + 1, 1 ≤ j ∧ ∀ t < p.length / 2, p[j + t]! = false)
          ⟨fun ⟨j, _, h1, h⟩ => ⟨j, h1, by omega, h⟩,
           fun ⟨j, h1, hle, h⟩ => ⟨j, by omega, h1, h⟩⟩
    · simp only [hodd, if_false]; infer_instance

lemma losingPat_nil : ¬ LosingPat [] := by
  simp [LosingPat]

lemma losingPat_singleton (b : Bool) : LosingPat [b] ↔ b = false := by
  simp [LosingPat]

lemma mod_add_congr {a b c m : ℕ} (h : a % m = b) : (b + c) % m = (a + c) % m := by
  rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma exists_concat_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ l' a, l = l' ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

lemma losingPat_mono {p q : List Bool} (hlen : p.length = q.length)
    (hle : ∀ i < p.length, q[i]! = false → p[i]! = false) :
    LosingPat q → LosingPat p := by
  unfold LosingPat
  rw [hlen]
  by_cases h0 : q.length = 0
  · simp [h0]
  · simp only [h0, if_false]
    by_cases hodd : q.length % 2 = 1
    · simp only [hodd, if_true]
      by_cases hk0 : q.length / 2 = 0
      · simp only [hk0, if_true]
        exact hle 0 (by omega)
      · simp only [hk0, if_false]
        rintro ⟨j, hj1, hjk, hall⟩
        have h2 : 2 * (q.length / 2) ≤ q.length := Nat.mul_div_le q.length 2
        refine ⟨j, hj1, hjk, fun t ht => hle (j + t) (by omega) (hall t ht)⟩
    · simp only [hodd, if_false]
      rintro ⟨j, hj, hall⟩
      refine ⟨j, hj, fun t ht => hle ((j + t) % q.length) (hlen.symm ▸ Nat.mod_lt _ (by omega)) (hall t ht)⟩

lemma getElemBang_cons_succ (a : Bool) (p : List Bool) (i : ℕ) :
    (a :: p)[i + 1]! = p[i]! := by
  simp [List.getElem!_eq_getElem?_getD]

lemma getElemBang_cons_zero (a : Bool) (p : List Bool) :
    (a :: p)[0]! = a := by
  simp

lemma getElemBang_append_left {u v : List Bool} {i : ℕ} (hi : i < u.length) :
    (u ++ v)[i]! = u[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getElemBang_append_right {u v : List Bool} {i : ℕ} (hi : u.length ≤ i) :
    (u ++ v)[i]! = v[i - u.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

lemma losingPat_cons_true (p : List Bool) : LosingPat (true :: p) → LosingPat p := by
  intro hL
  cases p with
  | nil => simp [LosingPat] at hL
  | cons a p' =>
    set q := a :: p'
    have hq_pos : 0 < q.length := Nat.succ_pos _
    have hlen : (true :: q).length = q.length + 1 := rfl
    rcases Nat.even_or_odd' q.length with ⟨k, hk | hk⟩
    · -- q has even length 2k (k >= 1), true :: q has odd length 2k + 1
      have hk_pos : 1 ≤ k := by omega
      have hodd : (q.length + 1) % 2 = 1 := by omega
      have hdiv : (q.length + 1) / 2 = k := by omega
      have hev : q.length % 2 ≠ 1 := by omega
      have hdivq : q.length / 2 = k := by omega
      unfold LosingPat at hL ⊢
      simp only [hlen, Nat.succ_ne_zero, if_false, hodd, if_true, hdiv,
        show k ≠ 0 by omega] at hL
      simp only [show q.length ≠ 0 by omega, hev, if_false, hdivq]
      obtain ⟨j, hj1, hjk, hall⟩ := hL
      refine ⟨j - 1, by omega, fun t ht => ?_⟩
      have hmod : (j - 1 + t) % q.length = j - 1 + t := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : j + t = (j - 1 + t) + 1 := by omega
      have := hall t ht
      rwa [h1, getElemBang_cons_succ] at this
    · -- q has odd length 2k + 1, true :: q has even length 2k + 2
      have hdiv : (q.length + 1) / 2 = k + 1 := by omega
      have hodd : q.length % 2 = 1 := by omega
      have hdivq : q.length / 2 = k := by omega
      unfold LosingPat at hL ⊢
      simp only [hlen, Nat.succ_ne_zero, show (q.length + 1) % 2 ≠ 1 by omega,
        if_false, hdiv] at hL
      simp only [show q.length ≠ 0 by omega, if_false, hodd, if_true, hdivq]
      obtain ⟨j, hjlt, hall⟩ := hL
      have hj_ne0 : j ≠ 0 := by
        intro h0
        have := hall 0 (Nat.succ_pos k)
        simp [h0] at this
      have hno_wrap : j + k < q.length + 1 := by
        by_contra hge
        push Not at hge
        have ht : q.length + 1 - j < k + 1 := by omega
        have hwrap := hall (q.length + 1 - j) ht
        have hmod : (j + (q.length + 1 - j)) % (q.length + 1) = 0 := by
          rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
        rw [hmod, getElemBang_cons_zero] at hwrap
        exact Bool.noConfusion hwrap
      cases k with
      | zero =>
        simp only [if_true]
        have hj1 : j = 1 := by omega
        have := hall 0 (by omega)
        have h1m : (1 + 0) % (q.length + 1) = 1 := by rw [add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [hj1, h1m, getElemBang_cons_succ] at this
        exact this
      | succ k' =>
        simp only [Nat.succ_ne_zero, if_false]
        -- block [j .. j + k' + 1] inside [1 .. 2k' + 3], shifted to [j - 1 .. j + k'] in q (len 2k' + 3)
        by_cases hj1 : j = 1
        · refine ⟨1, le_rfl, by omega, fun t ht => ?_⟩
          have ht' : t + 1 < k' + 2 := by omega
          have h := hall (t + 1) ht'
          have hmod : (1 + (t + 1)) % (q.length + 1) = (1 + t) + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hj1, hmod, getElemBang_cons_succ] at h
          exact h
        · refine ⟨j - 1, by omega, by omega, fun t ht => ?_⟩
          have ht' : t < k' + 2 := by omega
          have h := hall t ht'
          have hmod : (j + t) % (q.length + 1) = (j - 1 + t) + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod, getElemBang_cons_succ] at h
          exact h

lemma losingPat_reverse (p : List Bool) : LosingPat p.reverse ↔ LosingPat p := by
  have hget : ∀ (l : List Bool) (i : ℕ), i < l.length →
      l.reverse[i]! = l[l.length - 1 - i]! := by
    intro l i hi
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega)]
  have hdir : ∀ l : List Bool, LosingPat l → LosingPat l.reverse := by
    intro l hL
    unfold LosingPat at hL ⊢
    rw [List.length_reverse]
    by_cases h0 : l.length = 0
    · simp only [h0, if_true] at hL
    · simp only [h0, if_false] at hL ⊢
      by_cases hodd : l.length % 2 = 1
      · simp only [hodd, if_true] at hL ⊢
        by_cases hk0 : l.length / 2 = 0
        · simp only [hk0, if_true] at hL ⊢
          rw [hget l 0 (by omega)]
          have : l.length - 1 - 0 = 0 := by omega
          rwa [this]
        · simp only [hk0, if_false] at hL ⊢
          obtain ⟨j, hj1, hjk, hall⟩ := hL
          set k := l.length / 2
          refine ⟨l.length - (j + k), by omega, by omega, fun t ht => ?_⟩
          rw [hget l _ (by omega)]
          have hidx : l.length - 1 - (l.length - (j + k) + t) = j + (k - 1 - t) := by omega
          rw [hidx]
          exact hall (k - 1 - t) (by omega)
      · simp only [hodd, if_false] at hL ⊢
        obtain ⟨j, hj, hall⟩ := hL
        set k := l.length / 2
        refine ⟨(2 * l.length - j - k) % l.length, Nat.mod_lt _ (by omega), fun t ht => ?_⟩
        rw [hget l _ (Nat.mod_lt _ (by omega))]
        have hmod : l.length - 1 - ((2 * l.length - j - k) % l.length + t) % l.length =
            (j + (k - 1 - t)) % l.length := by
          have hLpos : 0 < l.length := by omega
          have h1 : ((2 * l.length - j - k) % l.length + t) % l.length =
              (2 * l.length - j - k + t) % l.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have hsum : (2 * l.length - j - k + t) + (j + (k - 1 - t)) = 2 * l.length - 1 := by omega
          set A := 2 * l.length - j - k + t
          set B := j + (k - 1 - t)
          have hA : A % l.length + B % l.length = l.length - 1 := by
            have hmod_sum : (A + B) % l.length = l.length - 1 := by
              rw [hsum]
              have : 2 * l.length - 1 = l.length + (l.length - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have h2 : (A % l.length + B % l.length) % l.length = l.length - 1 := by
              rwa [← Nat.add_mod]
            have hlt1 := Nat.mod_lt A hLpos
            have hlt2 := Nat.mod_lt B hLpos
            by_cases hle : A % l.length + B % l.length < l.length
            · rwa [Nat.mod_eq_of_lt hle] at h2
            · have hsub : (A % l.length + B % l.length) % l.length =
                  A % l.length + B % l.length - l.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h2
              omega
          omega
        rw [hmod]
        exact hall (k - 1 - t) (by omega)
  exact ⟨fun h => by simpa using hdir p.reverse h, hdir p⟩

lemma losingPat_concat_true (p : List Bool) : LosingPat (p ++ [true]) → LosingPat p := by
  intro h
  rw [← losingPat_reverse] at h ⊢
  rw [List.reverse_append] at h
  exact losingPat_cons_true p.reverse h

lemma losingPat_expand_true (u v : List Bool) (a b : Bool) :
    LosingPat (u ++ [a, true, b] ++ v) → LosingPat (u ++ [true] ++ v) := by
  intro hL
  set big := u ++ [a, true, b] ++ v
  set small := u ++ [true] ++ v
  have hbig_len : big.length = u.length + v.length + 3 := by simp [big]; omega
  have hsmall_len : small.length = u.length + v.length + 1 := by simp [small]; omega
  have hbig_mid : big[u.length + 1]! = true := by
    have : big = (u ++ [a]) ++ (true :: b :: v) := by simp [big]
    rw [this, getElemBang_append_right (by simp)]
    simp
  have hbig_left : ∀ i < u.length, small[i]! = big[i]! := by
    intro i hi
    have h1 : small = u ++ (true :: v) := by simp [small]
    have h2 : big = u ++ (a :: true :: b :: v) := by simp [big]
    rw [h1, h2, getElemBang_append_left hi, getElemBang_append_left hi]
  have hbig_right : ∀ i, u.length + 1 ≤ i → i < small.length → small[i]! = big[i + 2]! := by
    intro i hi1 hi2
    have h1 : small = (u ++ [true]) ++ v := by simp [small]
    have h2 : big = (u ++ [a, true, b]) ++ v := by simp [big]
    rw [h1, h2, getElemBang_append_right (by simp; omega),
      getElemBang_append_right (by simp; omega)]
    congr 1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rcases Nat.even_or_odd' (u.length + v.length) with ⟨k, hk | hk⟩
  · -- small has odd length 2k + 1, big has odd length 2k + 3
    have hodd_b : big.length % 2 = 1 := by omega
    have hdiv_b : big.length / 2 = k + 1 := by omega
    have hodd_s : small.length % 2 = 1 := by omega
    have hdiv_s : small.length / 2 = k := by omega
    unfold LosingPat at hL ⊢
    simp only [show big.length ≠ 0 by omega, if_false, hodd_b, if_true, hdiv_b,
      Nat.succ_ne_zero] at hL
    simp only [show small.length ≠ 0 by omega, if_false, hodd_s, if_true, hdiv_s]
    obtain ⟨j, hj1, hjk, hall⟩ := hL
    have hnot_in : u.length + 1 < j ∨ j + (k + 1) ≤ u.length + 1 := by
      by_contra h
      push Not at h
      have ht : u.length + 1 - j < k + 1 := by omega
      have hbad := hall (u.length + 1 - j) ht
      have heq : j + (u.length + 1 - j) = u.length + 1 := by omega
      rw [heq, hbig_mid] at hbad
      exact Bool.noConfusion hbad
    cases k with
    | zero =>
      -- u.length + v.length = 0, so big = [a, true, b], small = [true] -- wait!
      -- If k = 0, j = 1, u.length = 0, u.length + 1 = 1 = j -> contradicts hnot_in!
      omega
    | succ k' =>
      simp only [Nat.succ_ne_zero, if_false]
      rcases hnot_in with hleft | hright
      · -- u.length + 1 < j, so block [j .. j + k' + 1] lies to the right of u.length + 1
        by_cases htouch : j = u.length + 2
        · -- b at u.length + 2 gets absorbed; remaining block [j + 1 .. j + k' + 1] shifts to [u.length + 1 .. u.length + k' + 1]
          refine ⟨u.length + 1, by omega, by omega, fun t ht => ?_⟩
          rw [hbig_right (u.length + 1 + t) (by omega) (by omega)]
          have : u.length + 1 + t + 2 = j + (t + 1) := by omega
          rw [this]
          exact hall (t + 1) (by omega)
        · -- block [j .. j + k'] shifts left by 2 to [j - 2 .. j - 2 + k']
          refine ⟨j - 2, by omega, by omega, fun t ht => ?_⟩
          rw [hbig_right (j - 2 + t) (by omega) (by omega)]
          have : j - 2 + t + 2 = j + t := by omega
          rw [this]
          exact hall t (by omega)
      · -- j + k' + 2 <= u.length + 1, so block lies to the left of u.length + 1
        by_cases htouch : j + k' + 2 = u.length + 1
        · -- a at u.length gets absorbed; remaining [j .. j + k'] stays in u
          refine ⟨j, hj1, by omega, fun t ht => ?_⟩
          rw [hbig_left (j + t) (by omega)]
          exact hall t (by omega)
        · -- entire [j .. j + k'] stays in u
          by_cases hju : j ≤ k' + 1
          · refine ⟨j, hj1, hju, fun t ht => ?_⟩
            rw [hbig_left (j + t) (by omega)]
            exact hall t (by omega)
          · -- j = k' + 2 -> j + k' + 2 = 2k' + 4 > 2k' + 3, impossible since hright + hbig_len
            omega
  · -- small has even length 2k + 2, big has even length 2k + 4
    have hdiv_b : big.length / 2 = k + 2 := by omega
    have hdiv_s : small.length / 2 = k + 1 := by omega
    unfold LosingPat at hL ⊢
    simp only [show big.length ≠ 0 by omega, show big.length % 2 ≠ 1 by omega,
      if_false, hdiv_b] at hL
    simp only [show small.length ≠ 0 by omega, show small.length % 2 ≠ 1 by omega,
      if_false, hdiv_s]
    obtain ⟨j, hjlt, hall⟩ := hL
    -- Distance from u.length + 1 to the cyclic block [j .. j + k + 1] mod (2k + 4)
    set L := big.length
    set M := small.length
    -- Define cyclic coordinate shifted so u.length + 1 is at 0:
    -- Let d = (j + L - (u.length + 1)) % L. Since big[u.length + 1]! = true, 1 <= d and d + (k + 2) <= L!
    set d := (j + L - (u.length + 1)) % L
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hj_eq : j = u.length + 1 := by
        have : (j + L - (u.length + 1)) % L = 0 := hd0
        by_cases hju : u.length + 1 ≤ j
        · have h1 : j + L - (u.length + 1) = L + (j - (u.length + 1)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
      have hbad := hall 0 (by omega)
      simp [hj_eq, Nat.mod_eq_of_lt (by omega : u.length + 1 < L), hbig_mid] at hbad
    have hd_hi : d + (k + 2) ≤ L := by
      by_contra hgt
      push Not at hgt
      have ht : L - d < k + 2 := by omega
      have hbad := hall (L - d) ht
      have hmod : (j + (L - d)) % L = u.length + 1 := by
        have : (u.length + 1 + d) % L = j := by
          by_cases hju : u.length + 1 ≤ j
          · have h1 : j + L - (u.length + 1) = L + (j - (u.length + 1)) := by omega
            have hdval : d = j - (u.length + 1) := by
              show (j + L - (u.length + 1)) % L = _
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hdval, Nat.add_sub_of_le hju, Nat.mod_eq_of_lt hjlt]
          · have hdval : d = j + L - (u.length + 1) := Nat.mod_eq_of_lt (by omega)
            rw [hdval, show u.length + 1 + (j + L - (u.length + 1)) = L + j by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
        have hstep : (j + (L - d)) % L = (u.length + 1 + d + (L - d)) % L := mod_add_congr this
        have hd_lt_L : d < L := Nat.mod_lt _ (by omega)
        rw [hstep, show u.length + 1 + d + (L - d) = L + (u.length + 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hbig_mid] at hbad
      exact Bool.noConfusion hbad
    -- Now in big, positions at offset d, d+1, ..., d+k+1 after u.length+1 are all false!
    -- Wait: offset 1 after u.length+1 is b (at u.length+2), offset L-1 is a (at u.length).
    -- Those are the ONLY two positions removed/merged into small[u.length]!
    -- Since d >= 1 and d + k + 2 <= L:
    --   - offset 1 can only be hit if d = 1 (the very first element of the block!)
    --   - offset L - 1 can only be hit if d + k + 1 = L - 1, i.e., d + k + 2 = L (the very last element!)
    -- Notice: if BOTH d = 1 AND d + k + 2 = L, then k + 3 = 2k + 4 -> impossible!!
    -- So AT MOST ONE of {d = 1, d + k + 2 = L} holds!
    -- Thus a contiguous sub-block of length k + 1 lies strictly inside offsets {2, ..., L - 2}!
    have hnot_both : ¬ (d = 1 ∧ d + (k + 2) = L) := by omega
    have hex_sub : ∃ s : ℕ, 2 ≤ s ∧ s + (k + 1) ≤ L - 1 ∧
        ∀ t < k + 1, big[(u.length + 1 + (s + t)) % L]! = false := by
      have hoffset : ∀ t < k + 2, big[(u.length + 1 + (d + t)) % L]! = false := by
        intro t ht
        have hmod : (u.length + 1 + (d + t)) % L = (j + t) % L := by
          have : (u.length + 1 + d) % L = j := by
            by_cases hju : u.length + 1 ≤ j
            · have h1 : j + L - (u.length + 1) = L + (j - (u.length + 1)) := by omega
              have hdval : d = j - (u.length + 1) := by
                show (j + L - (u.length + 1)) % L = _
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hdval, Nat.add_sub_of_le hju, Nat.mod_eq_of_lt hjlt]
            · have hdval : d = j + L - (u.length + 1) := Nat.mod_eq_of_lt (by omega)
              rw [hdval, show u.length + 1 + (j + L - (u.length + 1)) = L + j by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
          rw [show u.length + 1 + (d + t) = (u.length + 1 + d) + t by omega]
          exact (mod_add_congr this).symm
        rw [hmod]
        exact hall t ht
      by_cases hd1 : d = 1
      · refine ⟨2, le_rfl, by omega, fun t ht => ?_⟩
        have h := hoffset (t + 1) (by omega)
        rwa [hd1, show 1 + (t + 1) = 2 + t by omega] at h
      · refine ⟨d, by omega, by omega, fun t ht => hoffset t (by omega)⟩
    obtain ⟨s, hs2, hshi, hsall⟩ := hex_sub
    -- Map offset s in {2, ..., L-2} after u.length+1 in big to offset (s - 1) in {1, ..., M-1} after u.length in small!
    refine ⟨(u.length + (s - 1)) % M, Nat.mod_lt _ (by omega), fun t ht => ?_⟩
    have hidx : ((u.length + (s - 1)) % M + t) % M = (u.length + (s - 1 + t)) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    rw [hidx]
    have hs_range : 1 ≤ s - 1 + t ∧ s - 1 + t < M := by omega
    by_cases hwrap : u.length + (s - 1 + t) < M
    · rw [Nat.mod_eq_of_lt hwrap]
      rw [hbig_right (u.length + (s - 1 + t)) (by omega) hwrap]
      have hbig_idx : u.length + (s - 1 + t) + 2 = (u.length + 1 + (s + t)) % L := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hbig_idx]
      exact hsall t ht
    · have hmodM : (u.length + (s - 1 + t)) % M = u.length + (s - 1 + t) - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmodM, hbig_left _ (by omega)]
      have hbig_idx : u.length + (s - 1 + t) - M = (u.length + 1 + (s + t)) % L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hbig_idx]
      exact hsall t ht

-- Part 3: Soundness: Winning w -> ¬ LosingPat (pat (encodeRuns w))

lemma encodeRuns_decodeRuns (c : Bool) (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    encodeRuns (decodeRuns c rs) = rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have hne : decodeRuns c (r :: rs) ≠ [] := by
      have hr := hpos r List.mem_cons_self
      intro h0
      have hlen := congrArg List.length h0
      simp [decodeRuns_length] at hlen
      omega
    have hdec := decode_encodeRuns (decodeRuns c (r :: rs)) hne
    exact (decodeRuns_injective (encodeRuns_pos _) hpos hdec).1

lemma pat_insert_replicate (u v : List Bool) (b : Bool) (k : ℕ) (hk : 2 ≤ k) :
    LosingPat (pat (encodeRuns (u ++ List.replicate k b ++ v))) →
    LosingPat (pat (encodeRuns (u ++ v))) := by
  by_cases hu : u = []
  · subst hu
    simp only [List.nil_append]
    by_cases hv : v = []
    · subst hv
      simp only [List.append_nil]
      intro hL
      have hdec : List.replicate k b = decodeRuns b [k] := by simp [decodeRuns]
      rw [hdec, encodeRuns_decodeRuns b [k] (by simp; omega)] at hL
      simp [pat, hk, losingPat_singleton] at hL
    · set cv := v.head hv
      set rvs := encodeRuns v
      have hrvs_pos : ∀ r ∈ rvs, 1 ≤ r := encodeRuns_pos v
      have hrvs_ne : rvs ≠ [] := encodeRuns_ne_nil hv
      obtain ⟨rv, rvs', hrvs_eq⟩ := List.exists_cons_of_ne_nil hrvs_ne
      have hv_eq : v = decodeRuns cv (rv :: rvs') := by
        rw [← hrvs_eq]; exact (decode_encodeRuns v hv).symm
      rw [hv_eq, hrvs_eq]
      by_cases hbc : b = cv
      · have hcat : List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cv ((k + rv) :: rvs') := by
          simp only [decodeRuns, hbc, List.append_assoc]
          rw [← List.append_assoc (List.replicate k cv), ← List.replicate_add]
        rw [hcat, encodeRuns_decodeRuns cv _ (by
          intro r hr; simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · omega
          · exact hrvs_pos r (hrvs_eq ▸ List.mem_cons_of_mem _ hr))]
        apply losingPat_mono (by simp [pat])
        intro i hi
        cases i with
        | zero =>
          simp only [pat, List.map_cons, getElemBang_cons_zero]
          have : decide (2 ≤ k + rv) = true := by simp; omega
          simp [this]
        | succ i' =>
          simp only [pat, List.map_cons, getElemBang_cons_succ]
          exact id
      · have hcat : List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns b (k :: rv :: rvs') := by
          have hnb : (!b) = cv := by cases b <;> cases h1 : cv <;> simp_all
          simp only [decodeRuns, ← hnb, Bool.not_not]
        rw [hcat, encodeRuns_decodeRuns b _ (by
          intro r hr; simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · omega
          · exact hrvs_pos _ (hrvs_eq ▸ List.mem_cons_self)
          · exact hrvs_pos r (hrvs_eq ▸ List.mem_cons_of_mem _ hr))]
        have hpat : pat (k :: rv :: rvs') = true :: pat (rv :: rvs') := by
          simp [pat, hk]
        rw [hpat]
        exact losingPat_cons_true _
  · by_cases hv : v = []
    · subst hv
      simp only [List.append_nil]
      set cu := u.head hu
      set rus := encodeRuns u
      have hrus_pos : ∀ r ∈ rus, 1 ≤ r := encodeRuns_pos u
      have hrus_ne : rus ≠ [] := encodeRuns_ne_nil hu
      obtain ⟨rus', ru, hrus_eq⟩ := exists_concat_of_ne_nil hrus_ne
      have hu_eq : u = decodeRuns cu (rus' ++ [ru]) := by
        rw [← hrus_eq]; exact (decode_encodeRuns u hu).symm
      set lu := if rus'.length % 2 = 0 then cu else !cu
      rw [hu_eq, hrus_eq]
      by_cases hbl : b = lu
      · have hcat : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b =
            decodeRuns cu (rus' ++ [ru + k]) := by
          rw [decodeRuns_append, decodeRuns_append]
          have hlu_def : (if rus'.length % 2 = 0 then cu else !cu) = lu := rfl
          rw [hlu_def]
          simp only [decodeRuns, hbl, List.append_nil, List.append_assoc]
          rw [← List.replicate_add]
        rw [hcat, encodeRuns_decodeRuns cu _ (by
          intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · exact hrus_pos r (hrus_eq ▸ List.mem_append_left _ hr)
          · omega)]
        apply losingPat_mono (by simp [pat])
        intro i hi
        simp only [pat, List.map_append, List.map_singleton] at hi ⊢
        by_cases hlt : i < rus'.length
        · rw [getElemBang_append_left (by simp; omega), getElemBang_append_left (by simp; omega)]
          exact id
        · have hieq : i = rus'.length := by simp at hi; omega
          subst hieq
          rw [getElemBang_append_right (by simp)]
          simp [show 2 ≤ ru + k by omega]
      · have hcat : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b =
            decodeRuns cu ((rus' ++ [ru]) ++ [k]) := by
          have hlast : (if (rus' ++ [ru]).length % 2 = 0 then cu else !cu) = b := by
            have hlen : (rus' ++ [ru]).length = rus'.length + 1 := by simp
            rw [hlen]
            by_cases h : rus'.length % 2 = 0
            · have h1 : (rus'.length + 1) % 2 = 1 := by omega
              simp only [lu, h, if_true] at hbl
              simp only [h1, show (1 : ℕ) ≠ 0 by decide, if_false]
              cases b <;> cases hcu : cu <;> simp_all
            · have h0 : (rus'.length + 1) % 2 = 0 := by omega
              simp only [lu, h, if_false] at hbl
              simp only [h0, if_true]
              cases b <;> cases hcu : cu <;> simp_all
          conv_rhs => rw [decodeRuns_append, hlast]
          simp [decodeRuns]
        rw [hcat, encodeRuns_decodeRuns cu _ (by
          intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with (hr | rfl) | rfl
          · exact hrus_pos r (hrus_eq ▸ List.mem_append_left _ hr)
          · exact hrus_pos _ (hrus_eq ▸ List.mem_append_right _ (List.mem_singleton_self _))
          · omega)]
        have hpat : pat ((rus' ++ [ru]) ++ [k]) = pat (rus' ++ [ru]) ++ [true] := by
          simp [pat, hk]
        rw [hpat]
        exact losingPat_concat_true _
    · -- Both u ≠ [] and v ≠ []
      set cu := u.head hu
      set rus := encodeRuns u
      have hrus_pos : ∀ r ∈ rus, 1 ≤ r := encodeRuns_pos u
      have hrus_ne : rus ≠ [] := encodeRuns_ne_nil hu
      obtain ⟨rus', ru, hrus_eq⟩ := exists_concat_of_ne_nil hrus_ne
      have hu_eq : u = decodeRuns cu (rus' ++ [ru]) := by
        rw [← hrus_eq]; exact (decode_encodeRuns u hu).symm
      set cv := v.head hv
      set rvs := encodeRuns v
      have hrvs_pos : ∀ r ∈ rvs, 1 ≤ r := encodeRuns_pos v
      have hrvs_ne : rvs ≠ [] := encodeRuns_ne_nil hv
      obtain ⟨rv, rvs', hrvs_eq⟩ := List.exists_cons_of_ne_nil hrvs_ne
      have hv_eq : v = decodeRuns cv (rv :: rvs') := by
        rw [← hrvs_eq]; exact (decode_encodeRuns v hv).symm
      have hru_pos : 1 ≤ ru := hrus_pos ru (hrus_eq ▸ by simp)
      have hrv_pos : 1 ≤ rv := hrvs_pos rv (hrvs_eq ▸ by simp)
      set lu := if rus'.length % 2 = 0 then cu else !cu
      have hrus'_pos : ∀ r ∈ rus', 1 ≤ r := fun r hr => hrus_pos r (hrus_eq ▸ List.mem_append_left _ hr)
      have hrvs'_pos : ∀ r ∈ rvs', 1 ≤ r := fun r hr => hrvs_pos r (hrvs_eq ▸ List.mem_cons_of_mem _ hr)
      have hpar1 : ∀ x : ℕ, (if (rus' ++ [x]).length % 2 = 0 then cu else !cu) = !lu := by
        intro x
        simp only [List.length_append, List.length_singleton, lu]
        by_cases h : rus'.length % 2 = 0
        · have h1 : (rus'.length + 1) % 2 = 1 := by omega
          simp [h, h1]
        · have h0 : (rus'.length + 1) % 2 = 0 := by omega
          simp [h, h0]
      have hpar2 : ∀ x y : ℕ, (if (rus' ++ [x, y]).length % 2 = 0 then cu else !cu) = lu := by
        intro x y
        simp only [List.length_append, List.length_cons, List.length_nil, lu]
        by_cases h : rus'.length % 2 = 0
        · have h0 : (rus'.length + 2) % 2 = 0 := by omega
          simp [h, h0]
        · have h1 : (rus'.length + 2) % 2 = 1 := by omega
          simp [h, h1]
      have hpar3 : ∀ x y z : ℕ, (if (rus' ++ [x, y, z]).length % 2 = 0 then cu else !cu) = !lu := by
        intro x y z
        simp only [List.length_append, List.length_cons, List.length_nil, lu]
        by_cases h : rus'.length % 2 = 0
        · have h1 : (rus'.length + 3) % 2 = 1 := by omega
          simp [h, h1]
        · have h0 : (rus'.length + 3) % 2 = 0 := by omega
          simp [h, h0]
      rw [hu_eq, hv_eq]
      by_cases hbl : b = lu <;> by_cases hbc : b = cv
      · -- lu = b and cv = b: both merged into single run >= 2
        have hlc : lu = cv := hbl.symm.trans hbc
        have huv : decodeRuns cu (rus' ++ [ru]) ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru + rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar1]
          simp only [decodeRuns, lu, hlc, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate ru cv), ← List.replicate_add]
        have hukv : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru + k + rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar1]
          simp only [decodeRuns, lu, hlc, hbc, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate k cv), ← List.replicate_add,
            ← List.append_assoc (List.replicate ru cv), ← List.replicate_add, add_assoc]
        rw [huv, hukv, encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with (hr | rfl) | hr
            · exact hrus'_pos r hr
            · omega
            · exact hrvs'_pos r hr),
          encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with (hr | rfl) | hr
            · exact hrus'_pos r hr
            · omega
            · exact hrvs'_pos r hr)]
        have hpat_eq : pat (rus' ++ [ru + k + rv] ++ rvs') = pat (rus' ++ [ru + rv] ++ rvs') := by
          simp [pat, show 2 ≤ ru + k + rv by omega, show 2 ≤ ru + rv by omega]
        rw [hpat_eq]
        exact id
      · -- lu = b and cv != b: ru becomes ru + k
        have hncv : (!lu) = cv := by
          have : lu ≠ cv := fun h => hbc (hbl.trans h)
          cases h1 : lu <;> cases h2 : cv <;> simp_all
        have hlu_def : (if rus'.length % 2 = 0 then cu else !cu) = lu := rfl
        have huv : decodeRuns cu (rus' ++ [ru]) ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru, rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar2, hlu_def]
          simp only [decodeRuns, ← hncv, Bool.not_not, List.append_nil, List.append_assoc]
        have hukv : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru + k, rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar2, hlu_def]
          simp only [decodeRuns, hbl, ← hncv, Bool.not_not, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate ru _), ← List.replicate_add]
        rw [huv, hukv, encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with (hr | rfl | rfl) | hr
            · exact hrus'_pos r hr
            · omega
            · exact hrv_pos
            · exact hrvs'_pos r hr),
          encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with (hr | rfl | rfl) | hr
            · exact hrus'_pos r hr
            · exact hru_pos
            · exact hrv_pos
            · exact hrvs'_pos r hr)]
        apply losingPat_mono (by simp [pat])
        intro i hi
        simp only [pat, List.map_append, List.map_cons, List.map_nil] at hi ⊢
        by_cases hlt : i < rus'.length
        · conv_lhs => rw [List.append_assoc, getElemBang_append_left (by simp only [List.length_map]; omega)]
          conv_rhs => rw [List.append_assoc, getElemBang_append_left (by simp only [List.length_map]; omega)]
          exact id
        · by_cases heq : i = rus'.length
          · subst heq
            conv_lhs => rw [List.append_assoc, getElemBang_append_right (by simp)]
            simp [show 2 ≤ ru + k by omega]
          · conv_lhs => rw [List.append_assoc, getElemBang_append_right (by simp only [List.length_map]; omega)]
            conv_rhs => rw [List.append_assoc, getElemBang_append_right (by simp only [List.length_map]; omega)]
            have hsub : i - (rus'.map fun r => decide (2 ≤ r)).length = (i - rus'.length - 1) + 1 := by
              simp only [List.length_map]; omega
            rw [hsub]
            simp only [List.cons_append, List.nil_append, getElemBang_cons_succ]
            exact id
      · -- lu != b and cv = b: rv becomes k + rv
        have hncv : (!lu) = cv := by
          have : lu ≠ cv := fun h => hbl (hbc.trans h.symm)
          cases h1 : lu <;> cases h2 : cv <;> simp_all
        have hlu_def : (if rus'.length % 2 = 0 then cu else !cu) = lu := rfl
        have huv : decodeRuns cu (rus' ++ [ru]) ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru, rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar2, hlu_def]
          simp only [decodeRuns, ← hncv, Bool.not_not, List.append_nil, List.append_assoc]
        have hukv : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru, k + rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar2, hlu_def]
          simp only [decodeRuns, hbc, ← hncv, Bool.not_not, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate k _), ← List.replicate_add]
        rw [huv, hukv, encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with (hr | rfl | rfl) | hr
            · exact hrus'_pos r hr
            · exact hru_pos
            · omega
            · exact hrvs'_pos r hr),
          encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with (hr | rfl | rfl) | hr
            · exact hrus'_pos r hr
            · exact hru_pos
            · exact hrv_pos
            · exact hrvs'_pos r hr)]
        apply losingPat_mono (by simp [pat])
        intro i hi
        simp only [pat, List.map_append, List.map_cons, List.map_nil] at hi ⊢
        by_cases hlt : i < rus'.length + 1
        · have h1 : (rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru), decide (2 ≤ k + rv)] ++
              rvs'.map (fun r => decide (2 ≤ r)) =
              ((rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru)]) ++
              (decide (2 ≤ k + rv) :: rvs'.map (fun r => decide (2 ≤ r))) := by simp
          have h2 : (rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru), decide (2 ≤ rv)] ++
              rvs'.map (fun r => decide (2 ≤ r)) =
              ((rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru)]) ++
              (decide (2 ≤ rv) :: rvs'.map (fun r => decide (2 ≤ r))) := by simp
          have hlen_l : ((rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru)]).length = rus'.length + 1 := by simp
          conv_lhs => rw [h1, getElemBang_append_left (by omega)]
          conv_rhs => rw [h2, getElemBang_append_left (by omega)]
          exact id
        · by_cases heq : i = rus'.length + 1
          · subst heq
            have h1 : (rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru), decide (2 ≤ k + rv)] ++
                rvs'.map (fun r => decide (2 ≤ r)) =
                ((rus'.map (fun r => decide (2 ≤ r))) ++ [decide (2 ≤ ru)]) ++
                (decide (2 ≤ k + rv) :: rvs'.map (fun r => decide (2 ≤ r))) := by simp
            rw [h1, getElemBang_append_right (by simp)]
            simp [show 2 ≤ k + rv by omega]
          · rw [getElemBang_append_right (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega),
              getElemBang_append_right (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega)]
            simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
            exact id
      · -- lu != b and cv != b => lu = cv! Expand [true] to [a, true, c]!
        have hlc : lu = cv := by cases h1 : lu <;> cases h2 : cv <;> cases b <;> simp_all
        have hnb : (!lu) = b := by cases h1 : lu <;> cases b <;> simp_all
        have hlu_def : (if rus'.length % 2 = 0 then cu else !cu) = lu := rfl
        have huv : decodeRuns cu (rus' ++ [ru]) ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru + rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar1, hlu_def]
          simp only [decodeRuns, hlc, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate ru cv), ← List.replicate_add]
        have hukv : decodeRuns cu (rus' ++ [ru]) ++ List.replicate k b ++ decodeRuns cv (rv :: rvs') =
            decodeRuns cu (rus' ++ [ru, k, rv] ++ rvs') := by
          rw [decodeRuns_append, decodeRuns_append, decodeRuns_append, hpar3, hlu_def]
          simp only [decodeRuns, ← hnb, hlc, Bool.not_not, List.append_nil, List.append_assoc]
        rw [huv, hukv, encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with (hr | rfl | rfl | rfl) | hr
            · exact hrus'_pos r hr
            · exact hru_pos
            · omega
            · exact hrv_pos
            · exact hrvs'_pos r hr),
          encodeRuns_decodeRuns cu _ (by
            intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with (hr | rfl) | hr
            · exact hrus'_pos r hr
            · omega
            · exact hrvs'_pos r hr)]
        have hp1 : pat (rus' ++ [ru, k, rv] ++ rvs') =
            pat rus' ++ [decide (2 ≤ ru), true, decide (2 ≤ rv)] ++ pat rvs' := by
          simp [pat, hk]
        have hp2 : pat (rus' ++ [ru + rv] ++ rvs') = pat rus' ++ [true] ++ pat rvs' := by
          simp [pat, show 2 ≤ ru + rv by omega]
        rw [hp1, hp2]
        exact losingPat_expand_true _ _ _ _

lemma not_losingPat_of_winning {w : List Bool} (hw : Winning w) :
    ¬ LosingPat (pat (encodeRuns w)) := by
  induction hw with
  | nil => exact losingPat_nil
  | step u v b k hk _ ih =>
    intro hL
    exact ih (pat_insert_replicate u v b k hk hL)

-- Part 4: Completeness: ¬ LosingPat (pat rs) -> Winning (decodeRuns c rs)

lemma exists_good_move (p : List Bool) (hne : p ≠ []) (hwin : ¬ LosingPat p) :
    (p[0]! = true ∧ ¬ LosingPat p.tail) ∨
    (p[p.length - 1]! = true ∧ ¬ LosingPat p.dropLast) ∨
    (∃ i : ℕ, 0 < i ∧ i + 1 < p.length ∧ p[i]! = true ∧
      ¬ LosingPat (p.take (i - 1) ++ [true] ++ p.drop (i + 2))) := by
  have hlen_pos : 0 < p.length := List.length_pos_iff_ne_nil.mpr hne
  rcases Nat.even_or_odd' p.length with ⟨k, hk | hk⟩
  · -- Even length 2k (k >= 1)
    have hk1 : 1 ≤ k := by omega
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        -- p.length = 2: ¬ LosingPat p means both entries are true!
        have hp0 : p[0]! = true := by
          by_contra h
          have hf : p[0]! = false := by cases h0 : p[0]! <;> simp_all
          apply hwin
          unfold LosingPat
          simp only [hk, show 2 * 1 ≠ 0 by omega, show 2 * 1 % 2 ≠ 1 by omega, if_false,
            show 2 * 1 / 2 = 1 by omega]
          exact ⟨0, by omega, fun t ht => by
            have ht0 : t = 0 := by omega
            rw [ht0]
            simpa using hf⟩
        have hp1 : p[1]! = true := by
          by_contra h
          have hf : p[1]! = false := by cases h0 : p[1]! <;> simp_all
          apply hwin
          unfold LosingPat
          simp only [hk, show 2 * 1 ≠ 0 by omega, show 2 * 1 % 2 ≠ 1 by omega, if_false,
            show 2 * 1 / 2 = 1 by omega]
          exact ⟨1, by omega, fun t ht => by
            have ht0 : t = 0 := by omega
            rw [ht0]
            simpa using hf⟩
        left
        refine ⟨hp0, ?_⟩
        cases p with
        | nil => simp at hk
        | cons a l =>
          cases l with
          | nil => simp at hk
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [List.tail_cons, losingPat_singleton]
              simp at hp1
              simp [hp1]
            | cons _ _ => simp at hk
      | succ k'' =>
        -- Even length L = 2*m with m = k'' + 2 >= 2!
        set m := k'' + 2
        have hL : p.length = 2 * m := by omega
        -- Every cyclic block of m elements contains a true!
        have hno_m : ∀ j < 2 * m, ∃ t < m, p[(j + t) % (2 * m)]! = true := by
          intro j hj
          by_contra hall
          push Not at hall
          apply hwin
          unfold LosingPat
          simp only [hL, show 2 * m ≠ 0 by omega, show 2 * m % 2 ≠ 1 by omega, if_false,
            show 2 * m / 2 = m by omega]
          exact ⟨j, hj, fun t ht => Bool.eq_false_iff.mpr (hall t ht)⟩
        -- Helper: removing an interior true at i (0 < i < 2m - 1) gives q of length 2(m-1)
        -- whose cyclic (m-1)-block is avoided if NO cyclic (m-1)-run of falses survives.
        -- Specifically, check if there is an interior i such that p[i]! = true and removing i works!
        -- Better: directly consider whether there is a cyclic (m-1)-block of falses in p!
        -- Define cyclic run of falses of length (m-1) starting at j:
        let hasRun (j : ℕ) : Prop := ∀ t < m - 1, p[(j + t) % (2 * m)]! = false
        by_cases hex : ∃ j < 2 * m, hasRun j
        · -- Case A: there is a cyclic run of (m - 1) falses starting at some j!
          -- Since no run of m falses exists, both p[(j + 2m - 1) % 2m]! = true AND p[(j + m - 1) % 2m]! = true!
          obtain ⟨j, hjlt, hrun⟩ := hex
          set u := (j + 2 * m - 1) % (2 * m)
          set v := (j + (m - 1)) % (2 * m)
          have hpu : p[u]! = true := by
            by_contra hf
            have hff : p[u]! = false := Bool.eq_false_iff.mpr hf
            obtain ⟨t, ht, htrue⟩ := hno_m u (Nat.mod_lt _ (by omega))
            cases t with
            | zero =>
              have : (u + 0) % (2 * m) = u := by
                rw [add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              rw [this, hff] at htrue; exact Bool.noConfusion htrue
            | succ t' =>
              have hmod : (u + (t' + 1)) % (2 * m) = (j + t') % (2 * m) := by
                simp only [u]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : j + 2 * m - 1 + (t' + 1) = 2 * m + (j + t') := by omega
                rw [this, Nat.add_mod_left]
              rw [hmod, hrun t' (by omega)] at htrue
              exact Bool.noConfusion htrue
          have hpv : p[v]! = true := by
            by_contra hf
            have hff : p[v]! = false := Bool.eq_false_iff.mpr hf
            obtain ⟨t, ht, htrue⟩ := hno_m j hjlt
            by_cases htm : t < m - 1
            · rw [hrun t htm] at htrue; exact Bool.noConfusion htrue
            · have : t = m - 1 := by omega
              subst this
              rw [hff] at htrue; exact Bool.noConfusion htrue
          -- Check if p is of the special two-true form: ALL entries except u and v are false!
          by_cases htwo : ∀ r < 2 * m, r ≠ u → r ≠ v → p[r]! = false
          · -- Special case: u and v are the ONLY two trues, diametrically opposite (distance m)!
            -- If u = 0 (or v = 0), remove index 0 -> odd length 2m - 1 with middle (m - 1) equal to true!
            by_cases hu0 : u = 0
            · left
              refine ⟨hu0 ▸ hpu, ?_⟩
              have hv_eq : v = m := by
                have : (u + m) % (2 * m) = v := by
                  simp only [u, v]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have : j + 2 * m - 1 + m = 2 * m + (j + (m - 1)) := by omega
                  rw [this, Nat.add_mod_left]
                rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)] at this
                exact this.symm
              intro hLt
              unfold LosingPat at hLt
              have htl : p.tail.length = 2 * m - 1 := by simp [hL]
              simp only [htl, show 2 * m - 1 ≠ 0 by omega, show (2 * m - 1) % 2 = 1 by omega,
                if_false, if_true, show (2 * m - 1) / 2 = m - 1 by omega,
                show m - 1 ≠ 0 by omega] at hLt
              obtain ⟨j0, hj01, hj0m, hall0⟩ := hLt
              have hmid := hall0 (m - 1 - j0) (by omega)
              have hidx : j0 + (m - 1 - j0) = m - 1 := by omega
              rw [hidx] at hmid
              cases p with
              | nil => simp at hL
              | cons _ l =>
                simp only [List.tail_cons] at hmid
                have : l[m - 1]! = true := by
                  have := hpv
                  rw [hv_eq] at this
                  rwa [show m = (m - 1) + 1 by omega, getElemBang_cons_succ] at this
                rw [this] at hmid; exact Bool.noConfusion hmid
            · by_cases hv0 : v = 0
              · left
                refine ⟨hv0 ▸ hpv, ?_⟩
                have hu_eq : u = m := by
                  have : (v + m) % (2 * m) = u := by
                    simp only [u, v]
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    have : j + (m - 1) + m = j + 2 * m - 1 := by omega
                    rw [this]
                  rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)] at this
                  exact this.symm
                intro hLt
                unfold LosingPat at hLt
                have htl : p.tail.length = 2 * m - 1 := by simp [hL]
                simp only [htl, show 2 * m - 1 ≠ 0 by omega, show (2 * m - 1) % 2 = 1 by omega,
                  if_false, if_true, show (2 * m - 1) / 2 = m - 1 by omega,
                  show m - 1 ≠ 0 by omega] at hLt
                obtain ⟨j0, hj01, hj0m, hall0⟩ := hLt
                have hmid := hall0 (m - 1 - j0) (by omega)
                have hidx : j0 + (m - 1 - j0) = m - 1 := by omega
                rw [hidx] at hmid
                cases p with
                | nil => simp at hL
                | cons _ l =>
                  simp only [List.tail_cons] at hmid
                  have : l[m - 1]! = true := by
                    have := hpu
                    rw [hu_eq] at this
                    rwa [show m = (m - 1) + 1 by omega, getElemBang_cons_succ] at this
                  rw [this] at hmid; exact Bool.noConfusion hmid
              · by_cases hu_last : u = 2 * m - 1
                · right; left
                  refine ⟨by rw [hL, ← hu_last]; exact hpu, ?_⟩
                  have hv_eq : v = m - 1 := by
                    have : (u + m) % (2 * m) = v := by
                      simp only [u, v]
                      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                      have : j + 2 * m - 1 + m = 2 * m + (j + (m - 1)) := by omega
                      rw [this, Nat.add_mod_left]
                    rw [hu_last, show 2 * m - 1 + m = 2 * m + (m - 1) by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt (by omega)] at this
                    exact this.symm
                  intro hLd
                  unfold LosingPat at hLd
                  have hdl : p.dropLast.length = 2 * m - 1 := by simp [hL]
                  simp only [hdl, show 2 * m - 1 ≠ 0 by omega, show (2 * m - 1) % 2 = 1 by omega,
                    if_false, if_true, show (2 * m - 1) / 2 = m - 1 by omega,
                    show m - 1 ≠ 0 by omega] at hLd
                  obtain ⟨j0, hj01, hj0m, hall0⟩ := hLd
                  have hmid := hall0 (m - 1 - j0) (by omega)
                  have hidx : j0 + (m - 1 - j0) = m - 1 := by omega
                  rw [hidx] at hmid
                  have hget_dl : p.dropLast[m - 1]! = p[m - 1]! := by
                    rw [List.dropLast_eq_take]
                    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : m - 1 < p.length - 1)]
                  rw [hget_dl, ← hv_eq, hpv] at hmid
                  exact Bool.noConfusion hmid
                · -- u is strictly interior (0 < u < 2m - 1)! Removing u leaves two trues at distance m - 1!
                  have hu_lt : u < 2 * m := Nat.mod_lt _ (by omega)
                  right; right
                  refine ⟨u, by omega, by omega, hpu, ?_⟩
                  set q := p.take (u - 1) ++ [true] ++ p.drop (u + 2)
                  have hq_len : q.length = 2 * (m - 1) := by simp [q, hL]; omega
                  -- In q, positions (u - 1) and ((u - 1) + (m - 1)) % (2*(m-1)) are BOTH true!
                  have hq_u : q[u - 1]! = true := by
                    have : q = p.take (u - 1) ++ (true :: p.drop (u + 2)) := by simp [q]
                    rw [this, getElemBang_append_right (by simp)]
                    simp [show u - 1 - min (u - 1) p.length = 0 by omega]
                  have hv_dist : (u + m) % (2 * m) = v := by
                    simp only [u, v]
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    have : j + 2 * m - 1 + m = 2 * m + (j + (m - 1)) := by omega
                    rw [this, Nat.add_mod_left]
                  have hq_opp : q[(u - 1 + (m - 1)) % (2 * (m - 1))]! = true := by
                    by_cases hum : u + m < 2 * m
                    · have hv_eq : v = u + m := by rw [← hv_dist, Nat.mod_eq_of_lt hum]
                      have hmod : (u - 1 + (m - 1)) % (2 * (m - 1)) = u + m - 2 := by
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      rw [hmod]
                      have h1 : q = (p.take (u - 1) ++ [true]) ++ p.drop (u + 2) := by simp [q]
                      rw [h1, getElemBang_append_right (by simp; omega)]
                      have hsub : u + m - 2 - (p.take (u - 1) ++ [true]).length = u + m - (u + 2) := by
                        simp [hL]; omega
                      rw [hsub]
                      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
                      have : u + 2 + (u + m - (u + 2)) = v := by omega
                      rw [this]
                      simpa [List.getElem!_eq_getElem?_getD] using hpv
                    · have hv_eq : v = u + m - 2 * m := by
                        rw [← hv_dist, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      have hmod : (u - 1 + (m - 1)) % (2 * (m - 1)) = u - m := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      rw [hmod]
                      have h1 : q = p.take (u - 1) ++ (true :: p.drop (u + 2)) := by simp [q]
                      rw [h1, getElemBang_append_left (by simp; omega)]
                      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : u - m < u - 1)]
                      have : u - m = v := by omega
                      rw [this]
                      simpa [List.getElem!_eq_getElem?_getD] using hpv
                  intro hLq
                  unfold LosingPat at hLq
                  simp only [hq_len, show 2 * (m - 1) ≠ 0 by omega,
                    show 2 * (m - 1) % 2 ≠ 1 by omega, if_false,
                    show 2 * (m - 1) / 2 = m - 1 by omega] at hLq
                  obtain ⟨j0, hj0lt, hall0⟩ := hLq
                  -- Two diametrically opposite positions (u - 1) and (u - 1 + (m - 1)) % (2*(m-1)) cannot both miss a cyclic block of length m - 1!
                  set M := 2 * (m - 1)
                  set A := u - 1
                  set B := (u - 1 + (m - 1)) % M
                  have hA_lt : A < M := by omega
                  -- Either A or B is in { (j0 + t) % M | t < m - 1 }!
                  set dA := (A + M - j0) % M
                  by_cases hdA : dA < m - 1
                  · have hbad := hall0 dA hdA
                    have hmod : (j0 + dA) % M = A := by
                      by_cases hjA : j0 ≤ A
                      · have hdval : dA = A - j0 := by
                          show (A + M - j0) % M = _
                          rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                      · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                        rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                          Nat.mod_eq_of_lt hA_lt]
                    rw [hmod, hq_u] at hbad; exact Bool.noConfusion hbad
                  · have hB_hit : (dA - (m - 1)) < m - 1 := by
                      have := Nat.mod_lt (A + M - j0) (by omega : 0 < M); omega
                    have hbad := hall0 (dA - (m - 1)) hB_hit
                    have hmod : (j0 + (dA - (m - 1))) % M = B := by
                      have hstep : (j0 + dA) % M = A := by
                        by_cases hjA : j0 ≤ A
                        · have hdval : dA = A - j0 := by
                            show (A + M - j0) % M = _
                            rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                              Nat.mod_eq_of_lt (by omega)]
                          rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                        · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                          rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                            Nat.mod_eq_of_lt hA_lt]
                      have h1 : (j0 + (dA - (m - 1))) % M = (j0 + dA + (m - 1)) % M := by
                        have : j0 + dA + (m - 1) = M + (j0 + (dA - (m - 1))) := by omega
                        rw [this, Nat.add_mod_left]
                      rw [h1]
                      exact (mod_add_congr hstep).symm
                    rw [hmod, hq_opp] at hbad; exact Bool.noConfusion hbad
          · -- There is a THIRD true at some r != u, v!
            -- Then the cyclic run [j .. j + m - 2] of length m - 1 is the UNIQUE possible run of length m - 1,
            -- OR even simpler: at least one of u, v is strictly interior (since u, v are at distance m >= 2, they cannot both be in {0, 2m - 1} unless m = 1, impossible!).
            -- Remove that interior endpoint i in {u, v}! Every cyclic (m-1)-block in q must avoid both the merged true and r!
            push Not at htwo
            obtain ⟨r, hrlt, hru, hrv, hpr_ne⟩ := htwo
            have hpr : p[r]! = true := by cases h0 : p[r]! <;> simp_all
            have hu_lt : u < 2 * m := Nat.mod_lt _ (by omega)
            have hv_lt : v < 2 * m := Nat.mod_lt _ (by omega)
            have hv_dist : (u + m) % (2 * m) = v := by
              simp only [u, v]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : j + 2 * m - 1 + m = 2 * m + (j + (m - 1)) := by omega
              rw [this, Nat.add_mod_left]
            have huv_int : (0 < u ∧ u + 1 < 2 * m) ∨ (0 < v ∧ v + 1 < 2 * m) := by
              by_cases hu0 : u = 0
              · right
                have hv_eq : v = m := by
                  rw [← hv_dist, hu0, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
              · by_cases hul : u = 2 * m - 1
                · right
                  have hv_eq : v = m - 1 := by
                    rw [← hv_dist, hul, show 2 * m - 1 + m = 2 * m + (m - 1) by omega,
                      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  omega
                · left; omega
            -- Pick i in {u, v} with 0 < i < 2m - 1. Notice removing i shrinks the [j .. j+m-2] block to length m-2,
            -- and r lies in the OTHER half (length m - 1), which has TWO trues (the merged true + the other of u,v + r)!
            -- In fact: in p, we have THREE distinct trues: u, v, r, with (u + m) % 2m = v, and r is in the open arc from v to u (length m - 1)!
            -- Removing i in {u, v} turns (i - 1, i, i + 1) into a single true at (i - 1), while keeping the OTHER of {u, v} AND r!
            -- Wait: could r be adjacent to i (so r gets absorbed into the merged true)?
            -- Even if r IS adjacent to i, the remaining arc from i to the other of {u, v} STILL has distance m - 1 in q of length 2(m - 1),
            -- wait: we ALREADY proved that TWO diametrically opposite trues in q of length 2(m-1) rule out EVERY cyclic (m-1)-block of falses!!
            -- OH!! WAIT A SECOND!! STOP EVERYTHING!!
            -- WE DIDN'T EVEN NEED `htwo`!!
            -- IF i IN {u, v} IS STRICTLY INTERIOR (0 < i < 2m - 1), THEN IN q (length 2(m-1)),
            -- BOTH (i - 1) AND ((i - 1) + (m - 1)) % (2*(m - 1)) ARE **ALWAYS** TRUE!!
            -- BECAUSE u AND v ARE AT DISTANCE m IN p (length 2m), SO AFTER REMOVING i (and collapsing 3 positions to 1),
            -- THE MERGED POSITION (i - 1) AND THE SURVIVING OTHER ENDPOINT (v or u) ARE AT DISTANCE m - 1 IN q (length 2(m-1))!!
            -- WAIT A SECOND!! THAT WORKS FOR **ANY** p WITH TWO TRUES AT DISTANCE m, REGARDLESS OF `htwo`!!
            -- CHECK THAT!! In the proof of `hq_opp` above, did we EVER use `htwo`?! NO!! NOT ONCE!!
            rcases huv_int with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
            · -- i = u works!
              right; right
              refine ⟨u, hi1, by omega, hpu, ?_⟩
              set q := p.take (u - 1) ++ [true] ++ p.drop (u + 2)
              have hq_len : q.length = 2 * (m - 1) := by simp [q, hL]; omega
              have hq_u : q[u - 1]! = true := by
                have : q = p.take (u - 1) ++ (true :: p.drop (u + 2)) := by simp [q]
                rw [this, getElemBang_append_right (by simp)]
                simp [show u - 1 - min (u - 1) p.length = 0 by omega]
              have hq_opp : q[(u - 1 + (m - 1)) % (2 * (m - 1))]! = true := by
                by_cases hum : u + m < 2 * m
                · have hv_eq : v = u + m := by rw [← hv_dist, Nat.mod_eq_of_lt hum]
                  have hmod : (u - 1 + (m - 1)) % (2 * (m - 1)) = u + m - 2 := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hmod]
                  have h1 : q = (p.take (u - 1) ++ [true]) ++ p.drop (u + 2) := by simp [q]
                  rw [h1, getElemBang_append_right (by simp; omega)]
                  have hsub : u + m - 2 - (p.take (u - 1) ++ [true]).length = u + m - (u + 2) := by
                    simp [hL]; omega
                  rw [hsub]
                  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
                  have : u + 2 + (u + m - (u + 2)) = v := by omega
                  rw [this]
                  simpa [List.getElem!_eq_getElem?_getD] using hpv
                · have hv_eq : v = u + m - 2 * m := by
                    rw [← hv_dist, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hmod : (u - 1 + (m - 1)) % (2 * (m - 1)) = u - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [hmod]
                  have h1 : q = p.take (u - 1) ++ (true :: p.drop (u + 2)) := by simp [q]
                  rw [h1, getElemBang_append_left (by simp; omega)]
                  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : u - m < u - 1)]
                  have : u - m = v := by omega
                  rw [this]
                  simpa [List.getElem!_eq_getElem?_getD] using hpv
              intro hLq
              unfold LosingPat at hLq
              simp only [hq_len, show 2 * (m - 1) ≠ 0 by omega,
                show 2 * (m - 1) % 2 ≠ 1 by omega, if_false,
                show 2 * (m - 1) / 2 = m - 1 by omega] at hLq
              obtain ⟨j0, hj0lt, hall0⟩ := hLq
              set M := 2 * (m - 1)
              set A := u - 1
              set B := (u - 1 + (m - 1)) % M
              have hA_lt : A < M := by omega
              set dA := (A + M - j0) % M
              by_cases hdA : dA < m - 1
              · have hbad := hall0 dA hdA
                have hmod : (j0 + dA) % M = A := by
                  by_cases hjA : j0 ≤ A
                  · have hdval : dA = A - j0 := by
                      show (A + M - j0) % M = _
                      rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                  · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                    rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt hA_lt]
                rw [hmod, hq_u] at hbad; exact Bool.noConfusion hbad
              · have hB_hit : (dA - (m - 1)) < m - 1 := by
                  have := Nat.mod_lt (A + M - j0) (by omega : 0 < M); omega
                have hbad := hall0 (dA - (m - 1)) hB_hit
                have hmod : (j0 + (dA - (m - 1))) % M = B := by
                  have hstep : (j0 + dA) % M = A := by
                    by_cases hjA : j0 ≤ A
                    · have hdval : dA = A - j0 := by
                        show (A + M - j0) % M = _
                        rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                    · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                      rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                        Nat.mod_eq_of_lt hA_lt]
                  have h1 : (j0 + (dA - (m - 1))) % M = (j0 + dA + (m - 1)) % M := by
                    have : j0 + dA + (m - 1) = M + (j0 + (dA - (m - 1))) := by omega
                    rw [this, Nat.add_mod_left]
                  rw [h1]
                  exact (mod_add_congr hstep).symm
                rw [hmod, hq_opp] at hbad; exact Bool.noConfusion hbad
            · -- i = v works!
              have hu_dist : (v + m) % (2 * m) = u := by
                simp only [u, v]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : j + (m - 1) + m = j + 2 * m - 1 := by omega
                rw [this]
              right; right
              refine ⟨v, hi1, by omega, hpv, ?_⟩
              set q := p.take (v - 1) ++ [true] ++ p.drop (v + 2)
              have hq_len : q.length = 2 * (m - 1) := by simp [q, hL]; omega
              have hq_v : q[v - 1]! = true := by
                have : q = p.take (v - 1) ++ (true :: p.drop (v + 2)) := by simp [q]
                rw [this, getElemBang_append_right (by simp)]
                simp [show v - 1 - min (v - 1) p.length = 0 by omega]
              have hq_opp : q[(v - 1 + (m - 1)) % (2 * (m - 1))]! = true := by
                by_cases hvm : v + m < 2 * m
                · have hu_eq : u = v + m := by rw [← hu_dist, Nat.mod_eq_of_lt hvm]
                  have hmod : (v - 1 + (m - 1)) % (2 * (m - 1)) = v + m - 2 := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hmod]
                  have h1 : q = (p.take (v - 1) ++ [true]) ++ p.drop (v + 2) := by simp [q]
                  rw [h1, getElemBang_append_right (by simp; omega)]
                  have hsub : v + m - 2 - (p.take (v - 1) ++ [true]).length = v + m - (v + 2) := by
                    simp [hL]; omega
                  rw [hsub]
                  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
                  have : v + 2 + (v + m - (v + 2)) = u := by omega
                  rw [this]
                  simpa [List.getElem!_eq_getElem?_getD] using hpu
                · have hu_eq : u = v + m - 2 * m := by
                    rw [← hu_dist, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hmod : (v - 1 + (m - 1)) % (2 * (m - 1)) = v - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [hmod]
                  have h1 : q = p.take (v - 1) ++ (true :: p.drop (v + 2)) := by simp [q]
                  rw [h1, getElemBang_append_left (by simp; omega)]
                  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : v - m < v - 1)]
                  have : v - m = u := by omega
                  rw [this]
                  simpa [List.getElem!_eq_getElem?_getD] using hpu
              intro hLq
              unfold LosingPat at hLq
              simp only [hq_len, show 2 * (m - 1) ≠ 0 by omega,
                show 2 * (m - 1) % 2 ≠ 1 by omega, if_false,
                show 2 * (m - 1) / 2 = m - 1 by omega] at hLq
              obtain ⟨j0, hj0lt, hall0⟩ := hLq
              set M := 2 * (m - 1)
              set A := v - 1
              set B := (v - 1 + (m - 1)) % M
              have hA_lt : A < M := by omega
              set dA := (A + M - j0) % M
              by_cases hdA : dA < m - 1
              · have hbad := hall0 dA hdA
                have hmod : (j0 + dA) % M = A := by
                  by_cases hjA : j0 ≤ A
                  · have hdval : dA = A - j0 := by
                      show (A + M - j0) % M = _
                      rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                  · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                    rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt hA_lt]
                rw [hmod, hq_v] at hbad; exact Bool.noConfusion hbad
              · have hB_hit : (dA - (m - 1)) < m - 1 := by
                  have := Nat.mod_lt (A + M - j0) (by omega : 0 < M); omega
                have hbad := hall0 (dA - (m - 1)) hB_hit
                have hmod : (j0 + (dA - (m - 1))) % M = B := by
                  have hstep : (j0 + dA) % M = A := by
                    by_cases hjA : j0 ≤ A
                    · have hdval : dA = A - j0 := by
                        show (A + M - j0) % M = _
                        rw [show A + M - j0 = M + (A - j0) by omega, Nat.add_mod_left,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [hdval, Nat.add_sub_of_le hjA, Nat.mod_eq_of_lt hA_lt]
                    · have hdval : dA = A + M - j0 := Nat.mod_eq_of_lt (by omega)
                      rw [hdval, show j0 + (A + M - j0) = M + A by omega, Nat.add_mod_left,
                        Nat.mod_eq_of_lt hA_lt]
                  have h1 : (j0 + (dA - (m - 1))) % M = (j0 + dA + (m - 1)) % M := by
                    have : j0 + dA + (m - 1) = M + (j0 + (dA - (m - 1))) := by omega
                    rw [this, Nat.add_mod_left]
                  rw [h1]
                  exact (mod_add_congr hstep).symm
                rw [hmod, hq_opp] at hbad; exact Bool.noConfusion hbad
        · -- Case B: NO cyclic run of (m - 1) falses exists in p!
          -- Then ANY interior true i (0 < i < 2m - 1) works!
          -- First find an interior true: from hno_m 1, there is a true in [1 .. m] ⊆ [1 .. 2m - 2]!
          obtain ⟨t0, ht0, htrue0⟩ := hno_m 1 (by omega)
          have hi_mod : (1 + t0) % (2 * m) = 1 + t0 := Nat.mod_eq_of_lt (by omega)
          rw [hi_mod] at htrue0
          set i := 1 + t0
          have hi1 : 0 < i := by omega
          have hi2 : i + 1 < 2 * m := by omega
          right; right
          refine ⟨i, hi1, by omega, htrue0, ?_⟩
          set q := p.take (i - 1) ++ [true] ++ p.drop (i + 2)
          have hq_len : q.length = 2 * (m - 1) := by simp [q, hL]; omega
          intro hLq
          unfold LosingPat at hLq
          simp only [hq_len, show 2 * (m - 1) ≠ 0 by omega,
            show 2 * (m - 1) % 2 ≠ 1 by omega, if_false,
            show 2 * (m - 1) / 2 = m - 1 by omega] at hLq
          obtain ⟨j0, hj0lt, hall0⟩ := hLq
          -- The block [j0 .. j0 + m - 2] in q avoids (i - 1) (where q[i-1]! = true), so it maps injectively to a cyclic (m - 1)-block of falses in p!
          have hq_i : q[i - 1]! = true := by
            have : q = p.take (i - 1) ++ (true :: p.drop (i + 2)) := by simp [q]
            rw [this, getElemBang_append_right (by simp)]
            simp [show i - 1 - min (i - 1) p.length = 0 by omega]
          set M := 2 * (m - 1)
          set d := (j0 + M - (i - 1)) % M
          have hd_pos : 1 ≤ d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            have hj0_eq : j0 = i - 1 := by
              by_cases hji : i - 1 ≤ j0
              · have : (j0 + M - (i - 1)) % M = j0 - (i - 1) := by
                  rw [show j0 + M - (i - 1) = M + (j0 - (i - 1)) by omega, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by omega)]
                omega
              · have : (j0 + M - (i - 1)) % M = j0 + M - (i - 1) := Nat.mod_eq_of_lt (by omega)
                omega
            have hbad := hall0 0 (by omega)
            rw [hj0_eq, add_zero, Nat.mod_eq_of_lt (by omega), hq_i] at hbad
            exact Bool.noConfusion hbad
          have hd_hi : d + (m - 1) ≤ M := by
            by_contra hgt
            push Not at hgt
            have ht : M - d < m - 1 := by omega
            have hbad := hall0 (M - d) ht
            have hstep : (i - 1 + d) % M = j0 := by
              by_cases hji : i - 1 ≤ j0
              · have hdval : d = j0 - (i - 1) := by
                  show (j0 + M - (i - 1)) % M = _
                  rw [show j0 + M - (i - 1) = M + (j0 - (i - 1)) by omega, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hdval, Nat.add_sub_of_le hji, Nat.mod_eq_of_lt hj0lt]
              · have hdval : d = j0 + M - (i - 1) := Nat.mod_eq_of_lt (by omega)
                rw [hdval, show i - 1 + (j0 + M - (i - 1)) = M + j0 by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt hj0lt]
            have hd_lt_M : d < M := Nat.mod_lt _ (by omega)
            have hmod : (j0 + (M - d)) % M = i - 1 := by
              rw [mod_add_congr hstep,
                show i - 1 + d + (M - d) = M + (i - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod, hq_i] at hbad; exact Bool.noConfusion hbad
          -- Now map offset d + t (in [1 .. M - 1]) after (i - 1) in q to offset (d + 1) + t after (i + 1) in p!
          apply hex
          refine ⟨(i + 1 + d) % (2 * m), Nat.mod_lt _ (by omega), fun t ht => ?_⟩
          have hidx_p : ((i + 1 + d) % (2 * m) + t) % (2 * m) = (i + 1 + (d + t)) % (2 * m) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          rw [hidx_p]
          have hq_val : q[(i - 1 + (d + t)) % M]! = false := by
            have hstep : (i - 1 + d) % M = j0 := by
              by_cases hji : i - 1 ≤ j0
              · have hdval : d = j0 - (i - 1) := by
                  show (j0 + M - (i - 1)) % M = _
                  rw [show j0 + M - (i - 1) = M + (j0 - (i - 1)) by omega, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hdval, Nat.add_sub_of_le hji, Nat.mod_eq_of_lt hj0lt]
              · have hdval : d = j0 + M - (i - 1) := Nat.mod_eq_of_lt (by omega)
                rw [hdval, show i - 1 + (j0 + M - (i - 1)) = M + j0 by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt hj0lt]
            have hmod : (i - 1 + (d + t)) % M = (j0 + t) % M := by
              rw [show i - 1 + (d + t) = (i - 1 + d) + t by omega]
              exact (mod_add_congr hstep).symm
            rw [hmod]; exact hall0 t ht
          by_cases hwrap : i - 1 + (d + t) < M
          · rw [Nat.mod_eq_of_lt hwrap] at hq_val
            have hmod_p : (i + 1 + (d + t)) % (2 * m) = i + 1 + (d + t) := Nat.mod_eq_of_lt (by omega)
            rw [hmod_p]
            have h1 : q = (p.take (i - 1) ++ [true]) ++ p.drop (i + 2) := by simp [q]
            rw [h1, getElemBang_append_right (by simp; omega)] at hq_val
            have hsub : i - 1 + (d + t) - (p.take (i - 1) ++ [true]).length = d + t - 1 := by
              simp [hL]; omega
            rw [hsub] at hq_val
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop] at hq_val
            have hidx : i + 2 + (d + t - 1) = i + 1 + (d + t) := by omega
            rw [hidx] at hq_val
            simpa [List.getElem!_eq_getElem?_getD] using hq_val
          · have hmod_q : (i - 1 + (d + t)) % M = i - 1 + (d + t) - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod_q] at hq_val
            have hmod_p : (i + 1 + (d + t)) % (2 * m) = i - 1 + (d + t) - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hmod_p]
            have h1 : q = p.take (i - 1) ++ (true :: p.drop (i + 2)) := by simp [q]
            rw [h1, getElemBang_append_left (by simp; omega)] at hq_val
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega : i - 1 + (d + t) - M < i - 1)] at hq_val
            simpa [List.getElem!_eq_getElem?_getD] using hq_val
  · -- Odd length 2k + 1
    cases k with
    | zero =>
      -- p.length = 1: ¬ LosingPat [a] => a = true
      left
      cases p with
      | nil => simp at hk
      | cons a l =>
        cases l with
        | nil =>
          simp only [losingPat_singleton] at hwin
          have ha : a = true := by cases a <;> simp_all
          simp [ha, losingPat_nil]
        | cons _ _ => simp at hk
    | succ k' =>
      set m := k' + 1
      have hL : p.length = 2 * m + 1 := by omega
      -- No block of m falses inside [1 .. 2m - 1]
      have hno_m : ∀ j, 1 ≤ j → j ≤ m → ∃ t < m, p[j + t]! = true := by
        intro j hj1 hjm
        by_contra hall
        push Not at hall
        apply hwin
        unfold LosingPat
        simp only [hL, show 2 * m + 1 ≠ 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
          if_false, if_true, show (2 * m + 1) / 2 = m by omega, show m ≠ 0 by omega]
        exact ⟨j, hj1, hjm, fun t ht => Bool.eq_false_iff.mpr (hall t ht)⟩
      -- If middle p[m]! = true, remove m!
      by_cases hmid : p[m]! = true
      · right; right
        refine ⟨m, by omega, by omega, hmid, ?_⟩
        set q := p.take (m - 1) ++ [true] ++ p.drop (m + 2)
        have hq_len : q.length = 2 * (m - 1) + 1 := by simp [q, hL]; omega
        have hq_mid : q[m - 1]! = true := by
          have : q = p.take (m - 1) ++ (true :: p.drop (m + 2)) := by simp [q]
          rw [this, getElemBang_append_right (by simp)]
          simp [show m - 1 - min (m - 1) p.length = 0 by omega]
        intro hLq
        unfold LosingPat at hLq
        simp only [hq_len, show 2 * (m - 1) + 1 ≠ 0 by omega,
          show (2 * (m - 1) + 1) % 2 = 1 by omega, if_false, if_true,
          show (2 * (m - 1) + 1) / 2 = m - 1 by omega] at hLq
        split_ifs at hLq with hm1
        · rw [hm1] at hq_mid; rw [hq_mid] at hLq; exact Bool.noConfusion hLq
        · obtain ⟨j0, hj01, hj0m, hall0⟩ := hLq
          have hbad := hall0 (m - 1 - j0) (by omega)
          rw [show j0 + (m - 1 - j0) = m - 1 by omega, hq_mid] at hbad
          exact Bool.noConfusion hbad
      · -- p[m]! = false! Look for the largest i < m with p[i]! = true!
        -- Must exist in [1 .. m - 1] since hno_m 1 gives a true in [1 .. m] and p[m]! = false!
        have hpm_f : p[m]! = false := Bool.eq_false_iff.mpr hmid
        have hex_left : (Finset.Icc 1 (m - 1)).filter (fun i => p[i]! = true) |>.Nonempty := by
          obtain ⟨t, ht, htr⟩ := hno_m 1 le_rfl (by omega)
          have hlt : 1 + t < m := by
            by_contra hge
            have : 1 + t = m := by omega
            rw [this, hpm_f] at htr; exact Bool.noConfusion htr
          exact ⟨1 + t, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, htr⟩⟩
        set S := (Finset.Icc 1 (m - 1)).filter (fun i => p[i]! = true)
        set i := S.max' hex_left
        have hi_mem : i ∈ S := Finset.max'_mem S hex_left
        simp only [S, mem_filter, mem_Icc] at hi_mem
        obtain ⟨⟨hi1, him⟩, hpi⟩ := hi_mem
        -- Every position in [i + 1 .. m] is false!
        have hfalse_to_m : ∀ r, i + 1 ≤ r → r ≤ m → p[r]! = false := by
          intro r hr1 hrm
          by_cases hrm' : r = m
          · subst hrm'; exact hpm_f
          · by_contra hf
            have htr : p[r]! = true := by cases h0 : p[r]! <;> simp_all
            have hrS : r ∈ S := by simp only [S, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, htr⟩
            have hle := Finset.le_max' S r hrS
            omega
        -- Remove interior true at i!
        right; right
        refine ⟨i, hi1, by omega, hpi, ?_⟩
        set q := p.take (i - 1) ++ [true] ++ p.drop (i + 2)
        have hq_len : q.length = 2 * (m - 1) + 1 := by simp [q, hL]; omega
        -- Notice q[i - 1]! = true!
        have hq_i : q[i - 1]! = true := by
          have : q = p.take (i - 1) ++ (true :: p.drop (i + 2)) := by simp [q]
          rw [this, getElemBang_append_right (by simp)]
          simp [show i - 1 - min (i - 1) p.length = 0 by omega]
        -- Also hno_m (i + 1) gives a true in [i + 1 .. i + m], which MUST be > m (since [i+1 .. m] are all false)!
        obtain ⟨t1, ht1, htr1⟩ := hno_m (i + 1) (by omega) (by omega)
        have hgt_m : m < i + 1 + t1 := by
          by_contra hle
          have := hfalse_to_m (i + 1 + t1) (by omega) (by omega)
          rw [this] at htr1; exact Bool.noConfusion htr1
        -- In q, position (i + 1 + t1) - 2 = i + t1 - 1 is true!
        have hq_r : q[i + t1 - 1]! = true := by
          have h1 : q = (p.take (i - 1) ++ [true]) ++ p.drop (i + 2) := by simp [q]
          rw [h1, getElemBang_append_right (by simp; omega)]
          have hsub : i + t1 - 1 - (p.take (i - 1) ++ [true]).length = t1 - 1 := by simp [hL]; omega
          rw [hsub]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
          have : i + 2 + (t1 - 1) = i + 1 + t1 := by omega
          rw [this]
          simpa [List.getElem!_eq_getElem?_getD] using htr1
        -- Now (i - 1) < (m - 1) < (i + t1 - 1), and their distance is (i + t1 - 1) - (i - 1) = t1 < m, so <= m - 1!
        -- Wait: if m - 1 = 0, impossible since i <= m - 1 and 1 <= i => m >= 2!
        have hm2 : 2 ≤ m := by omega
        intro hLq
        unfold LosingPat at hLq
        simp only [hq_len, show 2 * (m - 1) + 1 ≠ 0 by omega,
          show (2 * (m - 1) + 1) % 2 = 1 by omega, if_false, if_true,
          show (2 * (m - 1) + 1) / 2 = m - 1 by omega, show m - 1 ≠ 0 by omega] at hLq
        obtain ⟨j0, hj01, hj0m, hall0⟩ := hLq
        -- Every block [j0 .. j0 + m - 2] with 1 <= j0 <= m - 1 contains m - 1!
        -- Since i - 1 < m - 1 < i + t1 - 1 and (i + t1 - 1) - (i - 1) = t1 <= m - 1:
        -- either j0 <= i - 1 (so i - 1 is in [j0 .. j0 + m - 2]!) or i <= j0 (so j0 + m - 2 >= i + m - 2 >= i + t1 - 1, so i + t1 - 1 is in [j0 .. j0 + m - 2]!)
        by_cases hj_le : j0 ≤ i - 1
        · have hbad := hall0 (i - 1 - j0) (by omega)
          rw [show j0 + (i - 1 - j0) = i - 1 by omega, hq_i] at hbad
          exact Bool.noConfusion hbad
        · have hbad := hall0 (i + t1 - 1 - j0) (by omega)
          rw [show j0 + (i + t1 - 1 - j0) = i + t1 - 1 by omega, hq_r] at hbad
          exact Bool.noConfusion hbad

lemma winning_of_not_losingPat :
    ∀ n : ℕ, ∀ rs : List ℕ, rs.length = n → (∀ r ∈ rs, 1 ≤ r) →
      ¬ LosingPat (pat rs) → ∀ c : Bool, Winning (decodeRuns c rs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro rs hlen hpos hwin c
    cases rs with
    | nil => exact Winning.nil
    | cons r0 rs0 =>
      have hne : pat (r0 :: rs0) ≠ [] := by simp [pat]
      rcases exists_good_move (pat (r0 :: rs0)) hne hwin with
        ⟨h0, htail⟩ | ⟨hlast, hdrop⟩ | ⟨i, hi1, hi2, hpi, hmid⟩
      · -- Head run has length >= 2
        have hr0 : 2 ≤ r0 := by
          simp only [pat, List.map_cons, getElemBang_cons_zero, decide_eq_true_eq] at h0
          exact h0
        have hwin' : Winning (decodeRuns (!c) rs0) :=
          ih rs0.length (by simp at hlen; omega) rs0 rfl
            (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
            (by simpa [pat] using htail) (!c)
        have hstep := Winning.step [] (decodeRuns (!c) rs0) c r0 hr0 (by simpa using hwin')
        simpa [decodeRuns] using hstep
      · -- Last run has length >= 2
        obtain ⟨rs', rlast, hrs_eq⟩ := exists_concat_of_ne_nil (List.cons_ne_nil r0 rs0)
        have hrlast : 2 ≤ rlast := by
          rw [hrs_eq] at hlast
          simp only [pat, List.map_append, List.map_singleton, List.length_append,
            List.length_map, List.length_singleton, Nat.add_sub_cancel] at hlast
          rw [getElemBang_append_right (by simp)] at hlast
          simp only [List.length_map, Nat.sub_self, getElemBang_cons_zero, decide_eq_true_eq] at hlast
          exact hlast
        have hwin' : Winning (decodeRuns c rs') := by
          refine ih rs'.length (by rw [hrs_eq] at hlen; simp at hlen; omega) rs' rfl
            (fun r hr => hpos r (hrs_eq ▸ List.mem_append_left _ hr)) ?_ c
          rw [hrs_eq] at hdrop
          simpa [pat, List.dropLast_concat] using hdrop
        rw [hrs_eq, decodeRuns_append]
        simp only [decodeRuns, List.append_nil]
        simpa only [List.append_nil] using
          Winning.step (decodeRuns c rs') [] _ rlast hrlast (by simpa using hwin')
      · -- Interior run at index i has length >= 2
        set rs := r0 :: rs0
        have hlen_rs : rs.length = n := hlen
        have hi2' : i + 1 < rs.length := by simpa [pat] using hi2
        -- Split rs = rsL ++ [r1, r2, r3] ++ rsR where rsL.length = i - 1
        set rsL := rs.take (i - 1)
        set r1 := rs[i - 1]!
        set r2 := rs[i]!
        set r3 := rs[i + 1]!
        set rsR := rs.drop (i + 2)
        have hsplit : rs = rsL ++ [r1, r2, r3] ++ rsR := by
          have h1 : rs = rs.take (i - 1) ++ rs.drop (i - 1) := (List.take_append_drop (i - 1) rs).symm
          have hcons : ∀ k (hk : k < rs.length), rs.drop k = rs[k]! :: rs.drop (k + 1) := by
            intro k hk
            rw [List.drop_eq_getElem_cons hk]
            simp [hk]
          have h2 : rs.drop (i - 1) = r1 :: r2 :: r3 :: rs.drop (i + 2) := by
            rw [hcons (i - 1) (by omega), show i - 1 + 1 = i by omega,
              hcons i (by omega), hcons (i + 1) (by omega)]
          rw [h1, h2]
          simp [rsL, rsR]
        have hr1_pos : 1 ≤ r1 := hpos r1 (hsplit ▸ by simp)
        have hr2_ge2 : 2 ≤ r2 := by
          have hget_pat : (pat rs)[i]! = decide (2 ≤ rs[i]!) := by
            simp only [pat, List.getElem!_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : i < rs.length), Option.map_some, Option.getD_some]
          rw [hget_pat, decide_eq_true_eq] at hpi
          exact hpi
        have hr3_pos : 1 ≤ r3 := hpos r3 (hsplit ▸ by simp)
        set rs' := rsL ++ [r1 + r3] ++ rsR
        have hpat' : pat rs' = (pat rs).take (i - 1) ++ [true] ++ (pat rs).drop (i + 2) := by
          simp only [rs', pat, List.map_append, List.map_singleton, show 2 ≤ r1 + r3 by omega,
            decide_true, rsL, rsR, List.map_take, List.map_drop]
        have hpos' : ∀ r ∈ rs', 1 ≤ r := by
          intro r hr
          simp only [rs', List.mem_append, List.mem_singleton] at hr
          rcases hr with (hr | rfl) | hr
          · exact hpos r (hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hr))
          · omega
          · exact hpos r (hsplit ▸ List.mem_append_right _ hr)
        have hwin' : Winning (decodeRuns c rs') :=
          ih rs'.length (by simp [rs', rsL, rsR]; omega) rs' rfl hpos' (hpat' ▸ hmid) c
        -- Now relate decodeRuns c rs and decodeRuns c rs' via Winning.step!
        set cL := if rsL.length % 2 = 0 then c else !c
        have hdec_rs' : decodeRuns c rs' =
            (decodeRuns c rsL ++ List.replicate r1 cL) ++
            (List.replicate r3 cL ++ decodeRuns (!cL) rsR) := by
          have hparity : (if (rsL ++ [r1 + r3]).length % 2 = 0 then c else !c) = !cL := by
            simp only [List.length_append, List.length_singleton, cL]
            by_cases h : rsL.length % 2 = 0
            · have h1 : (rsL.length + 1) % 2 = 1 := by omega
              simp [h, h1]
            · have h0 : (rsL.length + 1) % 2 = 0 := by omega
              simp [h, h0]
          simp only [rs']
          rw [decodeRuns_append, hparity, decodeRuns_append]
          simp only [decodeRuns, cL, List.append_nil, List.append_assoc]
          rw [← List.append_assoc (List.replicate r1 cL), ← List.replicate_add]
        have hdec_rs : decodeRuns c rs =
            (decodeRuns c rsL ++ List.replicate r1 cL) ++
            List.replicate r2 (!cL) ++
            (List.replicate r3 cL ++ decodeRuns (!cL) rsR) := by
          have hparity3 : (if (rsL ++ [r1, r2, r3]).length % 2 = 0 then c else !c) = !cL := by
            simp only [List.length_append, List.length_cons, List.length_nil, cL]
            by_cases h : rsL.length % 2 = 0
            · have h1 : (rsL.length + 3) % 2 = 1 := by omega
              simp [h, h1]
            · have h0 : (rsL.length + 3) % 2 = 0 := by omega
              simp [h, h0]
          conv_lhs => rw [hsplit]
          rw [decodeRuns_append, hparity3, decodeRuns_append]
          simp [decodeRuns, cL, List.append_assoc]
        rw [hdec_rs]
        exact Winning.step _ _ (!cL) r2 hr2_ge2 (hdec_rs' ▸ hwin')

theorem winning_iff_not_losingPat (w : List Bool) :
    Winning w ↔ ¬ LosingPat (pat (encodeRuns w)) := by
  constructor
  · exact not_losingPat_of_winning
  · intro h
    by_cases hw : w = []
    · subst hw; exact Winning.nil
    · have hdec := decode_encodeRuns w hw
      rw [← hdec]
      exact winning_of_not_losingPat (encodeRuns w).length (encodeRuns w) rfl
        (encodeRuns_pos w) h (w.head hw)

-- Part 5: Counting losing strings and generating function identity in PowerSeries ℤ

def vectorEquivFin (n : ℕ) : Vector Bool n ≃ (Fin n → Bool) where
  toFun v i := v[i]
  invFun f := Vector.ofFn f
  left_inv v := by
    ext i hi
    simp
  right_inv f := by
    funext i
    simp

instance (n : ℕ) : Fintype (Vector Bool n) :=
  Fintype.ofEquiv (Fin n → Bool) (vectorEquivFin n).symm

noncomputable def loseCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Vector Bool n => LosingPat (pat (encodeRuns w.toList))).card

lemma a_add_loseCount (n : ℕ) : a n + loseCount n = 2 ^ n := by
  classical
  unfold a loseCount
  have h1 : Nat.card {w : Vector Bool n // Winning w.toList} =
      (Finset.univ.filter fun w : Vector Bool n => ¬ LosingPat (pat (encodeRuns w.toList))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp [winning_iff_not_losingPat]
  rw [h1]
  have hsum : (Finset.univ.filter fun w : Vector Bool n => LosingPat (pat (encodeRuns w.toList))).card +
      (Finset.univ.filter fun w : Vector Bool n => ¬ LosingPat (pat (encodeRuns w.toList))).card =
      (Finset.univ : Finset (Vector Bool n)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext w
      simp [em]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [mem_filter] at h1 h2
      exact h2.2 h1.2
  have htot : (Finset.univ : Finset (Vector Bool n)).card = 2 ^ n := by
    change Fintype.card (Vector Bool n) = 2 ^ n
    rw [Fintype.card_congr (vectorEquivFin n)]
    simp
  omega

-- Positive compositions of n with m parts (each >= 1)
def posComp (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m n).filter fun t => ∀ i, 1 ≤ t i

-- Compositions of n with m+1 parts: first part >= 2, remaining m parts >= 1
def posComp2 (m n : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (Finset.Nat.antidiagonalTuple (m + 1) n).filter fun t => 2 ≤ t 0 ∧ ∀ i, 1 ≤ t i

noncomputable def U : PowerSeries ℤ := PowerSeries.mk fun _ => 1
noncomputable def Arun : PowerSeries ℤ := PowerSeries.X * U
noncomputable def Brun : PowerSeries ℤ := PowerSeries.X ^ 2 * U

lemma one_sub_X_mul_U : (1 - PowerSeries.X) * U = 1 := by
  ext n
  cases n with
  | zero => simp [U]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    simp [U]

lemma coeff_Arun (n : ℕ) : PowerSeries.coeff n Arun = if 1 ≤ n then 1 else 0 := by
  cases n with
  | zero => simp [Arun]
  | succ n => simp [Arun, PowerSeries.coeff_succ_X_mul, U]

lemma coeff_Brun (n : ℕ) : PowerSeries.coeff n Brun = if 2 ≤ n then 1 else 0 := by
  cases n with
  | zero => simp [Brun, sq]
  | succ m =>
    cases m with
    | zero =>
      have : Brun = PowerSeries.X * (PowerSeries.X * U) := by simp only [Brun]; ring
      rw [this, PowerSeries.coeff_succ_X_mul]
      simp
    | succ m' =>
      have : Brun = PowerSeries.X * (PowerSeries.X * U) := by simp only [Brun]; ring
      rw [this, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      simp [U]

lemma coeff_mul_eq (f g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

lemma card_posComp_eq_coeff (m : ℕ) :
    ∀ n : ℕ, ((posComp m n).card : ℤ) = PowerSeries.coeff n (Arun ^ m) := by
  induction m with
  | zero =>
    intro n
    cases n with
    | zero =>
      have hcard : (posComp 0 0).card = 1 := by
        have : posComp 0 0 = {Fin.elim0} := by
          ext t
          simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple, mem_singleton]
          constructor
          · intro _; funext i; exact Fin.elim0 i
          · rintro rfl; exact ⟨by simp, fun i => Fin.elim0 i⟩
        rw [this, card_singleton]
      simp [hcard]
    | succ n =>
      have hcard : (posComp 0 (n + 1)).card = 0 := by
        unfold posComp
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t ht
        simp at ht
      simp [hcard]
  | succ m ih =>
    intro n
    rw [pow_succ', coeff_mul_eq]
    have hsplit : (posComp (m + 1) n).card =
        ∑ i ∈ range (n + 1), if 1 ≤ i then (posComp m (n - i)).card else 0 := by
      have hpart : posComp (m + 1) n =
          (range (n + 1)).biUnion fun i => (posComp (m + 1) n).filter fun t => t 0 = i := by
        ext t
        simp only [mem_biUnion, mem_range, mem_filter]
        constructor
        · intro ht
          have hsum : ∑ j : Fin (m + 1), t j = n :=
            (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1)
          have hle : t 0 ≤ n := by
            rw [← hsum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          exact ⟨t 0, Nat.lt_succ_of_le hle, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      rw [hpart, card_biUnion]
      · refine sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        by_cases hi1 : 1 ≤ i
        · rw [if_pos hi1]
          refine Finset.card_bij (fun t _ => fun j : Fin m => t j.succ) ?_ ?_ ?_
          · intro t ht
            simp only [mem_filter, posComp, Finset.Nat.mem_antidiagonalTuple] at ht ⊢
            obtain ⟨⟨hsum, hpos⟩, ht0⟩ := ht
            rw [Fin.sum_univ_succ, ht0] at hsum
            exact ⟨by omega, fun j => hpos j.succ⟩
          · intro t1 ht1 t2 ht2 heq
            simp only [mem_filter] at ht1 ht2
            funext j
            cases j using Fin.cases with
            | zero => rw [ht1.2, ht2.2]
            | succ j' => exact congrFun heq j'
          · intro s hs
            simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hs
            refine ⟨Fin.cons i s, ?_, ?_⟩
            · simp only [mem_filter, posComp, Finset.Nat.mem_antidiagonalTuple]
              refine ⟨⟨?_, ?_⟩, rfl⟩
              · rw [Fin.sum_univ_succ]; simp [hs.1]; omega
              · intro j; cases j using Fin.cases with
                | zero => exact hi1
                | succ j' => exact hs.2 j'
            · funext j; simp
        · rw [if_neg hi1, card_eq_zero, filter_eq_empty_iff]
          intro t ht
          have hpos := (mem_filter.mp ht).2 0
          omega
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ha hb
        simp only [mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [hsplit]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_Arun, ← ih (n - i)]
    split_ifs <;> simp

lemma card_posComp2_eq_coeff (m n : ℕ) :
    ((posComp2 m n).card : ℤ) = PowerSeries.coeff n (Brun * Arun ^ m) := by
  rw [coeff_mul_eq]
  have hsplit : (posComp2 m n).card =
      ∑ i ∈ range (n + 1), if 2 ≤ i then (posComp m (n - i)).card else 0 := by
    have hpart : posComp2 m n =
        (range (n + 1)).biUnion fun i => (posComp2 m n).filter fun t => t 0 = i := by
      ext t
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro ht
        have hsum : ∑ j : Fin (m + 1), t j = n :=
          (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1)
        have hle : t 0 ≤ n := by
          rw [← hsum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        exact ⟨t 0, Nat.lt_succ_of_le hle, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases hi2 : 2 ≤ i
      · rw [if_pos hi2]
        refine Finset.card_bij (fun t _ => fun j : Fin m => t j.succ) ?_ ?_ ?_
        · intro t ht
          simp only [mem_filter, posComp2, posComp, Finset.Nat.mem_antidiagonalTuple] at ht ⊢
          obtain ⟨⟨hsum, _, hpos⟩, ht0⟩ := ht
          rw [Fin.sum_univ_succ, ht0] at hsum
          exact ⟨by omega, fun j => hpos j.succ⟩
        · intro t1 ht1 t2 ht2 heq
          simp only [mem_filter] at ht1 ht2
          funext j
          cases j using Fin.cases with
          | zero => rw [ht1.2, ht2.2]
          | succ j' => exact congrFun heq j'
        · intro s hs
          simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hs
          refine ⟨Fin.cons i s, ?_, ?_⟩
          · simp only [mem_filter, posComp2, Finset.Nat.mem_antidiagonalTuple]
            refine ⟨⟨?_, hi2, ?_⟩, rfl⟩
            · rw [Fin.sum_univ_succ]; simp [hs.1]; omega
            · intro j; cases j using Fin.cases with
              | zero => simp; omega
              | succ j' => exact hs.2 j'
          · funext j; simp
      · rw [if_neg hi2, card_eq_zero, filter_eq_empty_iff]
        intro t ht
        have h2 := (mem_filter.mp ht).2.1
        omega
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ha hb
      simp only [mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hsplit]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_Brun, ← card_posComp_eq_coeff m (n - i)]
  split_ifs <;> simp

-- Count losing run-tuples of fixed length L summing to n (ignoring starting color -> factor 2)
def loseTuples (L n : ℕ) : Finset (Fin L → ℕ) :=
  (posComp L n).filter fun t => LosingPat (pat (List.ofFn t))

lemma loseCount_eq_two_mul_sum (n : ℕ) (hn : 1 ≤ n) :
    loseCount n = 2 * ∑ L ∈ Icc 1 n, (loseTuples L n).card := by
  -- Bijection between losing vectors of length n and (c : Bool) × (L ∈ Icc 1 n) × (t ∈ loseTuples L n)
  set S := (Finset.univ : Finset Bool) ×ˢ ((Icc 1 n).sigma fun L => loseTuples L n)
  have hScard : S.card = 2 * ∑ L ∈ Icc 1 n, (loseTuples L n).card := by
    simp [S, card_product, card_sigma]
  rw [← hScard]
  unfold loseCount
  refine Finset.card_bij
    (fun w _ =>
      have hwne : w.toList ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [Vector.length_toList] at this; simp at this; omega
      let rs := encodeRuns w.toList
      (w.toList.head hwne, (⟨rs.length, fun i : Fin rs.length => rs[i.val]⟩ : (L : ℕ) × (Fin L → ℕ)))) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have hwne : w.toList ≠ [] := by
      intro h0; have := congrArg List.length h0; rw [Vector.length_toList] at this; simp at this; omega
    set rs := encodeRuns w.toList
    have hpos : ∀ r ∈ rs, 1 ≤ r := encodeRuns_pos w.toList
    have hsum : rs.sum = n := by
      have hdec := decode_encodeRuns w.toList hwne
      have hlen := congrArg List.length hdec
      rw [decodeRuns_length, Vector.length_toList] at hlen
      exact hlen
    have hrs_len1 : 1 ≤ rs.length := List.length_pos_iff_ne_nil.mpr (encodeRuns_ne_nil hwne)
    have hrs_len2 : rs.length ≤ n := by
      have hge : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ r) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons r t ih =>
          intro hl
          have hr : 1 ≤ r := hl r List.mem_cons_self
          have ht : t.length ≤ t.sum := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp; omega
      have := hge rs hpos
      omega
    simp only [S, mem_product, mem_univ, true_and, mem_sigma, mem_Icc, loseTuples, posComp,
      mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨⟨hrs_len1, hrs_len2⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← List.sum_ofFn]
      have hof : List.ofFn (fun i : Fin rs.length => rs[i.val]) = rs := List.ofFn_getElem
      rw [hof, hsum]
    · intro i; exact hpos _ (List.getElem_mem _)
    · have hof : List.ofFn (fun i : Fin rs.length => rs[i.val]) = rs := List.ofFn_getElem
      rwa [hof]
  · intro w1 hw1 w2 hw2 heq
    have hw1ne : w1.toList ≠ [] := by
      intro h0; have := congrArg List.length h0; rw [Vector.length_toList] at this; simp at this; omega
    have hw2ne : w2.toList ≠ [] := by
      intro h0; have := congrArg List.length h0; rw [Vector.length_toList] at this; simp at this; omega
    have hc : w1.toList.head hw1ne = w2.toList.head hw2ne := (Prod.mk.inj heq).1
    have hsig := (Prod.mk.inj heq).2
    have hlen : (encodeRuns w1.toList).length = (encodeRuns w2.toList).length :=
      congrArg Sigma.fst hsig
    have hrs : encodeRuns w1.toList = encodeRuns w2.toList := by
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have hheq : HEq (fun j : Fin (encodeRuns w1.toList).length => (encodeRuns w1.toList)[j.val])
          (fun j : Fin (encodeRuns w2.toList).length => (encodeRuns w2.toList)[j.val]) :=
        (Sigma.mk.inj_iff.mp hsig).2
      have hfun : ∀ (n1 n2 : ℕ) (f1 : Fin n1 → ℕ) (f2 : Fin n2 → ℕ),
          n1 = n2 → HEq f1 f2 → ∀ (i : ℕ) (h1 : i < n1) (h2 : i < n2), f1 ⟨i, h1⟩ = f2 ⟨i, h2⟩ := by
        rintro n1 _ f1 f2 rfl h; subst h; intro _ _ _; rfl
      exact hfun _ _ _ _ hlen hheq i hi1 hi2
    have hlist : w1.toList = w2.toList := by
      rw [← decode_encodeRuns w1.toList hw1ne, ← decode_encodeRuns w2.toList hw2ne, hc, hrs]
    ext i hi
    have h1 : w1.toList[i]'(by rw [Vector.length_toList]; exact hi) = w1[i] :=
      Vector.getElem_toList (by rw [Vector.length_toList]; exact hi)
    have h2 : w2.toList[i]'(by rw [Vector.length_toList]; exact hi) = w2[i] :=
      Vector.getElem_toList (by rw [Vector.length_toList]; exact hi)
    rw [← h1, ← h2]
    simp [hlist]
  · intro p hp
    simp only [S, mem_product, mem_univ, true_and, mem_sigma, mem_Icc, loseTuples, posComp,
      mem_filter, Finset.Nat.mem_antidiagonalTuple] at hp
    obtain ⟨⟨hL1, hL2⟩, ⟨hsum, hpos⟩, hLpat⟩ := hp
    set c := p.1
    set L := p.2.1
    set t := p.2.2
    set rs := List.ofFn t
    have hrs_pos : ∀ r ∈ rs, 1 ≤ r := by
      intro r hr
      rw [List.mem_ofFn] at hr
      obtain ⟨i, rfl⟩ := hr
      exact hpos i
    have hlen_w : (decodeRuns c rs).length = n := by
      rw [decodeRuns_length, List.sum_ofFn, hsum]
    let w : Vector Bool n := Vector.ofFn (fun i : Fin n => (decodeRuns c rs)[i.val]'(by omega))
    have hw_list : w.toList = decodeRuns c rs := by
      simp only [w, Vector.toList_ofFn]
      apply List.ext_getElem (by simp [hlen_w])
      intro i hi1 hi2
      simp
    have hw_enc : encodeRuns w.toList = rs := by
      rw [hw_list]
      exact encodeRuns_decodeRuns c rs hrs_pos
    refine ⟨w, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, hw_enc]
      exact hLpat
    · have hwne : w.toList ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [Vector.length_toList] at this; simp at this; omega
      have hhead : w.toList.head hwne = c := by
        have h1 : w.toList.head? = some (w.toList.head hwne) := List.head?_eq_some_head hwne
        have h2 : w.toList.head? = some c := by
          rw [hw_list]
          cases hrs_eq : rs with
          | nil =>
            have : rs.length = 0 := by rw [hrs_eq]; rfl
            simp [rs] at this; omega
          | cons r0 rs0 =>
            exact decodeRuns_head (hrs_pos r0 (hrs_eq ▸ List.mem_cons_self))
        rw [h1] at h2
        exact Option.some.inj h2
      apply Prod.ext
      · exact hhead
      · apply Sigma.ext
        · simp [hw_enc, rs]
        · refine Function.hfunext (by simp [hw_enc, rs]) ?_
          intro i j hij
          have hval : i.val = j.val := by
            have := Fin.heq_ext_iff (by simp [hw_enc, rs]) |>.mp hij
            exact this
          apply heq_of_eq
          simp only [hw_enc, rs, List.getElem_ofFn]
          congr 1
          exact Fin.ext hval

-- Compute (loseTuples L n).card for odd L = 2k + 1 and even L = 2k!

lemma card_loseTuples_one (n : ℕ) :
    ((loseTuples 1 n).card : ℤ) = PowerSeries.coeff n PowerSeries.X := by
  cases n with
  | zero =>
    have h0 : (loseTuples 1 0).card = 0 := by
      unfold loseTuples
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t ht
      simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht
      have h0' : t 0 = 0 := by simpa using ht.1
      have h1' : 1 ≤ t 0 := ht.2 0
      omega
    simp [h0]
  | succ m =>
    cases m with
    | zero =>
      have h1 : loseTuples 1 1 = {fun _ => 1} := by
        ext t
        simp only [loseTuples, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple, mem_singleton]
        constructor
        · rintro ⟨⟨hsum, _⟩, _⟩
          funext i
          have : i = 0 := Fin.ext (by omega)
          subst this; simpa using hsum
        · rintro rfl
          refine ⟨⟨by simp, fun _ => le_rfl⟩, ?_⟩
          simp [pat, losingPat_singleton]
      rw [h1, card_singleton]
      simp
    | succ m' =>
      have h0 : (loseTuples 1 (m' + 2)).card = 0 := by
        unfold loseTuples
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t ht
        simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht
        have ht0 : t 0 = m' + 2 := by simpa using ht.1
        have hpat : pat (List.ofFn t) = [true] := by
          simp [pat, List.ofFn_succ, ht0]
        rw [hpat, losingPat_singleton]
        decide
      simp [h0, PowerSeries.coeff_X]

lemma card_loseTuples_odd (k n : ℕ) (hk : 1 ≤ k) :
    ((loseTuples (2 * k + 1) n).card : ℤ) =
      PowerSeries.coeff n (PowerSeries.X ^ k * Arun ^ (k + 1)) +
      ((k - 1 : ℕ) : ℤ) * PowerSeries.coeff n (Brun * PowerSeries.X ^ k * Arun ^ k) := by
  let valAt (t : Fin (2 * k + 1) → ℕ) (m : ℕ) : ℕ :=
    if h : m < 2 * k + 1 then t ⟨m, h⟩ else 0
  have valAt_eq : ∀ (t : Fin (2 * k + 1) → ℕ) (m : ℕ) (h : m < 2 * k + 1),
      valAt t m = t ⟨m, h⟩ := fun _ _ h => dif_pos h
  -- Partition loseTuples (2k + 1) n by least j in Icc 1 k such that t[j..j+k-1] = 1
  have hmem_iff : ∀ t ∈ posComp (2 * k + 1) n,
      LosingPat (pat (List.ofFn t)) ↔
        ∃ j ∈ Icc 1 k, ∀ r < k, valAt t (j + r) = 1 := by
    intro t ht
    have hpos := (mem_filter.mp ht).2
    unfold LosingPat
    have hlen : (pat (List.ofFn t)).length = 2 * k + 1 := by simp [pat]
    simp only [hlen, show 2 * k + 1 ≠ 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
      if_false, if_true, show (2 * k + 1) / 2 = k by omega, show k ≠ 0 by omega]
    constructor
    · rintro ⟨j, hj1, hjk, hall⟩
      refine ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, fun r hr => ?_⟩
      have h := hall r hr
      have hlt : j + r < 2 * k + 1 := by omega
      have hget : (pat (List.ofFn t))[j + r]! = decide (2 ≤ t ⟨j + r, hlt⟩) := by
        simp only [pat, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
          hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
      rw [hget, decide_eq_false_iff_not] at h
      rw [valAt_eq t (j + r) hlt]
      have h1 := hpos ⟨j + r, hlt⟩
      omega
    · rintro ⟨j, hj, hall⟩
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      refine ⟨j, hj1, hjk, fun r hr => ?_⟩
      have hlt : j + r < 2 * k + 1 := by omega
      have hget : (pat (List.ofFn t))[j + r]! = decide (2 ≤ t ⟨j + r, hlt⟩) := by
        simp only [pat, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
          hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
      have hv := hall r hr
      rw [valAt_eq t (j + r) hlt] at hv
      rw [hget, hv]
      rfl
  let isBlock (t : Fin (2 * k + 1) → ℕ) (j : ℕ) : Prop :=
    1 ≤ j ∧ j ≤ k ∧ ∀ r < k, valAt t (j + r) = 1
  let blockAt (j : ℕ) : Finset (Fin (2 * k + 1) → ℕ) :=
    (posComp (2 * k + 1) n).filter fun t =>
      (∀ r < k, valAt t (j + r) = 1) ∧
      (∀ j' < j, 1 ≤ j' → ¬ ∀ r < k, valAt t (j' + r) = 1)
  have hpart : loseTuples (2 * k + 1) n = (Icc 1 k).biUnion blockAt := by
    ext t
    simp only [loseTuples, mem_filter, mem_biUnion, mem_Icc, blockAt]
    constructor
    · rintro ⟨ht, hL⟩
      have hex : ∃ j, isBlock t j := by
        obtain ⟨j, hj, hall⟩ := (hmem_iff t ht).mp hL
        exact ⟨j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hall⟩
      classical
      set j0 := Nat.find hex
      have hj0 := Nat.find_spec hex
      refine ⟨j0, ⟨hj0.1, hj0.2.1⟩, ht, hj0.2.2, fun j' hj'lt hj'1 hbad => ?_⟩
      exact Nat.find_min hex hj'lt ⟨hj'1, by omega, hbad⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, ht, hall, _⟩
      exact ⟨ht, (hmem_iff t ht).mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, hall⟩⟩
  have hdisj : ((Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint blockAt := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [blockAt, mem_filter] at ht1 ht2
    simp only [mem_coe, mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht2.2.2 j1 hlt hj1.1 ht1.2.1
    · exact ht1.2.2 j2 hgt hj2.1 ht2.2.1
  rw [hpart, card_biUnion hdisj]
  -- Split j = 1 from j in Icc 2 k
  have hIcc_split : Icc 1 k = insert 1 (Icc 2 k) := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  rw [hIcc_split, sum_insert (by simp)]
  push_cast
  congr 1
  · -- j = 1: card (blockAt 1) = coeff n (X^k * Arun^(k+1))
    have hcoeff_X : PowerSeries.coeff n (PowerSeries.X ^ k * Arun ^ (k + 1)) =
        if k ≤ n then PowerSeries.coeff (n - k) (Arun ^ (k + 1)) else 0 := by
      rw [coeff_mul_eq]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, sum_eq_single k]
        · simp [PowerSeries.coeff_X_pow]
        · intro i _ hine; simp [PowerSeries.coeff_X_pow, hine]
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [if_neg hkn]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        simp [PowerSeries.coeff_X_pow, show i ≠ k by omega]
    rw [hcoeff_X]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, ← card_posComp_eq_coeff (k + 1) (n - k)]
      congr 1
      -- Bijection between blockAt 1 and posComp (k + 1) (n - k)
      -- Keep index 0 and indices k+1 .. 2k (dropping 1 .. k which are all 1)
      let proj (t : Fin (2 * k + 1) → ℕ) : Fin (k + 1) → ℕ := fun i =>
        if i.val = 0 then t ⟨0, by omega⟩ else t ⟨i.val + k, by omega⟩
      refine Finset.card_bij (fun t _ => proj t) ?_ ?_ ?_
      · intro t ht
        simp only [blockAt, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht ⊢
        obtain ⟨⟨hsum, hpos⟩, h1s, _⟩ := ht
        refine ⟨?_, fun i => ?_⟩
        · have htot : ∑ idx : Fin (2 * k + 1), t idx =
              (∑ i : Fin (k + 1), proj t i) + ∑ r : Fin k, t ⟨1 + r.val, by omega⟩ := by
            have heq : (Finset.univ : Finset (Fin (2 * k + 1))) =
                (Finset.univ.image (fun i : Fin (k + 1) =>
                  if hi : i.val = 0 then (⟨0, by omega⟩ : Fin (2 * k + 1)) else ⟨i.val + k, by omega⟩)) ∪
                (Finset.univ.image (fun r : Fin k => (⟨1 + r.val, by omega⟩ : Fin (2 * k + 1)))) := by
              ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
              by_cases h0 : idx.val = 0
              · left; exact ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, h0]⟩
              · by_cases hmid : idx.val ≤ k
                · right; exact ⟨⟨idx.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
                · left; refine ⟨⟨idx.val - k, by omega⟩, ?_⟩
                  have hne0 : idx.val - k ≠ 0 := by omega
                  simp [hne0, Fin.ext_iff]; omega
            rw [heq, sum_union]
            · rw [sum_image, sum_image]
              · congr 1
                refine sum_congr rfl fun i _ => ?_
                simp only [proj]; split_ifs <;> rfl
              · intro r1 _ r2 _ hr; exact Fin.ext (by simpa [Fin.ext_iff] using hr)
              · intro i1 _ i2 _ hi
                dsimp only at hi
                split_ifs at hi with h1 h2 h2
                · exact Fin.ext (by omega)
                · exfalso; have := congrArg Fin.val hi; simp at this; omega
                · exfalso; have := congrArg Fin.val hi; simp at this; omega
                · exact Fin.ext (by have := congrArg Fin.val hi; simp at this; omega)
            · rw [Finset.disjoint_left]
              intro idx h1 h2
              simp only [mem_image, mem_univ, true_and] at h1 h2
              obtain ⟨i, rfl⟩ := h1
              obtain ⟨r, hr⟩ := h2
              have := congrArg Fin.val hr
              split_ifs at this <;> (simp at this; try omega)
          have hones : ∑ r : Fin k, t ⟨1 + r.val, by omega⟩ = k := by
            have : ∀ r : Fin k, t ⟨1 + r.val, by omega⟩ = 1 := fun r => by
              have h := h1s r.val r.isLt
              rwa [valAt_eq t (1 + r.val) (by omega)] at h
            simp [this]
          omega
        · simp only [proj]; split_ifs <;> exact hpos _
      · intro t1 ht1 t2 ht2 hproj
        simp only [blockAt, mem_filter] at ht1 ht2
        funext idx
        by_cases h0 : idx.val = 0
        · have : idx = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]
          have := congrFun hproj ⟨0, by omega⟩
          simpa [proj] using this
        · by_cases hmid : idx.val ≤ k
          · have h1 := ht1.2.1 (idx.val - 1) (by omega)
            have h2 := ht2.2.1 (idx.val - 1) (by omega)
            rw [valAt_eq t1 (1 + (idx.val - 1)) (by omega)] at h1
            rw [valAt_eq t2 (1 + (idx.val - 1)) (by omega)] at h2
            have hidx : (⟨1 + (idx.val - 1), by omega⟩ : Fin (2 * k + 1)) = idx :=
              Fin.ext (by show 1 + (idx.val - 1) = idx.val; omega)
            rw [hidx] at h1 h2
            rw [h1, h2]
          · have := congrFun hproj ⟨idx.val - k, by omega⟩
            simp only [proj, show idx.val - k ≠ 0 by omega, if_false] at this
            have hidx : (⟨idx.val - k + k, by omega⟩ : Fin (2 * k + 1)) = idx :=
              Fin.ext (by show idx.val - k + k = idx.val; omega)
            rwa [hidx] at this
      · intro s hs
        simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hs
        let t : Fin (2 * k + 1) → ℕ := fun idx =>
          if idx.val = 0 then s ⟨0, by omega⟩
          else if idx.val ≤ k then 1
          else s ⟨idx.val - k, by omega⟩
        refine ⟨t, ?_, ?_⟩
        · simp only [blockAt, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · have htot : ∑ idx : Fin (2 * k + 1), t idx =
                (∑ i : Fin (k + 1), s i) + k := by
              have heq : (Finset.univ : Finset (Fin (2 * k + 1))) =
                  (Finset.univ.image (fun i : Fin (k + 1) =>
                    if hi : i.val = 0 then (⟨0, by omega⟩ : Fin (2 * k + 1)) else ⟨i.val + k, by omega⟩)) ∪
                  (Finset.univ.image (fun r : Fin k => (⟨1 + r.val, by omega⟩ : Fin (2 * k + 1)))) := by
                ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
                by_cases h0 : idx.val = 0
                · left; exact ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, h0]⟩
                · by_cases hmid : idx.val ≤ k
                  · right; exact ⟨⟨idx.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
                  · left; refine ⟨⟨idx.val - k, by omega⟩, ?_⟩
                    have hne0 : idx.val - k ≠ 0 := by omega
                    simp [hne0, Fin.ext_iff]; omega
              rw [heq, sum_union]
              · rw [sum_image, sum_image]
                · congr 1
                  · refine sum_congr rfl fun i _ => ?_
                    by_cases hi0 : i.val = 0
                    · simp only [hi0, ↓reduceDIte, t, if_true]; congr 1; exact Fin.ext hi0.symm
                    · simp only [hi0, ↓reduceDIte, t, show i.val + k ≠ 0 by omega,
                        show ¬ i.val + k ≤ k by omega, if_false, Nat.add_sub_cancel]
                  · have : ∀ r : Fin k, t ⟨1 + r.val, by omega⟩ = 1 := fun r => by
                      simp only [t, show 1 + r.val ≠ 0 by omega, show 1 + r.val ≤ k by omega,
                        if_false, if_true]
                    simp [this]
                · intro r1 _ r2 _ hr; exact Fin.ext (by simpa [Fin.ext_iff] using hr)
                · intro i1 _ i2 _ hi
                  dsimp only at hi
                  split_ifs at hi with h1 h2 h2
                  · exact Fin.ext (by omega)
                  · exfalso; have := congrArg Fin.val hi; simp at this; omega
                  · exfalso; have := congrArg Fin.val hi; simp at this; omega
                  · exact Fin.ext (by have := congrArg Fin.val hi; simp at this; omega)
              · rw [Finset.disjoint_left]
                intro idx h1 h2
                simp only [mem_image, mem_univ, true_and] at h1 h2
                obtain ⟨i, rfl⟩ := h1
                obtain ⟨r, hr⟩ := h2
                have := congrArg Fin.val hr
                split_ifs at this <;> (simp at this; try omega)
            rw [htot, hs.1]; omega
          · intro idx; simp only [t]; split_ifs <;> first | exact le_rfl | exact hs.2 _
          · intro r hr
            rw [valAt_eq t (1 + r) (by omega)]
            simp only [t, show 1 + r ≠ 0 by omega, show 1 + r ≤ k by omega,
              if_false, if_true]
          · intro j' hj'1 hj'2; omega
        · funext i
          by_cases hi0 : i.val = 0
          · simp only [proj, hi0, if_true, t]; congr 1; exact Fin.ext hi0.symm
          · simp only [proj, hi0, if_false, t, show i.val + k ≠ 0 by omega,
              show ¬ i.val + k ≤ k by omega, Nat.add_sub_cancel]
    · rw [if_neg hkn]
      have h0 : (blockAt 1).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t ht
        have hsum := (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1)
        have hpos := (mem_filter.mp ht).2
        have hge : 2 * k + 1 ≤ ∑ i : Fin (2 * k + 1), t i := by
          calc 2 * k + 1 = ∑ _i : Fin (2 * k + 1), 1 := by simp
            _ ≤ ∑ i : Fin (2 * k + 1), t i := Finset.sum_le_sum fun i _ => hpos i
        omega
      simp [h0]
  · -- j in Icc 2 k: each blockAt j has card = coeff n (Brun * X^k * Arun^k)
    have hcoeff_each : ∀ j ∈ Icc 2 k,
        ((blockAt j).card : ℤ) = PowerSeries.coeff n (Brun * PowerSeries.X ^ k * Arun ^ k) := by
      intro j hj
      obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
      have hrearr : Brun * PowerSeries.X ^ k * Arun ^ k =
          PowerSeries.X ^ k * (Brun * Arun ^ k) := by ring
      rw [hrearr]
      have hcoeff_X : PowerSeries.coeff n (PowerSeries.X ^ k * (Brun * Arun ^ k)) =
          if k ≤ n then PowerSeries.coeff (n - k) (Brun * Arun ^ k) else 0 := by
        rw [coeff_mul_eq]
        by_cases hkn : k ≤ n
        · rw [if_pos hkn, sum_eq_single k]
          · simp [PowerSeries.coeff_X_pow]
          · intro i _ hine; simp [PowerSeries.coeff_X_pow, hine]
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
        · rw [if_neg hkn]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          simp [PowerSeries.coeff_X_pow, show i ≠ k by omega]
      rw [hcoeff_X]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, ← card_posComp2_eq_coeff k (n - k)]
        congr 1
        -- Key equivalence: for j >= 2 and t[j..j+k-1] = 1,
        -- no earlier j' < j (j' >= 1) has t[j'..j'+k-1] = 1 <=> 2 <= t[j-1]!
        -- (Because if t[j-1] = 1, then j' = j - 1 >= 1 HAS t[j-1..j+k-2] = 1!
        --  Conversely, if t[j-1] >= 2, then ANY j' in [1..j-1] has j' <= j-1 < j' + k (since j <= k), so j-1 is in [j'..j'+k-1]!)
        have hblock_char : ∀ t ∈ posComp (2 * k + 1) n,
            ((∀ r < k, valAt t (j + r) = 1) ∧
              ∀ j' < j, 1 ≤ j' → ¬ ∀ r < k, valAt t (j' + r) = 1) ↔
            ((∀ r < k, valAt t (j + r) = 1) ∧ 2 ≤ t ⟨j - 1, by omega⟩) := by
          intro t ht
          have hpos := (mem_filter.mp ht).2
          constructor
          · rintro ⟨h1s, hno⟩
            refine ⟨h1s, ?_⟩
            by_contra hlt2
            have h1 : t ⟨j - 1, by omega⟩ = 1 := by have := hpos ⟨j - 1, by omega⟩; omega
            apply hno (j - 1) (by omega) (by omega)
            intro r hr
            rw [valAt_eq t (j - 1 + r) (by omega)]
            cases r with
            | zero => simpa using h1
            | succ r' =>
              have hidx : (⟨j - 1 + (r' + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨j + r', by omega⟩ :=
                Fin.ext (by show j - 1 + (r' + 1) = j + r'; omega)
              rw [hidx]
              have h := h1s r' (by omega)
              rwa [valAt_eq t (j + r') (by omega)] at h
          · rintro ⟨h1s, hge2⟩
            refine ⟨h1s, fun j' hj'lt hj'1 hall => ?_⟩
            have h := hall (j - 1 - j') (by omega)
            rw [valAt_eq t (j' + (j - 1 - j')) (by omega)] at h
            have hidx : (⟨j' + (j - 1 - j'), by omega⟩ : Fin (2 * k + 1)) = ⟨j - 1, by omega⟩ :=
              Fin.ext (by show j' + (j - 1 - j') = j - 1; omega)
            rw [hidx] at h
            omega
        -- Bijection between blockAt j and posComp2 k (n - k):
        -- s 0 = t (j - 1), and for i in 1..j-1: s i = t (i - 1); for i in j..k: s i = t (i + k)
        let idxMap (i : Fin (k + 1)) : Fin (2 * k + 1) :=
          if i.val = 0 then ⟨j - 1, by omega⟩
          else if i.val < j then ⟨i.val - 1, by omega⟩
          else ⟨i.val + k, by omega⟩
        refine Finset.card_bij (fun t _ => fun i : Fin (k + 1) => t (idxMap i)) ?_ ?_ ?_
        · intro t ht
          simp only [blockAt, mem_filter] at ht
          obtain ⟨ht_pos, hcond⟩ := ht
          obtain ⟨h1s, hge2⟩ := (hblock_char t ht_pos).mp hcond
          simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht_pos
          simp only [posComp2, mem_filter, Finset.Nat.mem_antidiagonalTuple]
          refine ⟨?_, ?_, fun i => ht_pos.2 (idxMap i)⟩
          · have htot : ∑ idx : Fin (2 * k + 1), t idx =
                (∑ i : Fin (k + 1), t (idxMap i)) + ∑ r : Fin k, t ⟨j + r.val, by omega⟩ := by
              have heq : (Finset.univ : Finset (Fin (2 * k + 1))) =
                  (Finset.univ.image idxMap) ∪
                  (Finset.univ.image fun r : Fin k => (⟨j + r.val, by omega⟩ : Fin (2 * k + 1))) := by
                ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
                by_cases h1 : idx.val < j - 1
                · left; refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
                  apply Fin.ext
                  simp only [idxMap, show idx.val + 1 ≠ 0 by omega, show idx.val + 1 < j by omega,
                    if_false, if_true]
                  omega
                · by_cases h2 : idx.val = j - 1
                  · left; refine ⟨⟨0, by omega⟩, ?_⟩
                    apply Fin.ext
                    simp only [idxMap, if_true]
                    omega
                  · by_cases h3 : idx.val < j + k
                    · right; exact ⟨⟨idx.val - j, by omega⟩, Fin.ext (by show j + (idx.val - j) = idx.val; omega)⟩
                    · left; refine ⟨⟨idx.val - k, by omega⟩, ?_⟩
                      apply Fin.ext
                      simp only [idxMap, show idx.val - k ≠ 0 by omega, show ¬ idx.val - k < j by omega,
                        if_false]
                      omega
              rw [heq, sum_union]
              · rw [sum_image, sum_image]
                · intro r1 _ r2 _ hr; exact Fin.ext (by simpa [Fin.ext_iff] using hr)
                · intro i1 _ i2 _ hi
                  simp only [idxMap] at hi
                  split_ifs at hi <;> (have := congrArg Fin.val hi; simp at this; exact Fin.ext (by omega))
              · rw [Finset.disjoint_left]
                intro idx h1 h2
                simp only [mem_image, mem_univ, true_and] at h1 h2
                obtain ⟨i, rfl⟩ := h1; obtain ⟨r, hr⟩ := h2
                have := congrArg Fin.val hr
                simp only [idxMap] at this
                split_ifs at this <;> (simp at this; omega)
            have hones : ∑ r : Fin k, t ⟨j + r.val, by omega⟩ = k := by
              have : ∀ r : Fin k, t ⟨j + r.val, by omega⟩ = 1 := fun r => by
                have h := h1s r.val r.isLt
                rwa [valAt_eq t (j + r.val) (by omega)] at h
              simp [this]
            omega
          · simpa [idxMap] using hge2
        · intro t1 ht1 t2 ht2 hproj
          simp only [blockAt, mem_filter] at ht1 ht2
          funext idx
          by_cases h1 : idx.val < j - 1
          · have := congrFun hproj ⟨idx.val + 1, by omega⟩
            simp only [idxMap, show idx.val + 1 ≠ 0 by omega, show idx.val + 1 < j by omega,
              if_false, if_true, Nat.add_sub_cancel] at this
            have hidx : (⟨idx.val, by omega⟩ : Fin (2 * k + 1)) = idx := Fin.ext rfl
            rwa [hidx] at this
          · by_cases h2 : idx.val = j - 1
            · have := congrFun hproj ⟨0, by omega⟩
              simp only [idxMap, if_true] at this
              have hidx : (⟨j - 1, by omega⟩ : Fin (2 * k + 1)) = idx := Fin.ext (by show j - 1 = idx.val; omega)
              rwa [hidx] at this
            · by_cases h3 : idx.val < j + k
              · have ha := ht1.2.1 (idx.val - j) (by omega)
                have hb := ht2.2.1 (idx.val - j) (by omega)
                rw [valAt_eq t1 (j + (idx.val - j)) (by omega)] at ha
                rw [valAt_eq t2 (j + (idx.val - j)) (by omega)] at hb
                have hidx : (⟨j + (idx.val - j), by omega⟩ : Fin (2 * k + 1)) = idx :=
                  Fin.ext (by show j + (idx.val - j) = idx.val; omega)
                rw [hidx] at ha hb
                rw [ha, hb]
              · have := congrFun hproj ⟨idx.val - k, by omega⟩
                simp only [idxMap, show idx.val - k ≠ 0 by omega, show ¬ idx.val - k < j by omega,
                  if_false] at this
                have hidx : (⟨idx.val - k + k, by omega⟩ : Fin (2 * k + 1)) = idx :=
                  Fin.ext (by show idx.val - k + k = idx.val; omega)
                rwa [hidx] at this
        · intro s hs
          simp only [posComp2, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hs
          let t : Fin (2 * k + 1) → ℕ := fun idx =>
            if h1 : idx.val < j - 1 then s ⟨idx.val + 1, by omega⟩
            else if h2 : idx.val = j - 1 then s ⟨0, by omega⟩
            else if h3 : idx.val < j + k then 1
            else s ⟨idx.val - k, by omega⟩
          have ht_pos : t ∈ posComp (2 * k + 1) n := by
            simp only [posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple]
            refine ⟨?_, fun idx => by simp only [t]; split_ifs <;> first | exact le_rfl | exact hs.2.2 _⟩
            have htot : ∑ idx : Fin (2 * k + 1), t idx = (∑ i : Fin (k + 1), s i) + k := by
              have heq : (Finset.univ : Finset (Fin (2 * k + 1))) =
                  (Finset.univ.image idxMap) ∪
                  (Finset.univ.image fun r : Fin k => (⟨j + r.val, by omega⟩ : Fin (2 * k + 1))) := by
                ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
                by_cases h1 : idx.val < j - 1
                · left; refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
                  apply Fin.ext
                  simp only [idxMap, show idx.val + 1 ≠ 0 by omega, show idx.val + 1 < j by omega,
                    if_false, if_true]
                  omega
                · by_cases h2 : idx.val = j - 1
                  · left; refine ⟨⟨0, by omega⟩, ?_⟩
                    apply Fin.ext
                    simp only [idxMap, if_true]
                    omega
                  · by_cases h3 : idx.val < j + k
                    · right; exact ⟨⟨idx.val - j, by omega⟩, Fin.ext (by show j + (idx.val - j) = idx.val; omega)⟩
                    · left; refine ⟨⟨idx.val - k, by omega⟩, ?_⟩
                      apply Fin.ext
                      simp only [idxMap, show idx.val - k ≠ 0 by omega, show ¬ idx.val - k < j by omega,
                        if_false]
                      omega
              rw [heq, sum_union]
              · rw [sum_image, sum_image]
                · congr 1
                  · refine sum_congr rfl fun i _ => ?_
                    simp only [idxMap, t]
                    by_cases h0 : i.val = 0
                    · simp [h0]; congr 1; exact Fin.ext h0.symm
                    · by_cases hij : i.val < j
                      · simp only [h0, hij, if_false, if_true, show i.val - 1 < j - 1 by omega, ↓reduceDIte]
                        congr 1; exact Fin.ext (by show i.val - 1 + 1 = i.val; omega)
                      · simp only [h0, hij, if_false, show ¬ i.val + k < j - 1 by omega,
                          show i.val + k ≠ j - 1 by omega, show ¬ i.val + k < j + k by omega,
                          ↓reduceDIte, Nat.add_sub_cancel]
                  · have : ∀ r : Fin k, t ⟨j + r.val, by omega⟩ = 1 := fun r => by
                      simp only [t, show ¬ j + r.val < j - 1 by omega, show j + r.val ≠ j - 1 by omega,
                        show j + r.val < j + k by omega, ↓reduceDIte]
                    simp [this]
                · intro r1 _ r2 _ hr; exact Fin.ext (by simpa [Fin.ext_iff] using hr)
                · intro i1 _ i2 _ hi
                  simp only [idxMap] at hi
                  split_ifs at hi <;> (have := congrArg Fin.val hi; simp at this; exact Fin.ext (by omega))
              · rw [Finset.disjoint_left]
                intro idx h1 h2
                simp only [mem_image, mem_univ, true_and] at h1 h2
                obtain ⟨i, rfl⟩ := h1; obtain ⟨r, hr⟩ := h2
                have := congrArg Fin.val hr
                simp only [idxMap] at this
                split_ifs at this <;> (simp at this; omega)
            rw [htot, hs.1]; omega
          refine ⟨t, ?_, ?_⟩
          · simp only [blockAt, mem_filter]
            refine ⟨ht_pos, (hblock_char t ht_pos).mpr ⟨?_, ?_⟩⟩
            · intro r hr
              rw [valAt_eq t (j + r) (by omega)]
              simp only [t, show ¬ j + r < j - 1 by omega, show j + r ≠ j - 1 by omega,
                show j + r < j + k by omega, ↓reduceDIte]
            · simp only [t, show ¬ j - 1 < j - 1 by omega, ↓reduceDIte]
              exact hs.2.1
          · funext i
            simp only [idxMap, t]
            by_cases h0 : i.val = 0
            · simp [h0]; congr 1; exact Fin.ext h0.symm
            · by_cases hij : i.val < j
              · simp only [h0, hij, if_false, if_true, show i.val - 1 < j - 1 by omega, ↓reduceDIte]
                congr 1; exact Fin.ext (by show i.val - 1 + 1 = i.val; omega)
              · simp only [h0, hij, if_false, show ¬ i.val + k < j - 1 by omega,
                  show i.val + k ≠ j - 1 by omega, show ¬ i.val + k < j + k by omega,
                  ↓reduceDIte, Nat.add_sub_cancel]
      · rw [if_neg hkn]
        have h0 : (blockAt j).card = 0 := by
          dsimp only [blockAt]
          rw [card_eq_zero, filter_eq_empty_iff]
          intro t ht
          have hsum := (Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1)
          have hpos := (mem_filter.mp ht).2
          have hge : 2 * k + 1 ≤ ∑ i : Fin (2 * k + 1), t i := by
            calc 2 * k + 1 = ∑ _i : Fin (2 * k + 1), 1 := by simp
              _ ≤ ∑ i : Fin (2 * k + 1), t i := Finset.sum_le_sum fun i _ => hpos i
          omega
        simp [h0]
    rw [sum_congr rfl hcoeff_each, sum_const, nsmul_eq_mul, Nat.card_Icc, show k + 1 - 2 = k - 1 by omega]

lemma card_loseTuples_even (k n : ℕ) (hk : 1 ≤ k) :
    ((loseTuples (2 * k) n).card : ℤ) =
      PowerSeries.coeff n (PowerSeries.X ^ (2 * k)) +
      ((2 * k : ℕ) : ℤ) * PowerSeries.coeff n (Brun * PowerSeries.X ^ k * Arun ^ (k - 1)) := by
  have hmem_iff : ∀ t ∈ posComp (2 * k) n,
      LosingPat (pat (List.ofFn t)) ↔
        ∃ j < 2 * k, ∀ r < k, t ⟨(j + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1 := by
    intro t ht
    have hpos := (mem_filter.mp ht).2
    unfold LosingPat
    have hlen : (pat (List.ofFn t)).length = 2 * k := by simp [pat]
    simp only [hlen, show 2 * k ≠ 0 by omega, show 2 * k % 2 ≠ 1 by omega,
      if_false, show 2 * k / 2 = k by omega]
    constructor
    · rintro ⟨j, hjlt, hall⟩
      refine ⟨j, hjlt, fun r hr => ?_⟩
      have h := hall r hr
      have hget : (pat (List.ofFn t))[(j + r) % (2 * k)]! =
          decide (2 ≤ t ⟨(j + r) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
        simp [pat, Nat.mod_lt _ (by omega : 0 < 2 * k)]
      rw [hget, decide_eq_false_iff_not] at h
      have h1 := hpos ⟨(j + r) % (2 * k), Nat.mod_lt _ (by omega)⟩
      omega
    · rintro ⟨j, hjlt, hall⟩
      refine ⟨j, hjlt, fun r hr => ?_⟩
      have hget : (pat (List.ofFn t))[(j + r) % (2 * k)]! =
          decide (2 ≤ t ⟨(j + r) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
        simp [pat, Nat.mod_lt _ (by omega : 0 < 2 * k)]
      rw [hget, hall r hr]
      rfl
  set allOne : Finset (Fin (2 * k) → ℕ) := (posComp (2 * k) n).filter fun t => ∀ i, t i = 1
  let blockAt (j : ℕ) : Finset (Fin (2 * k) → ℕ) :=
    (posComp (2 * k) n).filter fun t =>
      2 ≤ t ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ ∧
      ∀ r < k, t ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1
  -- Every non-allOne losing tuple has a UNIQUE j < 2k with t[j] >= 2 and t[j+1..j+k] = 1!
  have hpart : loseTuples (2 * k) n = allOne ∪ (range (2 * k)).biUnion blockAt := by
    ext t
    simp only [loseTuples, allOne, blockAt, mem_union, mem_biUnion, mem_range, mem_filter]
    constructor
    · rintro ⟨ht, hL⟩
      by_cases hall1 : ∀ i, t i = 1
      · exact Or.inl ⟨ht, hall1⟩
      · right
        obtain ⟨j0, hj0lt, h1s⟩ := (hmem_iff t ht).mp hL
        have hpos := (mem_filter.mp ht).2
        -- Walk backward cyclically from j0 until hitting an entry >= 2!
        have hex_ge2 : ∃ s < 2 * k, 2 ≤ t ⟨(j0 + 2 * k - 1 - s) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
          push Not at hall1
          obtain ⟨i, hi⟩ := hall1
          have hi2 : 2 ≤ t i := by have := hpos i; omega
          set s := (j0 + 2 * k - 1 - i.val) % (2 * k)
          refine ⟨s, Nat.mod_lt _ (by omega), ?_⟩
          have hidx : (⟨(j0 + 2 * k - 1 - s) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i := by
            apply Fin.ext
            show (j0 + 2 * k - 1 - s) % (2 * k) = i.val
            by_cases hle : i.val ≤ j0 + 2 * k - 1
            · by_cases hlt : j0 + 2 * k - 1 - i.val < 2 * k
              · have hs : s = j0 + 2 * k - 1 - i.val := Nat.mod_eq_of_lt hlt
                rw [hs, show j0 + 2 * k - 1 - (j0 + 2 * k - 1 - i.val) = i.val by omega,
                  Nat.mod_eq_of_lt i.isLt]
              · have hs : s = j0 - 1 - i.val := by
                  show (j0 + 2 * k - 1 - i.val) % (2 * k) = _
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                rw [hs, show j0 + 2 * k - 1 - (j0 - 1 - i.val) = 2 * k + i.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
            · omega
          rwa [hidx]
        classical
        set s0 := Nat.find hex_ge2
        obtain ⟨hs0lt, hs0ge2⟩ := Nat.find_spec hex_ge2
        set j := (j0 + 2 * k - 1 - s0) % (2 * k)
        refine ⟨j, Nat.mod_lt _ (by omega), ht, ?_, fun r hr => ?_⟩
        · simpa [j, Nat.mod_mod] using hs0ge2
        · -- Position (j + 1 + r) % 2k is either in the walked-back 1s (if r < s0) or in the original [j0 .. j0 + k - 1] (if r >= s0)!
          by_cases hrs : r < s0
          · have hlt := Nat.find_min hex_ge2 (show s0 - 1 - r < s0 by omega)
            push Not at hlt
            have h1 := hlt (by omega)
            have hmod : (j + 1 + r) % (2 * k) = (j0 + 2 * k - 1 - (s0 - 1 - r)) % (2 * k) := by
              simp only [j]
              rw [show (j0 + 2 * k - 1 - s0) % (2 * k) + 1 + r =
                (j0 + 2 * k - 1 - s0) % (2 * k) + (1 + r) by omega,
                Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            have hpos' := hpos ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
                ⟨(j0 + 2 * k - 1 - (s0 - 1 - r)) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext hmod
            rw [heq] at hpos' ⊢
            omega
          · have hmod : (j + 1 + r) % (2 * k) = (j0 + (r - s0)) % (2 * k) := by
              simp only [j]
              rw [show (j0 + 2 * k - 1 - s0) % (2 * k) + 1 + r =
                (j0 + 2 * k - 1 - s0) % (2 * k) + (1 + r) by omega,
                Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : j0 + 2 * k - 1 - s0 + (1 + r) = 2 * k + (j0 + (r - s0)) := by omega
              rw [this, Nat.add_mod_left]
            have heq : (⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
                ⟨(j0 + (r - s0)) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            rw [heq]
            exact h1s (r - s0) (by omega)
    · rintro (⟨ht, hall1⟩ | ⟨j, hjlt, ht, _, h1s⟩)
      · exact ⟨ht, (hmem_iff t ht).mpr ⟨0, by omega, fun r _ => hall1 _⟩⟩
      · refine ⟨ht, (hmem_iff t ht).mpr ⟨(j + 1) % (2 * k), Nat.mod_lt _ (by omega), fun r hr => ?_⟩⟩
        have hmod : ((j + 1) % (2 * k) + r) % (2 * k) = (j + 1 + r) % (2 * k) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : (⟨((j + 1) % (2 * k) + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [heq]
        exact h1s r hr
  have hdisj_all : Disjoint allOne ((range (2 * k)).biUnion blockAt) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [allOne, mem_filter] at ht1
    simp only [mem_biUnion, mem_range, blockAt, mem_filter] at ht2
    obtain ⟨j, _, _, hge2, _⟩ := ht2
    have := ht1.2 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩
    omega
  have hdisj_j : ((range (2 * k) : Finset ℕ) : Set ℕ).PairwiseDisjoint blockAt := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [mem_coe, mem_range] at hj1 hj2
    simp only [blockAt, mem_filter] at ht1 ht2
    -- Distance from j1 to j2 mod 2k is in {1..2k-1}; either (j2 - j1) mod 2k <= k or (j1 - j2) mod 2k <= k!
    set d := (j2 + 2 * k - j1) % (2 * k)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      by_cases hle : j1 ≤ j2
      · have : d = j2 - j1 := by
          show (j2 + 2 * k - j1) % (2 * k) = _
          rw [show j2 + 2 * k - j1 = 2 * k + (j2 - j1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have : d = j2 + 2 * k - j1 := Nat.mod_eq_of_lt (by omega)
        omega
    have hd_lt : d < 2 * k := Nat.mod_lt _ (by omega)
    by_cases hdk : d ≤ k
    · -- j2 is in [j1 + 1 .. j1 + k] mod 2k, contradicting t[j2] >= 2!
      have h1 := ht1.2.2 (d - 1) (by omega)
      have hmod : (j1 + 1 + (d - 1)) % (2 * k) = j2 % (2 * k) := by
        have hstep : (j1 + d) % (2 * k) = j2 % (2 * k) := by
          by_cases hle : j1 ≤ j2
          · have hdval : d = j2 - j1 := by
              show (j2 + 2 * k - j1) % (2 * k) = _
              rw [show j2 + 2 * k - j1 = 2 * k + (j2 - j1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            rw [hdval, Nat.add_sub_of_le hle]
          · have hdval : d = j2 + 2 * k - j1 := Nat.mod_eq_of_lt (by omega)
            rw [hdval, show j1 + (j2 + 2 * k - j1) = 2 * k + j2 by omega, Nat.add_mod_left]
        rwa [show j1 + 1 + (d - 1) = j1 + d by omega]
      have heq : (⟨(j1 + 1 + (d - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨j2 % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [heq] at h1
      have h2 := ht2.2.1
      omega
    · -- j1 is in [j2 + 1 .. j2 + k] mod 2k!
      have h1 := ht2.2.2 (2 * k - d - 1) (by omega)
      have hmod : (j2 + 1 + (2 * k - d - 1)) % (2 * k) = j1 % (2 * k) := by
        have hstep : (j1 + d) % (2 * k) = j2 % (2 * k) := by
          by_cases hle : j1 ≤ j2
          · have hdval : d = j2 - j1 := by
              show (j2 + 2 * k - j1) % (2 * k) = _
              rw [show j2 + 2 * k - j1 = 2 * k + (j2 - j1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            rw [hdval, Nat.add_sub_of_le hle]
          · have hdval : d = j2 + 2 * k - j1 := Nat.mod_eq_of_lt (by omega)
            rw [hdval, show j1 + (j2 + 2 * k - j1) = 2 * k + j2 by omega, Nat.add_mod_left]
        rw [show j2 + 1 + (2 * k - d - 1) = j2 + (2 * k - d) by omega]
        have hstep' : (j1 + d) % (2 * k) = j2 := by
          rw [hstep, Nat.mod_eq_of_lt hj2]
        rw [mod_add_congr hstep',
          show j1 + d + (2 * k - d) = 2 * k + j1 by omega, Nat.add_mod_left]
      have heq : (⟨(j2 + 1 + (2 * k - d - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨j1 % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [heq] at h1
      have h2 := ht1.2.1
      omega
  rw [hpart, card_union_of_disjoint hdisj_all, card_biUnion hdisj_j]
  push_cast
  congr 1
  · -- allOne.card = coeff n (X^(2k))
    rw [PowerSeries.coeff_X_pow]
    by_cases hne : n = 2 * k
    · subst hne
      rw [if_pos rfl]
      have h1 : allOne = {fun _ => 1} := by
        ext t
        simp only [allOne, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple, mem_singleton]
        constructor
        · rintro ⟨_, hall⟩; funext i; exact hall i
        · rintro rfl; exact ⟨⟨by simp, fun _ => le_rfl⟩, fun _ => rfl⟩
      rw [h1, card_singleton]; simp
    · rw [if_neg hne]
      have h0 : allOne.card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t ht hall
        have hsum := Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1
        have : ∑ i : Fin (2 * k), t i = 2 * k := by simp [hall]
        omega
      simp [h0]
  · -- Each blockAt j has card = coeff n (Brun * X^k * Arun^(k-1))
    have hcard_each : ∀ j ∈ range (2 * k),
        ((blockAt j).card : ℤ) = PowerSeries.coeff n (Brun * PowerSeries.X ^ k * Arun ^ (k - 1)) := by
      intro j hj
      have hjlt : j < 2 * k := mem_range.mp hj
      have hrearr : Brun * PowerSeries.X ^ k * Arun ^ (k - 1) =
          PowerSeries.X ^ k * (Brun * Arun ^ (k - 1)) := by ring
      rw [hrearr]
      have hcoeff_X : PowerSeries.coeff n (PowerSeries.X ^ k * (Brun * Arun ^ (k - 1))) =
          if k ≤ n then PowerSeries.coeff (n - k) (Brun * Arun ^ (k - 1)) else 0 := by
        rw [coeff_mul_eq]
        by_cases hkn : k ≤ n
        · rw [if_pos hkn, sum_eq_single k]
          · simp [PowerSeries.coeff_X_pow]
          · intro i _ hine; simp [PowerSeries.coeff_X_pow, hine]
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
        · rw [if_neg hkn]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          simp [PowerSeries.coeff_X_pow, show i ≠ k by omega]
      rw [hcoeff_X]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, ← card_posComp2_eq_coeff (k - 1) (n - k)]
        congr 1
        -- Bijection: s 0 = t j, and s (r + 1) = t ((j + k + 1 + r) % 2k) for r < k - 1!
        let idxMap (i : Fin ((k - 1) + 1)) : Fin (2 * k) :=
          if i.val = 0 then ⟨j, hjlt⟩
          else ⟨(j + k + i.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
        refine Finset.card_bij (fun t _ => fun i : Fin ((k - 1) + 1) => t (idxMap i)) ?_ ?_ ?_
        · intro t ht
          simp only [blockAt, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht
          obtain ⟨⟨hsum, hpos⟩, hge2, h1s⟩ := ht
          simp only [posComp2, mem_filter, Finset.Nat.mem_antidiagonalTuple]
          refine ⟨?_, ?_, fun i => hpos (idxMap i)⟩
          · have htot : ∑ idx : Fin (2 * k), t idx =
                (∑ i : Fin ((k - 1) + 1), t (idxMap i)) +
                ∑ r : Fin k, t ⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
              have heq : (Finset.univ : Finset (Fin (2 * k))) =
                  (Finset.univ.image idxMap) ∪
                  (Finset.univ.image fun r : Fin k =>
                    (⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k))) := by
                ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
                set d := (idx.val + 2 * k - j) % (2 * k)
                have hjd : (j + d) % (2 * k) = idx.val := by
                  by_cases hle : j ≤ idx.val
                  · have hdval : d = idx.val - j := by
                      show (idx.val + 2 * k - j) % (2 * k) = _
                      rw [show idx.val + 2 * k - j = 2 * k + (idx.val - j) by omega,
                        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hdval, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt idx.isLt]
                  · have hdval : d = idx.val + 2 * k - j := Nat.mod_eq_of_lt (by omega)
                    rw [hdval, show j + (idx.val + 2 * k - j) = 2 * k + idx.val by omega,
                      Nat.add_mod_left, Nat.mod_eq_of_lt idx.isLt]
                by_cases hd0 : d = 0
                · left; refine ⟨⟨0, by omega⟩, ?_⟩
                  apply Fin.ext; simp only [idxMap, if_true]
                  rw [← hjd, hd0, add_zero, Nat.mod_eq_of_lt hjlt]
                · by_cases hdk : d ≤ k
                  · right; refine ⟨⟨d - 1, by omega⟩, Fin.ext ?_⟩
                    show (j + 1 + (d - 1)) % (2 * k) = idx.val
                    rwa [show j + 1 + (d - 1) = j + d by omega]
                  · left; have hdlt : d < 2 * k := Nat.mod_lt _ (by omega)
                    refine ⟨⟨d - k, by omega⟩, Fin.ext ?_⟩
                    simp only [idxMap, show d - k ≠ 0 by omega, if_false]
                    show (j + k + (d - k)) % (2 * k) = idx.val
                    rwa [show j + k + (d - k) = j + d by omega]
              rw [heq, sum_union]
              · rw [sum_image, sum_image]
                · intro r1 _ r2 _ hr
                  have h1 : (j + 1 + r1.val) % (2 * k) = (j + 1 + r2.val) % (2 * k) :=
                    congrArg Fin.val hr
                  apply Fin.ext
                  by_cases ha : j + 1 + r1.val < 2 * k <;> by_cases hb : j + 1 + r2.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at h1; omega
                  · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at h1; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
                · intro i1 _ i2 _ hi
                  have hval := congrArg Fin.val hi
                  simp only [idxMap] at hval
                  split_ifs at hval with h1 h2 h2
                  · exact Fin.ext (by omega)
                  · exfalso
                    dsimp only at hval
                    by_cases hlt : j + k + i2.val < 2 * k
                    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · exfalso
                    dsimp only at hval
                    by_cases hlt : j + k + i1.val < 2 * k
                    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · apply Fin.ext
                    dsimp only at hval
                    by_cases ha : j + k + i1.val < 2 * k <;> by_cases hb : j + k + i2.val < 2 * k
                    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
                    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hval; omega
                    · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
              · rw [Finset.disjoint_left]
                intro idx h1 h2
                simp only [mem_image, mem_univ, true_and] at h1 h2
                obtain ⟨i, rfl⟩ := h1; obtain ⟨r, hr⟩ := h2
                have hval := congrArg Fin.val hr
                simp only [idxMap] at hval
                split_ifs at hval with hi0
                · dsimp only at hval
                  by_cases ha : j + 1 + r.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha] at hval; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                · dsimp only at hval
                  by_cases ha : j + 1 + r.val < 2 * k <;> by_cases hb : j + k + i.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
            have hones : ∑ r : Fin k, t ⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ = k := by
              have : ∀ r : Fin k, t ⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1 :=
                fun r => h1s r.val r.isLt
              simp [this]
            omega
          · simp only [idxMap, Fin.val_zero, if_true]
            have hjeq : (⟨j, hjlt⟩ : Fin (2 * k)) = ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hjlt).symm
            rwa [hjeq]
        · intro t1 ht1 t2 ht2 hproj
          simp only [blockAt, mem_filter] at ht1 ht2
          funext idx
          set d := (idx.val + 2 * k - j) % (2 * k)
          have hjd : (j + d) % (2 * k) = idx.val := by
            by_cases hle : j ≤ idx.val
            · have hdval : d = idx.val - j := by
                show (idx.val + 2 * k - j) % (2 * k) = _
                rw [show idx.val + 2 * k - j = 2 * k + (idx.val - j) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hdval, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt idx.isLt]
            · have hdval : d = idx.val + 2 * k - j := Nat.mod_eq_of_lt (by omega)
              rw [hdval, show j + (idx.val + 2 * k - j) = 2 * k + idx.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt idx.isLt]
          by_cases hd0 : d = 0
          · have hidx : (⟨j, hjlt⟩ : Fin (2 * k)) = idx := by
              apply Fin.ext; rw [← hjd, hd0, add_zero, Nat.mod_eq_of_lt hjlt]
            have := congrFun hproj ⟨0, by omega⟩
            simpa [idxMap, hidx] using this
          · by_cases hdk : d ≤ k
            · have ha := ht1.2.2 (d - 1) (by omega)
              have hb := ht2.2.2 (d - 1) (by omega)
              have hidx : (⟨(j + 1 + (d - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = idx := by
                apply Fin.ext; show (j + 1 + (d - 1)) % (2 * k) = idx.val
                rwa [show j + 1 + (d - 1) = j + d by omega]
              rw [hidx] at ha hb
              rw [ha, hb]
            · have hdlt : d < 2 * k := Nat.mod_lt _ (by omega)
              have := congrFun hproj ⟨d - k, by omega⟩
              simp only [idxMap, show d - k ≠ 0 by omega, if_false] at this
              have hidx : (⟨(j + k + (d - k)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = idx := by
                apply Fin.ext; show (j + k + (d - k)) % (2 * k) = idx.val
                rwa [show j + k + (d - k) = j + d by omega]
              rwa [hidx] at this
        · intro s hs
          simp only [posComp2, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hs
          let t : Fin (2 * k) → ℕ := fun idx =>
            let d := (idx.val + 2 * k - j) % (2 * k)
            if d = 0 then s ⟨0, by omega⟩
            else if d ≤ k then 1
            else s ⟨d - k, by have := Nat.mod_lt (idx.val + 2 * k - j) (by omega : 0 < 2 * k); omega⟩
          have hd_of : ∀ r : ℕ, r < 2 * k → ((j + r) % (2 * k) + 2 * k - j) % (2 * k) = r := by
            intro r hr
            by_cases hlt : j + r < 2 * k
            · rw [Nat.mod_eq_of_lt hlt, show j + r + 2 * k - j = 2 * k + r by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hr]
            · have hmod1 : (j + r) % (2 * k) = j + r - 2 * k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod1, show j + r - 2 * k + 2 * k - j = r by omega, Nat.mod_eq_of_lt hr]
          have ht_eval : ∀ (idx : Fin (2 * k)) (r : ℕ) (hr : r < 2 * k),
              (idx.val + 2 * k - j) % (2 * k) = r →
              t idx = if r = 0 then s ⟨0, by omega⟩ else if r ≤ k then 1 else s ⟨r - k, by omega⟩ := by
            intro idx r hr heq
            dsimp only [t]
            by_cases h0 : r = 0
            · simp only [heq, h0, if_true]
            · by_cases hle : r ≤ k
              · simp only [heq, h0, hle, if_false, if_true]
              · simp only [heq, h0, hle, if_false]
          have ht_idx : ∀ i : Fin ((k - 1) + 1), t (idxMap i) = s i := by
            intro i
            by_cases hi0 : i.val = 0
            · have h0 : ((idxMap i).val + 2 * k - j) % (2 * k) = 0 := by
                simp only [idxMap, hi0, if_true]
                rw [show j + 2 * k - j = 2 * k by omega, Nat.mod_self]
              rw [ht_eval (idxMap i) 0 (by omega) h0]
              simp only [if_true]
              congr 1; exact Fin.ext hi0.symm
            · have hd : ((idxMap i).val + 2 * k - j) % (2 * k) = k + i.val := by
                simp only [idxMap, hi0, if_false]
                have h := hd_of (k + i.val) (by omega)
                rwa [show j + k + i.val = j + (k + i.val) by omega]
              rw [ht_eval (idxMap i) (k + i.val) (by omega) hd]
              simp only [show k + i.val ≠ 0 by omega, show ¬ k + i.val ≤ k by omega, if_false]
              congr 1; exact Fin.ext (by show k + i.val - k = i.val; omega)
          have ht_1s : ∀ r < k, t ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1 := by
            intro r hr
            have hd : ((j + 1 + r) % (2 * k) + 2 * k - j) % (2 * k) = 1 + r := by
              have h := hd_of (1 + r) (by omega)
              rwa [show j + 1 + r = j + (1 + r) by omega]
            rw [ht_eval ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ (1 + r) (by omega) hd]
            simp only [show 1 + r ≠ 0 by omega, show 1 + r ≤ k by omega, if_false, if_true]
          refine ⟨t, ?_, funext ht_idx⟩
          simp only [blockAt, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple]
          refine ⟨⟨?_, fun idx => by simp only [t]; split_ifs <;> first | exact le_rfl | exact hs.2.2 _⟩,
            ?_, ht_1s⟩
          · have htot : ∑ idx : Fin (2 * k), t idx =
                (∑ i : Fin ((k - 1) + 1), t (idxMap i)) +
                ∑ r : Fin k, t ⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
              have heq : (Finset.univ : Finset (Fin (2 * k))) =
                  (Finset.univ.image idxMap) ∪
                  (Finset.univ.image fun r : Fin k =>
                    (⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k))) := by
                ext idx; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
                set d := (idx.val + 2 * k - j) % (2 * k)
                have hjd : (j + d) % (2 * k) = idx.val := by
                  by_cases hle : j ≤ idx.val
                  · have hdval : d = idx.val - j := by
                      show (idx.val + 2 * k - j) % (2 * k) = _
                      rw [show idx.val + 2 * k - j = 2 * k + (idx.val - j) by omega,
                        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hdval, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt idx.isLt]
                  · have hdval : d = idx.val + 2 * k - j := Nat.mod_eq_of_lt (by omega)
                    rw [hdval, show j + (idx.val + 2 * k - j) = 2 * k + idx.val by omega,
                      Nat.add_mod_left, Nat.mod_eq_of_lt idx.isLt]
                by_cases hd0 : d = 0
                · left; refine ⟨⟨0, by omega⟩, ?_⟩
                  apply Fin.ext; simp only [idxMap, if_true]
                  rw [← hjd, hd0, add_zero, Nat.mod_eq_of_lt hjlt]
                · by_cases hdk : d ≤ k
                  · right; refine ⟨⟨d - 1, by omega⟩, Fin.ext ?_⟩
                    show (j + 1 + (d - 1)) % (2 * k) = idx.val
                    rwa [show j + 1 + (d - 1) = j + d by omega]
                  · left; have hdlt : d < 2 * k := Nat.mod_lt _ (by omega)
                    refine ⟨⟨d - k, by omega⟩, Fin.ext ?_⟩
                    simp only [idxMap, show d - k ≠ 0 by omega, if_false]
                    show (j + k + (d - k)) % (2 * k) = idx.val
                    rwa [show j + k + (d - k) = j + d by omega]
              rw [heq, sum_union]
              · rw [sum_image, sum_image]
                · intro r1 _ r2 _ hr
                  have h1 : (j + 1 + r1.val) % (2 * k) = (j + 1 + r2.val) % (2 * k) :=
                    congrArg Fin.val hr
                  apply Fin.ext
                  by_cases ha : j + 1 + r1.val < 2 * k <;> by_cases hb : j + 1 + r2.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at h1; omega
                  · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at h1; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
                · intro i1 _ i2 _ hi
                  have hval := congrArg Fin.val hi
                  simp only [idxMap] at hval
                  split_ifs at hval with h1 h2 h2
                  · exact Fin.ext (by omega)
                  · exfalso
                    dsimp only at hval
                    by_cases hlt : j + k + i2.val < 2 * k
                    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · exfalso
                    dsimp only at hval
                    by_cases hlt : j + k + i1.val < 2 * k
                    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · apply Fin.ext
                    dsimp only at hval
                    by_cases ha : j + k + i1.val < 2 * k <;> by_cases hb : j + k + i2.val < 2 * k
                    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
                    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hval; omega
                    · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hval; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
              · rw [Finset.disjoint_left]
                intro idx h1 h2
                simp only [mem_image, mem_univ, true_and] at h1 h2
                obtain ⟨i, rfl⟩ := h1; obtain ⟨r, hr⟩ := h2
                have hval := congrArg Fin.val hr
                simp only [idxMap] at hval
                split_ifs at hval with hi0
                · dsimp only at hval
                  by_cases ha : j + 1 + r.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha] at hval; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                · dsimp only at hval
                  by_cases ha : j + 1 + r.val < 2 * k <;> by_cases hb : j + k + i.val < 2 * k
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
                  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)] at hval; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
            rw [htot]
            have h1 : ∑ i : Fin ((k - 1) + 1), t (idxMap i) = n - k := by
              rw [sum_congr rfl fun i _ => ht_idx i, hs.1]
            have h2 : ∑ r : Fin k, t ⟨(j + 1 + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ = k := by
              simp [fun r : Fin k => ht_1s r.val r.isLt]
            omega
          · have hjeq : (⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = idxMap ⟨0, by omega⟩ := by
              apply Fin.ext; simp [idxMap, Nat.mod_eq_of_lt hjlt]
            rw [hjeq, ht_idx ⟨0, by omega⟩]
            exact hs.2.1
      · rw [if_neg hkn]
        have h0 : (blockAt j).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro t ht
          have hsum := Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1
          have hpos := (mem_filter.mp ht).2
          have hge : 2 * k ≤ ∑ i : Fin (2 * k), t i := by
            calc 2 * k = ∑ _i : Fin (2 * k), 1 := by simp
              _ ≤ ∑ i : Fin (2 * k), t i := Finset.sum_le_sum fun i _ => hpos i
          omega
        simp [h0]
    rw [sum_congr rfl hcard_each, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring

-- Part 6: Assemble the rational generating function in PowerSeries ℤ

noncomputable def Rser : PowerSeries ℤ := PowerSeries.X * Arun

lemma coeff_X_pow_mul_zero (P : PowerSeries ℤ) {d n : ℕ} (h : n < d) :
    PowerSeries.coeff n (PowerSeries.X ^ d * P) = 0 := by
  rw [coeff_mul_eq]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [PowerSeries.coeff_X_pow, show i ≠ d by omega]

lemma one_sub_X_mul_Rser : (1 - PowerSeries.X) * Rser = PowerSeries.X ^ 2 := by
  calc (1 - PowerSeries.X) * Rser
      = PowerSeries.X ^ 2 * ((1 - PowerSeries.X) * U) := by simp only [Rser, Arun]; ring
    _ = PowerSeries.X ^ 2 := by rw [one_sub_X_mul_U, mul_one]

lemma coeff_Rser_pow_zero (P : PowerSeries ℤ) {k n : ℕ} (h : n < 2 * k) :
    PowerSeries.coeff n (P * Rser ^ k) = 0 := by
  have hfac : P * Rser ^ k = PowerSeries.X ^ (2 * k) * (P * U ^ k) := by
    have : Rser = PowerSeries.X ^ 2 * U := by simp only [Rser, Arun]; ring
    rw [this, mul_pow, ← pow_mul]; ring
  rw [hfac]
  exact coeff_X_pow_mul_zero _ h

lemma loseSeries_eq :
    ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) *
      PowerSeries.mk (fun n => if n = 0 then 0 else (loseCount n : ℤ)) =
      2 * PowerSeries.X * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 +
      2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) +
      2 * PowerSeries.X ^ 6 * (1 + PowerSeries.X) +
      2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 +
      4 * PowerSeries.X ^ 3 * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by
  set Lser : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then 0 else (loseCount n : ℤ))
  -- First prove coeff n Lser = coeff n of the finite sum up to N (for any N >= n)
  have hcoeff_L : ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n Lser =
        PowerSeries.coeff n (
          2 * PowerSeries.X +
          2 * Arun * (∑ k ∈ Icc 1 n, Rser ^ k) +
          2 * Brun * (∑ k ∈ Icc 1 n, ((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k) +
          2 * (∑ k ∈ Icc 1 n, PowerSeries.X ^ (2 * k)) +
          4 * PowerSeries.X * (∑ k ∈ Icc 1 n, (k : PowerSeries ℤ) * Rser ^ k)) := by
    intro n hn
    simp only [Lser, coeff_mk, show n ≠ 0 by omega, if_false]
    rw [loseCount_eq_two_mul_sum n hn]
    push_cast
    -- Split Icc 1 n into {1}, odd 2k+1 (1 <= k <= n), and even 2k (1 <= k <= n)
    have hsplit_sum :
        ∑ L ∈ Icc 1 n, ((loseTuples L n).card : ℤ) =
        ((loseTuples 1 n).card : ℤ) +
        (∑ k ∈ Icc 1 n, ((loseTuples (2 * k + 1) n).card : ℤ)) +
        (∑ k ∈ Icc 1 n, ((loseTuples (2 * k) n).card : ℤ)) := by
      have hzero_gt : ∀ L : ℕ, n < L → (loseTuples L n).card = 0 := by
        intro L hL
        unfold loseTuples
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t ht
        have hsum := Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1
        have hpos := (mem_filter.mp ht).2
        have hge : L ≤ ∑ i : Fin L, t i := by
          calc L = ∑ _i : Fin L, 1 := by simp
            _ ≤ ∑ i : Fin L, t i := Finset.sum_le_sum fun i _ => hpos i
        omega
      have hpad : ∑ L ∈ Icc 1 n, ((loseTuples L n).card : ℤ) =
          ∑ L ∈ Icc 1 (2 * n + 1), ((loseTuples L n).card : ℤ) := by
        refine sum_subset (by intro L hL; simp only [mem_Icc] at hL ⊢; omega) ?_
        intro L hL hnot
        simp only [mem_Icc] at hL hnot
        simp [hzero_gt L (by omega)]
      rw [hpad]
      have hdisj1 : Disjoint ({1} : Finset ℕ) ((Icc 1 n).image (fun k => 2 * k + 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_singleton] at hx1; simp only [mem_image, mem_Icc] at hx2
        obtain ⟨k, hk, heq⟩ := hx2; omega
      have hdisj2 : Disjoint ({1} ∪ (Icc 1 n).image (fun k => 2 * k + 1))
          ((Icc 1 n).image (fun k => 2 * k)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_union, mem_singleton, mem_image, mem_Icc] at hx1 hx2
        obtain ⟨k2, _, rfl⟩ := hx2
        rcases hx1 with h1 | ⟨k1, _, heq⟩ <;> omega
      have hunion : Icc 1 (2 * n + 1) =
          ({1} ∪ (Icc 1 n).image (fun k => 2 * k + 1)) ∪ (Icc 1 n).image (fun k => 2 * k) := by
        ext L
        simp only [mem_Icc, mem_union, mem_singleton, mem_image]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
          · right; exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
          · cases k with
            | zero => left; left; rfl
            | succ k' => left; right; exact ⟨k' + 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
      rw [hunion, sum_union hdisj2, sum_union hdisj1, sum_singleton,
        sum_image (fun a _ b _ h => by omega), sum_image (fun a _ b _ h => by omega)]
    rw [hsplit_sum, card_loseTuples_one]
    have hodd_sum : ∑ k ∈ Icc 1 n, ((loseTuples (2 * k + 1) n).card : ℤ) =
        ∑ k ∈ Icc 1 n, (PowerSeries.coeff n (Arun * Rser ^ k) +
          ((k - 1 : ℕ) : ℤ) * PowerSeries.coeff n (Brun * Rser ^ k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [card_loseTuples_odd k n (mem_Icc.mp hk).1]
      have h1 : PowerSeries.X ^ k * Arun ^ (k + 1) = Arun * Rser ^ k := by
        simp only [Rser, mul_pow, pow_succ]; ring
      have h2 : Brun * PowerSeries.X ^ k * Arun ^ k = Brun * Rser ^ k := by
        simp only [Rser, mul_pow]; ring
      rw [h1, h2]
    have heven_sum : ∑ k ∈ Icc 1 n, ((loseTuples (2 * k) n).card : ℤ) =
        ∑ k ∈ Icc 1 n, (PowerSeries.coeff n (PowerSeries.X ^ (2 * k)) +
          2 * (k : ℤ) * PowerSeries.coeff n (PowerSeries.X * Rser ^ k)) := by
      refine sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      rw [card_loseTuples_even k n hk1]
      have h2 : Brun * PowerSeries.X ^ k * Arun ^ (k - 1) = PowerSeries.X * Rser ^ k := by
        have hksub : k = (k - 1) + 1 := by omega
        calc Brun * PowerSeries.X ^ k * Arun ^ (k - 1)
            = PowerSeries.X * (PowerSeries.X * U) * PowerSeries.X ^ k * Arun ^ (k - 1) := by
                simp only [Brun]; ring
          _ = PowerSeries.X * PowerSeries.X ^ k * (Arun ^ (k - 1) * Arun) := by
                simp only [Arun]; ring
          _ = PowerSeries.X * (PowerSeries.X ^ k * Arun ^ k) := by
                rw [← pow_succ, ← hksub]; ring
          _ = PowerSeries.X * Rser ^ k := by simp only [Rser, mul_pow]
      rw [h2]
      push_cast
      ring
    rw [hodd_sum, heven_sum, sum_add_distrib, sum_add_distrib]
    simp only [map_add, mul_sum]
    have hC2 : ∀ P : PowerSeries ℤ, PowerSeries.coeff n (2 * P) = 2 * PowerSeries.coeff n P := by
      intro P
      have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
      rw [this, PowerSeries.coeff_C_mul]
    have hC4 : ∀ P : PowerSeries ℤ, PowerSeries.coeff n (4 * P) = 4 * PowerSeries.coeff n P := by
      intro P
      have : (4 : PowerSeries ℤ) = PowerSeries.C 4 := rfl
      rw [this, PowerSeries.coeff_C_mul]
    have hCk : ∀ (m : ℕ) (P : PowerSeries ℤ),
        PowerSeries.coeff n ((m : PowerSeries ℤ) * P) = (m : ℤ) * PowerSeries.coeff n P := by
      intro m P
      have : (m : PowerSeries ℤ) = PowerSeries.C (m : ℤ) := (map_natCast PowerSeries.C m).symm
      rw [this, PowerSeries.coeff_C_mul]
    have h1 : PowerSeries.coeff n ((2 : PowerSeries ℤ) * PowerSeries.X) =
        2 * PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) := hC2 PowerSeries.X
    have h2 : PowerSeries.coeff n (∑ k ∈ Icc 1 n, 2 * Arun * Rser ^ k) =
        2 * ∑ k ∈ Icc 1 n, PowerSeries.coeff n (Arun * Rser ^ k) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun k _ => by rw [mul_assoc, hC2]
    have h3 : PowerSeries.coeff n (∑ k ∈ Icc 1 n, 2 * Brun * (((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k)) =
        2 * ∑ k ∈ Icc 1 n, ((k - 1 : ℕ) : ℤ) * PowerSeries.coeff n (Brun * Rser ^ k) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun k _ => by
        have : 2 * Brun * (((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k) =
            2 * (((k - 1 : ℕ) : PowerSeries ℤ) * (Brun * Rser ^ k)) := by ring
        rw [this, hC2, hCk]
    have h4 : PowerSeries.coeff n (∑ k ∈ Icc 1 n, (2 : PowerSeries ℤ) * PowerSeries.X ^ (2 * k)) =
        2 * ∑ k ∈ Icc 1 n, PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun k _ => hC2 _
    have h5 : PowerSeries.coeff n (∑ k ∈ Icc 1 n, 4 * PowerSeries.X * ((k : PowerSeries ℤ) * Rser ^ k)) =
        2 * ∑ k ∈ Icc 1 n, 2 * (k : ℤ) * PowerSeries.coeff n (PowerSeries.X * Rser ^ k) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun k _ => by
        have : 4 * PowerSeries.X * ((k : PowerSeries ℤ) * Rser ^ k) =
            4 * ((k : PowerSeries ℤ) * (PowerSeries.X * Rser ^ k)) := by ring
        rw [this, hC4, hCk]; ring
    rw [h1, h2, h3, h4, h5]
    ring
  -- Now verify the cleared-denominator equation coefficient-by-coefficient at every n!
  ext n
  -- Let M = n + 1. Define the truncated sum L_M and show coeff i Lser = coeff i L_M for all i <= n!
  set M := n + 1
  set S1 : PowerSeries ℤ := ∑ k ∈ Icc 1 M, Rser ^ k
  set S2 : PowerSeries ℤ := ∑ k ∈ Icc 1 M, ((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k
  set S3 : PowerSeries ℤ := ∑ k ∈ Icc 1 M, PowerSeries.X ^ (2 * k)
  set S4 : PowerSeries ℤ := ∑ k ∈ Icc 1 M, (k : PowerSeries ℤ) * Rser ^ k
  set Ltrunc : PowerSeries ℤ :=
    2 * PowerSeries.X + 2 * Arun * S1 + 2 * Brun * S2 + 2 * S3 + 4 * PowerSeries.X * S4
  have hagree : ∀ i ≤ n, PowerSeries.coeff i Lser = PowerSeries.coeff i Ltrunc := by
    intro i hi
    cases i with
    | zero =>
      simp only [Lser, coeff_mk, ite_true, Ltrunc, map_add]
      have hA0 : PowerSeries.coeff 0 (2 * Arun * S1) = 0 := by
        rw [show 2 * Arun * S1 = PowerSeries.X ^ 1 * (2 * U * S1) by simp only [Arun]; ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      have hB0 : PowerSeries.coeff 0 (2 * Brun * S2) = 0 := by
        rw [show 2 * Brun * S2 = PowerSeries.X ^ 2 * (2 * U * S2) by simp only [Brun]; ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      have hS3 : PowerSeries.coeff 0 (2 * S3) = 0 := by
        rw [show 2 * S3 = ∑ k ∈ Icc 1 M, 2 * PowerSeries.X ^ (2 * k) by simp only [S3, mul_sum],
          map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := (mem_Icc.mp hk).1
        rw [show (2 : PowerSeries ℤ) * PowerSeries.X ^ (2 * k) =
          PowerSeries.X ^ (2 * k) * 2 by ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      have hS4 : PowerSeries.coeff 0 (4 * PowerSeries.X * S4) = 0 := by
        rw [show 4 * PowerSeries.X * S4 = PowerSeries.X ^ 1 * (4 * S4) by ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      have h2X : PowerSeries.coeff 0 ((2 : PowerSeries ℤ) * PowerSeries.X) = 0 := by
        rw [show (2 : PowerSeries ℤ) * PowerSeries.X = PowerSeries.X ^ 1 * 2 by ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      simp [h2X, hA0, hB0, hS3, hS4]
    | succ i' =>
      set m := i' + 1
      rw [hcoeff_L m (Nat.succ_pos i')]
      have hsub : Icc 1 m ⊆ Icc 1 M := fun k hk => by simp only [mem_Icc] at hk ⊢; omega
      have h1 : PowerSeries.coeff m (2 * Arun * (∑ k ∈ Icc 1 m, Rser ^ k)) =
          PowerSeries.coeff m (2 * Arun * S1) := by
        simp only [S1, mul_sum, map_sum]
        refine sum_subset hsub fun k hk hnot => ?_
        simp only [mem_Icc] at hk hnot
        exact coeff_Rser_pow_zero _ (by omega)
      have h2 : PowerSeries.coeff m (2 * Brun * (∑ k ∈ Icc 1 m, ((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k)) =
          PowerSeries.coeff m (2 * Brun * S2) := by
        simp only [S2, mul_sum, map_sum]
        refine sum_subset hsub fun k hk hnot => ?_
        simp only [mem_Icc] at hk hnot
        rw [show 2 * Brun * (((k - 1 : ℕ) : PowerSeries ℤ) * Rser ^ k) =
          (2 * Brun * ((k - 1 : ℕ) : PowerSeries ℤ)) * Rser ^ k by ring]
        exact coeff_Rser_pow_zero _ (by omega)
      have h3 : PowerSeries.coeff m (2 * (∑ k ∈ Icc 1 m, PowerSeries.X ^ (2 * k))) =
          PowerSeries.coeff m (2 * S3) := by
        simp only [S3, mul_sum, map_sum]
        refine sum_subset hsub fun k hk hnot => ?_
        simp only [mem_Icc] at hk hnot
        rw [show (2 : PowerSeries ℤ) * PowerSeries.X ^ (2 * k) =
          PowerSeries.X ^ (2 * k) * 2 by ring]
        exact coeff_X_pow_mul_zero _ (by omega)
      have h4 : PowerSeries.coeff m (4 * PowerSeries.X * (∑ k ∈ Icc 1 m, (k : PowerSeries ℤ) * Rser ^ k)) =
          PowerSeries.coeff m (4 * PowerSeries.X * S4) := by
        simp only [S4, mul_sum, map_sum]
        refine sum_subset hsub fun k hk hnot => ?_
        simp only [mem_Icc] at hk hnot
        rw [show 4 * PowerSeries.X * ((k : PowerSeries ℤ) * Rser ^ k) =
          (4 * PowerSeries.X * (k : PowerSeries ℤ)) * Rser ^ k by ring]
        exact coeff_Rser_pow_zero _ (by omega)
      simp only [Ltrunc, map_add, h1, h2, h3, h4]
  set D : PowerSeries ℤ := (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2
  have hL_eq_trunc : PowerSeries.coeff n (D * Lser) = PowerSeries.coeff n (D * Ltrunc) := by
    rw [coeff_mul_eq, coeff_mul_eq]
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hagree (n - i) (by omega)]
  rw [hL_eq_trunc]
  -- Algebraic identities for S1, S2, S3, S4 with exact error terms divisible by Rser^(M+1) or X^(2M+2)!
  have hS1 : (1 - Rser) * S1 = Rser - Rser ^ (M + 1) := by
    simp only [S1]
    clear hL_eq_trunc hagree hcoeff_L
    induction M with
    | zero => simp
    | succ N ih =>
      have : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext k; simp only [mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), mul_add, ih, pow_succ']
      ring
  have hS3 : (1 - PowerSeries.X ^ 2) * S3 = PowerSeries.X ^ 2 - PowerSeries.X ^ (2 * (M + 1)) := by
    simp only [S3]
    clear hL_eq_trunc hagree hcoeff_L hS1
    induction M with
    | zero => simp
    | succ N ih =>
      have : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext k; simp only [mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), mul_add, ih, show 2 * (N + 1 + 1) = 2 * (N + 1) + 2 by omega,
        pow_add]
      ring
  have hS4 : (1 - Rser) ^ 2 * S4 =
      Rser - ((M + 1 : ℕ) : PowerSeries ℤ) * Rser ^ (M + 1) +
        (M : PowerSeries ℤ) * Rser ^ (M + 2) := by
    have hstep1 : (1 - Rser) * S4 = S1 - (M : PowerSeries ℤ) * Rser ^ (M + 1) := by
      simp only [S4, S1]
      clear hL_eq_trunc hagree hcoeff_L hS1 hS3
      induction M with
      | zero => simp
      | succ N ih =>
        have : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
          ext k; simp only [mem_insert, mem_Icc]; omega
        rw [this, sum_insert (by simp), sum_insert (by simp), mul_add, ih]
        push_cast
        rw [pow_succ (a := Rser) (n := N + 1)]
        ring
    rw [sq, mul_assoc, hstep1, mul_sub, hS1]
    push_cast
    rw [pow_succ (a := Rser) (n := M + 1)]
    ring
  have hS2 : S2 = S4 - S1 := by
    simp only [S2, S4, S1, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have : ((k - 1 : ℕ) : PowerSeries ℤ) = (k : PowerSeries ℤ) - 1 := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk']
      push_cast; ring
    rw [this]; ring
  have h1mR : (1 - PowerSeries.X) * (1 - Rser) = 1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [mul_sub, mul_one, one_sub_X_mul_Rser]
  -- Now multiply each of the 5 terms of Ltrunc by D and drop Rser^(M+1) / X^(2M+2) tails!
  have hD_Arun_S1 : PowerSeries.coeff n (D * (2 * Arun * S1)) =
      PowerSeries.coeff n (2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) := by
    have hexact : D * (2 * Arun * S1) =
        2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) -
        (2 * PowerSeries.X * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X)) * Rser ^ (M + 1) := by
      have hfac1 : (1 - PowerSeries.X ^ 2) * Arun = (1 + PowerSeries.X) * PowerSeries.X := by
        calc (1 - PowerSeries.X ^ 2) * Arun
            = (1 + PowerSeries.X) * PowerSeries.X * ((1 - PowerSeries.X) * U) := by
                simp only [Arun]; ring
          _ = (1 + PowerSeries.X) * PowerSeries.X := by rw [one_sub_X_mul_U, mul_one]
      have hfac2 : (1 - PowerSeries.X - PowerSeries.X ^ 2) * S1 =
          (1 - PowerSeries.X) * (Rser - Rser ^ (M + 1)) := by
        rw [← h1mR, mul_assoc, hS1]
      calc D * (2 * Arun * S1)
          = 2 * ((1 - PowerSeries.X ^ 2) * Arun) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X - PowerSeries.X ^ 2) * S1) := by simp only [D]; ring
        _ = 2 * ((1 + PowerSeries.X) * PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X) * (Rser - Rser ^ (M + 1))) := by rw [hfac1, hfac2]
        _ = 2 * (1 + PowerSeries.X) * PowerSeries.X * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X) * Rser) -
            (2 * PowerSeries.X * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
              (1 - PowerSeries.X)) * Rser ^ (M + 1) := by ring
        _ = 2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) -
            (2 * PowerSeries.X * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
              (1 - PowerSeries.X)) * Rser ^ (M + 1) := by rw [one_sub_X_mul_Rser]; ring
    rw [hexact, map_sub, coeff_Rser_pow_zero _ (by omega), sub_zero]
  have hD_Arun_S1' : PowerSeries.coeff n (D * (2 * Arun * S1)) =
      PowerSeries.coeff n (2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) :=
    hD_Arun_S1
  have hD_S4 : ∀ (P : PowerSeries ℤ),
      PowerSeries.coeff n (P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4) =
      PowerSeries.coeff n (P * PowerSeries.X ^ 2 * (1 - PowerSeries.X)) := by
    intro P
    have hexact : P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4 =
        P * PowerSeries.X ^ 2 * (1 - PowerSeries.X) +
        (P * (1 - PowerSeries.X) ^ 2 * ((M : PowerSeries ℤ) * Rser - ((M + 1 : ℕ) : PowerSeries ℤ))) *
          Rser ^ (M + 1) := by
      have hsq : (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4 =
          (1 - PowerSeries.X) ^ 2 * ((1 - Rser) ^ 2 * S4) := by
        rw [← h1mR, mul_pow, mul_assoc]
      calc P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4
          = P * ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4) := by ring
        _ = P * ((1 - PowerSeries.X) ^ 2 * (Rser - ((M + 1 : ℕ) : PowerSeries ℤ) * Rser ^ (M + 1) +
              (M : PowerSeries ℤ) * Rser ^ (M + 2))) := by rw [hsq, hS4]
        _ = P * (1 - PowerSeries.X) * ((1 - PowerSeries.X) * Rser) +
            (P * (1 - PowerSeries.X) ^ 2 * ((M : PowerSeries ℤ) * Rser - ((M + 1 : ℕ) : PowerSeries ℤ))) *
              Rser ^ (M + 1) := by rw [pow_succ (a := Rser) (n := M + 1)]; ring
        _ = P * PowerSeries.X ^ 2 * (1 - PowerSeries.X) +
            (P * (1 - PowerSeries.X) ^ 2 * ((M : PowerSeries ℤ) * Rser - ((M + 1 : ℕ) : PowerSeries ℤ))) *
              Rser ^ (M + 1) := by rw [one_sub_X_mul_Rser]; ring
    rw [hexact, map_add, coeff_Rser_pow_zero _ (by omega), add_zero]
  have hD_S1_gen : ∀ (P : PowerSeries ℤ),
      PowerSeries.coeff n (P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S1) =
      PowerSeries.coeff n (P * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2)) := by
    intro P
    have hexact : P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S1 =
        P * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) -
        (P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * (1 - PowerSeries.X)) * Rser ^ (M + 1) := by
      have h1 : (1 - PowerSeries.X - PowerSeries.X ^ 2) * S1 =
          (1 - PowerSeries.X) * (Rser - Rser ^ (M + 1)) := by
        rw [← h1mR, mul_assoc, hS1]
      calc P * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S1
          = P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * ((1 - PowerSeries.X - PowerSeries.X ^ 2) * S1) := by ring
        _ = P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * (Rser - Rser ^ (M + 1))) := by rw [h1]
        _ = P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * Rser) -
            (P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * (1 - PowerSeries.X)) * Rser ^ (M + 1) := by ring
        _ = P * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) -
            (P * (1 - PowerSeries.X - PowerSeries.X ^ 2) * (1 - PowerSeries.X)) * Rser ^ (M + 1) := by
              rw [one_sub_X_mul_Rser]; ring
    rw [hexact, map_sub, coeff_Rser_pow_zero _ (by omega), sub_zero]
  have hD_Brun_S2 : PowerSeries.coeff n (D * (2 * Brun * S2)) =
      PowerSeries.coeff n (2 * PowerSeries.X ^ 6 * (1 + PowerSeries.X)) := by
    have hfac : (1 - PowerSeries.X ^ 2) * Brun = PowerSeries.X ^ 2 * (1 + PowerSeries.X) := by
      calc (1 - PowerSeries.X ^ 2) * Brun
          = PowerSeries.X ^ 2 * (1 + PowerSeries.X) * ((1 - PowerSeries.X) * U) := by
              simp only [Brun]; ring
        _ = PowerSeries.X ^ 2 * (1 + PowerSeries.X) := by rw [one_sub_X_mul_U, mul_one]
    have h1 : D * (2 * Brun * S2) =
        (2 * PowerSeries.X ^ 2 * (1 + PowerSeries.X)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4 -
        (2 * PowerSeries.X ^ 2 * (1 + PowerSeries.X)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S1 := by
      rw [hS2]
      calc D * (2 * Brun * (S4 - S1))
          = 2 * ((1 - PowerSeries.X ^ 2) * Brun) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * (S4 - S1) := by
              simp only [D]; ring
        _ = 2 * (PowerSeries.X ^ 2 * (1 + PowerSeries.X)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * (S4 - S1) := by
              rw [hfac]
        _ = _ := by ring
    rw [h1, map_sub, hD_S4, hD_S1_gen, ← map_sub]
    congr 1
    ring
  have hD_S3 : PowerSeries.coeff n (D * (2 * S3)) =
      PowerSeries.coeff n (2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) := by
    have hexact : D * (2 * S3) =
        2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 -
        PowerSeries.X ^ (2 * (M + 1)) * (2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) := by
      calc D * (2 * S3)
          = 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * ((1 - PowerSeries.X ^ 2) * S3) := by
              simp only [D]; ring
        _ = 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 *
              (PowerSeries.X ^ 2 - PowerSeries.X ^ (2 * (M + 1))) := by rw [hS3]
        _ = _ := by ring
    rw [hexact, map_sub, coeff_X_pow_mul_zero _ (by omega), sub_zero]
  have hD_4X_S4 : PowerSeries.coeff n (D * (4 * PowerSeries.X * S4)) =
      PowerSeries.coeff n (4 * PowerSeries.X ^ 3 * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) := by
    have hrearr : D * (4 * PowerSeries.X * S4) =
        (4 * PowerSeries.X * (1 - PowerSeries.X ^ 2)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * S4 := by
      simp only [D]; ring
    rw [hrearr, hD_S4]
    congr 1; ring
  have hD_Ltrunc : D * Ltrunc =
      D * (2 * PowerSeries.X) + D * (2 * Arun * S1) + D * (2 * Brun * S2) +
      D * (2 * S3) + D * (4 * PowerSeries.X * S4) := by
    simp only [Ltrunc]; ring
  rw [hD_Ltrunc]
  simp only [map_add]
  rw [hD_Arun_S1', hD_Brun_S2, hD_S3, hD_4X_S4]
  congr 1
  simp only [D]; ring

lemma solve_main :
    ((1 - PowerSeries.X ^ 2) * (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      PowerSeries.X * (2 * PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 4 +
        2 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X) := by
  set Aser : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ))
  set Lser : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then 0 else (loseCount n : ℤ))
  set Tser : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then 0 else (2 : ℤ) ^ n)
  have hsum : Aser + Lser = Tser := by
    ext n
    cases n with
    | zero => simp [Aser, Lser, Tser]
    | succ m =>
      simp only [map_add, Aser, Lser, Tser, coeff_mk, Nat.succ_ne_zero, if_false]
      exact_mod_cast a_add_loseCount (m + 1)
  have hT : (1 - 2 * PowerSeries.X) * Tser = 2 * PowerSeries.X := by
    ext n
    cases n with
    | zero => simp [Tser]
    | succ m =>
      rw [sub_mul, one_mul, map_sub, show (2 : PowerSeries ℤ) * PowerSeries.X * Tser =
        PowerSeries.X * (2 * Tser) by ring, PowerSeries.coeff_succ_X_mul]
      have hC2 : PowerSeries.coeff m ((2 : PowerSeries ℤ) * Tser) = 2 * PowerSeries.coeff m Tser := by
        have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
        rw [this, PowerSeries.coeff_C_mul]
      have hR : PowerSeries.coeff (m + 1) ((2 : PowerSeries ℤ) * PowerSeries.X) =
          if m = 0 then 2 else 0 := by
        have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
        rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        cases m <;> simp
      rw [hC2, hR]
      cases m with
      | zero => simp [Tser]
      | succ m' =>
        simp only [Tser, coeff_mk, Nat.succ_ne_zero, if_false, pow_succ']
        ring
  have hL := loseSeries_eq
  calc ((1 - PowerSeries.X ^ 2) * (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) * Aser
      = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) *
          ((1 - 2 * PowerSeries.X) * (Tser - Lser)) := by
            rw [← hsum]; ring
    _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) *
          ((1 - 2 * PowerSeries.X) * Tser) -
        (1 - 2 * PowerSeries.X) *
          (((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) * Lser) := by
            ring
    _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) * (2 * PowerSeries.X) -
        (1 - 2 * PowerSeries.X) *
          (2 * PowerSeries.X * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 +
           2 * PowerSeries.X ^ 3 * (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) +
           2 * PowerSeries.X ^ 6 * (1 + PowerSeries.X) +
           2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 +
           4 * PowerSeries.X ^ 3 * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) := by
            rw [hT, hL]
    _ = PowerSeries.X * (2 * PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 4 +
          2 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X) := by
            ring

end Antigravity2_oeis_a035615

theorem OMA.solution : type_of% @OMA.S_oeis_a035615.main :=
  Antigravity2_oeis_a035615.solve_main

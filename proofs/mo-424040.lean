import OMAStatements.S_mo_424040


namespace OMA.S_mo_424040

def FastAvoids321C (l : List ℕ) : Bool :=
  (List.range l.length).all fun j =>
    !(((List.range l.length).any fun i => decide (i < j ∧ l.getD i 0 > l.getD j 0)) &&
      ((List.range l.length).any fun k => decide (j < k ∧ l.getD j 0 > l.getD k 0)))

lemma avoids321_true_iff_manual (l : List ℕ) :
    Avoids321 l = true ↔
      ∀ i j k : ℕ, i < l.length → j < l.length → k < l.length → i < j → j < k →
        ¬ (l.getD i 0 > l.getD j 0 ∧ l.getD j 0 > l.getD k 0) := by
  simp [Avoids321]
  constructor
  · intro a i j k a_1 a_2 a_3 a_4 a_5 a_6
    have h := a i a_1 j a_2 k a_3
    omega
  · intro a x a_1 x_1 a_2 x_2 a_3
    have h := a x x_1 x_2 a_1 a_2 a_3
    omega

lemma fast_true_iff_manual (l : List ℕ) :
    FastAvoids321C l = true ↔
      ∀ j : ℕ, j < l.length →
        ¬ ((∃ i : ℕ, i < l.length ∧ i < j ∧ l.getD i 0 > l.getD j 0) ∧
          ∃ k : ℕ, k < l.length ∧ j < k ∧ l.getD j 0 > l.getD k 0) := by
  simp [FastAvoids321C]
  constructor
  · intro a j a_1 x a_2 a_3 a_4 x_1 a_5 a_6
    have hxor := a j a_1
    rcases hxor with hleft | hright
    · have hxle := hleft x a_2 a_3
      omega
    · exact hright x_1 a_5 a_6
  · intro a x a_1
    classical
    by_cases hleft : (∀ x_1 : ℕ, x_1 < l.length → x_1 < x → l[x_1]?.getD 0 ≤ l[x]?.getD 0)
    · exact Or.inl hleft
    · right
      push Not at hleft
      obtain ⟨z, hzlen, hzlt, hzgt⟩ := hleft
      intro x_1 hxlen hxgt
      exact a x a_1 z hzlen hzlt hzgt x_1 hxlen hxgt

lemma avoids321_eq_fast (l : List ℕ) : Avoids321 l = FastAvoids321C l := by
  rw [Bool.eq_iff_iff, avoids321_true_iff_manual, fast_true_iff_manual]
  constructor
  · intro h j hj
    rintro ⟨⟨i, hilen, hij, higt⟩, ⟨k, hklen, hjk, hjgt⟩⟩
    exact h i j k hilen hj hklen hij hjk ⟨higt, hjgt⟩
  · intro h i j k hi hj hk hij hjk hpair
    apply h j hj
    exact ⟨⟨i, hi, hij, hpair.1⟩, ⟨k, hk, hjk, hpair.2⟩⟩

def interleaveT : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: interleaveT xs ys

def splitAltT : List α → List α × List α
  | [] => ([], [])
  | x :: xs => (x :: (splitAltT xs).2, (splitAltT xs).1)

lemma interleave_cons : ∀ (x : α) (xs ys : List α),
    interleaveT (x :: xs) ys = x :: interleaveT ys xs := by
  intro x xs ys
  induction xs generalizing x ys with
  | nil => cases ys <;> rfl
  | cons z zs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          calc
            interleaveT (x :: z :: zs) (y :: ys)
                = x :: y :: interleaveT (z :: zs) ys := rfl
            _ = x :: y :: z :: interleaveT ys zs := by rw [ih z ys]
            _ = x :: interleaveT (y :: ys) (z :: zs) := rfl

lemma interleave_splitAlt (l : List α) :
    interleaveT (splitAltT l).1 (splitAltT l).2 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp [splitAltT, interleave_cons, ih]

lemma interleave_perm_append : ∀ (o e : List α), List.Perm (interleaveT o e) (o ++ e) := by
  intro o
  induction o with
  | nil =>
      intro e
      simp [interleaveT]
  | cons x xs ih =>
      intro e
      cases e with
      | nil => simp [interleaveT]
      | cons y ys =>
          change List.Perm (x :: y :: interleaveT xs ys) (x :: (xs ++ y :: ys))
          exact List.Perm.cons x ((List.Perm.cons y (ih ys)).trans List.perm_middle.symm)

lemma filter_odd_append_filter_even_perm (l : List ℕ) :
    List.Perm (l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0)) l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : x % 2 = 1
      · have hxodd : (x % 2 == 1) = true := by simp [hx]
        have hxeven : (x % 2 == 0) = false := by simp [hx]
        simp [hxodd, hxeven]
        exact ih
      · have hx0 : x % 2 = 0 := by omega
        have hxodd : (x % 2 == 1) = false := by simp [hx0]
        have hxeven : (x % 2 == 0) = true := by simp [hx0]
        simp [hxodd, hxeven]
        exact List.perm_middle.trans (List.Perm.cons x ih)

lemma parityAlt_true_iff (l : List ℕ) :
    ParityAlt l = true ↔ ∀ k : ℕ, k < l.length → l.getD k 0 % 2 = (k + 1) % 2 := by
  simp [ParityAlt]

lemma parityAlt_singleton_true_iff (x : ℕ) :
    ParityAlt [x] = true ↔ x % 2 = 1 := by
  simp [ParityAlt]

lemma parityAlt_pair_true_iff (x y : ℕ) (xs : List ℕ) :
    ParityAlt (x :: y :: xs) = true ↔
      x % 2 = 1 ∧ y % 2 = 0 ∧ ParityAlt xs = true := by
  rw [parityAlt_true_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0 (by simp)
      simpa using h0
    · have h1 := h 1 (by simp)
      simpa using h1
    · rw [parityAlt_true_iff]
      intro k hk
      have hk2lt : k + 2 < (x :: y :: xs).length := by
        simp only [List.length_cons]
        omega
      have hk2 := h (k + 2) hk2lt
      have hk2simp : xs.getD k 0 % 2 = (k + 2 + 1) % 2 := by
        simpa using hk2
      omega
  · rintro ⟨hx, hy, hxs⟩
    intro k hk
    cases k with
    | zero => simpa using hx
    | succ k =>
        cases k with
        | zero => simpa using hy
        | succ k' =>
            have hk' : k' < xs.length := by
              simp only [List.length_cons] at hk
              omega
            have htail := (parityAlt_true_iff xs).mp hxs k' hk'
            change xs.getD k' 0 % 2 = (Nat.succ (Nat.succ k') + 1) % 2
            omega

lemma parityAlt_interleave : ∀ (o e : List ℕ),
    (∀ x ∈ o, x % 2 = 1) → (∀ x ∈ e, x % 2 = 0) →
    (o.length = e.length ∨ o.length = e.length + 1) →
    ParityAlt (interleaveT o e) = true := by
  intro o
  induction o with
  | nil =>
      intro e ho he hlen
      cases e with
      | nil => rfl
      | cons y ys =>
          simp at hlen
  | cons x xs ih =>
      intro e ho he hlen
      cases e with
      | nil =>
          cases xs with
          | nil =>
              have hx : x % 2 = 1 := ho x (by simp)
              simpa [interleaveT, parityAlt_singleton_true_iff] using hx
          | cons z zs =>
              simp at hlen
      | cons y ys =>
          have hx : x % 2 = 1 := ho x (by simp)
          have hy : y % 2 = 0 := he y (by simp)
          have hotail : ∀ z ∈ xs, z % 2 = 1 := by
            intro z hz
            exact ho z (by simp [hz])
          have hetail : ∀ z ∈ ys, z % 2 = 0 := by
            intro z hz
            exact he z (by simp [hz])
          have hlentail : xs.length = ys.length ∨ xs.length = ys.length + 1 := by
            have hlen' := hlen
            simp at hlen'
            omega
          have hitail := ih ys hotail hetail hlentail
          change ParityAlt (x :: y :: interleaveT xs ys) = true
          exact (parityAlt_pair_true_iff x y (interleaveT xs ys)).mpr ⟨hx, hy, hitail⟩

theorem listTwoStepInduction {α : Type u} (P : List α → Prop)
    (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y xs, P xs → P (x :: y :: xs)) : ∀ l, P l
  | [] => h0
  | [x] => h1 x
  | x :: y :: xs => h2 x y xs (listTwoStepInduction P h0 h1 h2 xs)

lemma filter_parity_eq_splitAlt (l : List ℕ) (h : ParityAlt l = true) :
    (l.filter (fun x => x % 2 == 1) = (splitAltT l).1) ∧
      (l.filter (fun x => x % 2 == 0) = (splitAltT l).2) := by
  refine listTwoStepInduction (fun l => ParityAlt l = true →
    (l.filter (fun x => x % 2 == 1) = (splitAltT l).1) ∧
      (l.filter (fun x => x % 2 == 0) = (splitAltT l).2)) ?_ ?_ ?_ l h
  · intro hnil
    simp [splitAltT]
  · intro x hxsingle
    have hx : x % 2 = 1 := (parityAlt_singleton_true_iff x).mp hxsingle
    simp [splitAltT, hx]
  · intro x y xs ih hp
    have hparts := (parityAlt_pair_true_iff x y xs).mp hp
    rcases hparts with ⟨hx, hy, hxs⟩
    rcases ih hxs with ⟨iho, ihe⟩
    constructor
    · simp [splitAltT, hx, hy, iho]
    · simp [splitAltT, hx, hy, ihe]


lemma insertEverywhere_eq_permutations'Aux (x : ℕ) (l : List ℕ) :
    insertEverywhere x l = List.permutations'Aux x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      simp [insertEverywhere, List.permutations'Aux, ih]

lemma perms_eq_permutations' (l : List ℕ) : perms l = List.permutations' l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hfun : insertEverywhere x = List.permutations'Aux x := by
        funext p
        exact insertEverywhere_eq_permutations'Aux x p
      simp [perms, List.permutations', ih, hfun]

lemma mem_perms_iff_perm {l s : List ℕ} : l ∈ perms s ↔ l.Perm s := by
  rw [perms_eq_permutations']
  exact List.mem_permutations'

lemma nodup_perms (l : List ℕ) (h : l.Nodup) : (perms l).Nodup := by
  rw [perms_eq_permutations']
  exact (List.permutations_perm_permutations' l).nodup_iff.mp (List.nodup_permutations l h)

def oddValues (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun x => x % 2 == 1

def evenValues (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun x => x % 2 == 0

lemma odd_of_mem_oddValues {n x : ℕ} (hx : x ∈ oddValues n) : x % 2 = 1 := by
  rw [oddValues, List.mem_filter] at hx
  simpa using hx.2

lemma even_of_mem_evenValues {n x : ℕ} (hx : x ∈ evenValues n) : x % 2 = 0 := by
  rw [evenValues, List.mem_filter] at hx
  simpa using hx.2

lemma odd_of_mem_perm_oddValues {n x : ℕ} {o : List ℕ}
    (ho : o ∈ perms (oddValues n)) (hx : x ∈ o) : x % 2 = 1 := by
  have hp := (mem_perms_iff_perm).mp ho
  exact odd_of_mem_oddValues ((hp.mem_iff).mp hx)

lemma even_of_mem_perm_evenValues {n x : ℕ} {e : List ℕ}
    (he : e ∈ perms (evenValues n)) (hx : x ∈ e) : x % 2 = 0 := by
  have hp := (mem_perms_iff_perm).mp he
  exact even_of_mem_evenValues ((hp.mem_iff).mp hx)

def parityCandidatesRaw (n : ℕ) : List (List ℕ) :=
  (perms (oddValues n)).flatMap fun o =>
    (perms (evenValues n)).map fun e => interleaveT o e

def parityCandidates (n : ℕ) : List (List ℕ) :=
  (parityCandidatesRaw n).dedup

lemma mem_parityCandidates_iff (n : ℕ) (l : List ℕ) :
    l ∈ parityCandidates n ↔
      ∃ o e, o ∈ perms (oddValues n) ∧ e ∈ perms (evenValues n) ∧
        interleaveT o e = l := by
  simp [parityCandidates, parityCandidatesRaw]

lemma mem_parityCandidates_of_mem_perms (n : ℕ) (l : List ℕ)
    (hmem : l ∈ perms (List.range' 1 n)) (hp : ParityAlt l = true) :
    l ∈ parityCandidates n := by
  rw [mem_parityCandidates_iff]
  let o := (splitAltT l).1
  let e := (splitAltT l).2
  refine ⟨o, e, ?_, ?_, interleave_splitAlt l⟩
  · have hperm : l.Perm (List.range' 1 n) := (mem_perms_iff_perm).mp hmem
    have hf := List.Perm.filter (fun x => x % 2 == 1) hperm
    have hsplit := filter_parity_eq_splitAlt l hp
    rw [hsplit.1] at hf
    exact (mem_perms_iff_perm).mpr hf
  · have hperm : l.Perm (List.range' 1 n) := (mem_perms_iff_perm).mp hmem
    have hf := List.Perm.filter (fun x => x % 2 == 0) hperm
    have hsplit := filter_parity_eq_splitAlt l hp
    rw [hsplit.2] at hf
    exact (mem_perms_iff_perm).mpr hf

lemma mem_perms_and_parity_of_mem_parityCandidates (n : ℕ) (l : List ℕ)
    (hlenOE : (oddValues n).length = (evenValues n).length ∨
      (oddValues n).length = (evenValues n).length + 1)
    (hcand : l ∈ parityCandidates n) :
    l ∈ perms (List.range' 1 n) ∧ ParityAlt l = true := by
  rw [mem_parityCandidates_iff] at hcand
  obtain ⟨o, e, ho, he, hl⟩ := hcand
  rw [← hl]
  constructor
  · apply (mem_perms_iff_perm).mpr
    have hoper := (mem_perms_iff_perm).mp ho
    have heper := (mem_perms_iff_perm).mp he
    have hpart0 := filter_odd_append_filter_even_perm (List.range' 1 n)
    have hpart : List.Perm (oddValues n ++ evenValues n) (List.range' 1 n) := by
      simpa [oddValues, evenValues] using hpart0
    exact (interleave_perm_append o e).trans
      ((List.Perm.append hoper heper).trans hpart)
  · have hallo : ∀ x ∈ o, x % 2 = 1 := by
      intro x hx
      exact odd_of_mem_perm_oddValues ho hx
    have halle : ∀ x ∈ e, x % 2 = 0 := by
      intro x hx
      exact even_of_mem_perm_evenValues he hx
    have hoper := (mem_perms_iff_perm).mp ho
    have heper := (mem_perms_iff_perm).mp he
    have hleno : o.length = (oddValues n).length := List.Perm.length_eq hoper
    have hlene : e.length = (evenValues n).length := List.Perm.length_eq heper
    have hlen : o.length = e.length ∨ o.length = e.length + 1 := by
      simpa [hleno, hlene] using hlenOE
    exact parityAlt_interleave o e hallo halle hlen

lemma mem_original_filter_iff_mem_candidate_filter (n : ℕ)
    (hlenOE : (oddValues n).length = (evenValues n).length ∨
      (oddValues n).length = (evenValues n).length + 1)
    (l : List ℕ) :
    l ∈ (perms (List.range' 1 n)).filter (fun l => ParityAlt l && Avoids321 l) ↔
      l ∈ (parityCandidates n).filter (fun l => FastAvoids321C l) := by
  constructor
  · intro h
    have hm := (List.mem_filter.mp h).1
    have hpq := (List.mem_filter.mp h).2
    rw [Bool.and_eq_true] at hpq
    have hp := hpq.1
    have ha := hpq.2
    apply List.mem_filter.mpr
    constructor
    · exact mem_parityCandidates_of_mem_perms n l hm hp
    · simpa [avoids321_eq_fast l] using ha
  · intro h
    have hcandmem := (List.mem_filter.mp h).1
    have hf := (List.mem_filter.mp h).2
    have ha : Avoids321 l = true := by
      simpa [avoids321_eq_fast l] using hf
    have hb := mem_perms_and_parity_of_mem_parityCandidates n l hlenOE hcandmem
    apply List.mem_filter.mpr
    constructor
    · exact hb.1
    · simp [hb.2, ha]

lemma original_filter_nodup (n : ℕ) :
    ((perms (List.range' 1 n)).filter (fun l => ParityAlt l && Avoids321 l)).Nodup := by
  have hbase : (List.range' 1 n).Nodup := List.nodup_range' 1 (by simp)
  exact List.Nodup.filter _ (nodup_perms _ hbase)

lemma candidate_filter_nodup (n : ℕ) :
    ((parityCandidates n).filter (fun l => FastAvoids321C l)).Nodup := by
  exact List.Nodup.filter _ (List.nodup_dedup _)

lemma filtered_original_perm_candidates (n : ℕ)
    (hlenOE : (oddValues n).length = (evenValues n).length ∨
      (oddValues n).length = (evenValues n).length + 1) :
    List.Perm
      ((perms (List.range' 1 n)).filter (fun l => ParityAlt l && Avoids321 l))
      ((parityCandidates n).filter (fun l => FastAvoids321C l)) := by
  rw [List.perm_ext_iff_of_nodup (original_filter_nodup n) (candidate_filter_nodup n)]
  intro l
  exact mem_original_filter_iff_mem_candidate_filter n hlenOE l

def fastCount (n : ℕ) : ℕ :=
  ((parityCandidates n).filter fun l => FastAvoids321C l).length

lemma count_eq_fastCount (n : ℕ)
    (hlenOE : (oddValues n).length = (evenValues n).length ∨
      (oddValues n).length = (evenValues n).length + 1) :
    count n = fastCount n := by
  unfold count fastCount
  exact List.Perm.length_eq (filtered_original_perm_candidates n hlenOE)

end OMA.S_mo_424040

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hlo, hhi⟩ := hn
  interval_cases n
  · rw [OMA.S_mo_424040.count_eq_fastCount 1 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 2 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 3 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 4 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 5 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 6 (by decide)]
    rfl
  · rw [OMA.S_mo_424040.count_eq_fastCount 7 (by decide)]
    rfl

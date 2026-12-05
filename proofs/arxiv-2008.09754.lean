import OMAStatements.S_arxiv_2008_09754

/-!
Eight legs have length two and one has length seven. Nine distinct center
labels sum to at least 45, while any two edge labels sum to at most 45.
If only ten colors appeared, the center would be the only color above 23.
The edge with label 23 meets a degree-two vertex, so its sum forces the
center color to be 45. Every outer label is then at least 10. On the long
leg each adjacent pair of outer edges must either use labels from 10 to 13,
or use 22 and 23. The pairs overlap, trapping all six distinct outer labels
in one of those two intervals.
-/
namespace OMA.P_arxiv_2008_09754
open OMA.S_arxiv_2008_09754

def legs (i : Fin 9) : ℕ := if i = 0 then 7 else 2

lemma edge (i : Fin 9) (j : ℕ) (h : j < legs i) : (i,j) ∈ edges legs := by
  simp [edges, h]

lemma lowerSum (S : Finset ℕ) {n : ℕ} (h : S.card = n) (hz : ∀ z ∈ S, 0 < z) :
    (∑ i : Fin n, (i.val+1)) ≤ S.sum id := by
  let b := S.orderEmbOfFin h
  have low (i : Fin n) : i.val + 1 ≤ b i := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      induction i using Fin.induction with
      | zero => exact hz _ (S.orderEmbOfFin_mem h _)
      | succ j ih =>
        have lt := b.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
        change j.val+1 ≤ b j.castSucc at ih
        change j.val+1+1 ≤ b j.succ
        omega
  have hb : Finset.univ.image b = S := by ext; simp [b]
  rw [← hb, Finset.sum_image (fun _ _ _ _ h' => b.injective h')]
  exact Finset.sum_le_sum fun i _ => low i

set_option maxHeartbeats 1500000 in
theorem impossible (f : Lab 9) (lab : labeling legs f) (ten : (colors legs f).card = 10) : False := by
  classical
  have fl (i : Fin 9) : 2 ≤ legs i := by simp [legs]; split <;> decide
  have sz : size legs = 23 := by decide +kernel
  have bound {e} (he : e ∈ edges legs) : 1 ≤ f e ∧ f e ≤ 23 := by
    have b := lab.1 he
    simpa [sz] using b
  let base (i : Fin 9) : Fin 9 × ℕ := (i,0)
  let tip (i : Fin 9) : Fin 9 × ℕ := (i,legs i-1)
  have bm (i) : base i ∈ edges legs := edge i 0 (by have := fl i; omega)
  have tm (i) : tip i ∈ edges legs := edge i _ (by have := fl i; omega)
  have inject {g : Fin 9 → Fin 9 × ℕ} (hg : ∀ i, g i ∈ edges legs)
      (hfst : ∀ i, (g i).1 = i) : Function.Injective (fun i => f (g i)) := by
    intro i j h
    simpa [hfst] using congrArg Prod.fst (lab.2.1 (hg i) (hg j) h)
  let B := Finset.univ.image (fun i => f (base i))
  let L := Finset.univ.image (fun i => f (tip i))
  have bc : B.card = 9 := by simp [B, Finset.card_image_of_injective _ (inject bm (fun _ => rfl))]
  have lc : L.card = 9 := by simp [L, Finset.card_image_of_injective _ (inject tm (fun _ => rfl))]
  have bp : ∀ z ∈ B, 0 < z := by
    intro z h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (bound (bm i)).1
  have sumB : B.sum id = center f := by
    exact Finset.sum_image (s := Finset.univ) (f := id) (g := fun i => f (base i)) (fun _ _ _ _ h => inject bm (fun _ => rfl) h)
  have cle : 45 ≤ center f := by
    have b := lowerSum B bc bp
    rw [sumB] at b
    exact le_trans (by decide : 45 ≤ ∑ i : Fin 9, (i.val+1)) b
  have lsmall {z : ℕ} (hz : z ∈ L) : z ≤ 23 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (bound (tm i)).2
  have out : center f ∉ L := fun h => by have := lsmall h; omega
  have members : insert (center f) L ⊆ colors legs f := by
    apply Finset.insert_subset
    · exact Finset.mem_insert_self _ _
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨tip i, tm i, ?_⟩
    have h : ¬ (legs i - 1 + 1 < legs i) := by omega
    simp [tip, endpoint, h]
  have eq : insert (center f) L = colors legs f :=
    Finset.eq_of_subset_of_card_le members (by rw [ten, Finset.card_insert_of_notMem out, lc])
  have pair (i : Fin 9) (j : ℕ) (hj : j+1 < legs i) :
      f (i,j) + f (i,j+1) = center f ∨ f (i,j) + f (i,j+1) ≤ 23 := by
    have mem : endpoint legs f (i,j) ∈ colors legs f :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (edge i j (by omega)))
    rw [← eq, Finset.mem_insert] at mem
    simp [endpoint, hj] at mem
    exact mem.imp_right lsmall
  obtain ⟨⟨i,j⟩, hm, hmax⟩ := lab.2.2 (show 23 ∈ (Finset.Icc 1 (size legs) : Finset ℕ) by rw [sz]; decide)
  have jlt : j < legs i := by simpa [edges] using hm
  have ceq : center f = 45 := by
    let a := j - 1
    have ha : a+1 < legs i := by dsimp [a]; have := fl i; omega
    have h := pair i a ha
    have h1 := bound (edge i a (by omega))
    have h2 := bound (edge i (a+1) ha)
    have ne : f (i,a) ≠ f (i,a+1) := by
      intro h'
      have h'' := lab.2.1 (edge i a (by omega)) (edge i (a+1) ha) h'
      exact (by simpa using congrArg Prod.snd h'')
    have hj : j = a ∨ j = a+1 := by dsimp [a]; omega
    rcases hj with hj|hj <;> rw [hj] at hmax <;> omega
  let g (i : Fin 6) := f (0,i.val+1)
  have gm (i : Fin 6) : ((0 : Fin 9),i.val+1) ∈ edges legs :=
    edge _ _ (by simp [legs]; omega)
  have gi : Function.Injective g := by
    intro i j h
    have e := congrArg Prod.snd (lab.2.1 (gm i) (gm j) h)
    exact Fin.ext (Nat.add_right_cancel e)
  have rangeg (i : Fin 6) : 10 ≤ g i ∧ g i ≤ 23 := by
    have hout : g i ∉ B := by
      intro h
      obtain ⟨j, _, h'⟩ := Finset.mem_image.mp h
      have e := congrArg Prod.snd (lab.2.1 (bm j) (gm i) h')
      change 0 = i.val+1 at e
      omega
    have pos := (bound (gm i)).1
    have card : (insert (g i) B).card = 10 := by rw [Finset.card_insert_of_notMem hout, bc]
    have positive : 0 < g i := pos
    have low := lowerSum _ card (by simpa only [Finset.forall_mem_insert] using And.intro positive bp)
    rw [Finset.sum_insert hout, sumB, ceq] at low
    have k : (∑ j : Fin 10, (j.val+1)) = 55 := by decide
    simp [k] at low
    exact ⟨by omega, (bound (gm i)).2⟩
  have links (i : Fin 5) : (g i.castSucc ≤ 13 ∧ g i.succ ≤ 13) ∨
      (22 ≤ g i.castSucc ∧ 22 ≤ g i.succ) := by
    have h := pair 0 (i.val+1) (by simp [legs]; omega)
    change g i.castSucc + g i.succ = center f ∨ g i.castSucc + g i.succ ≤ 23 at h
    have := rangeg i.castSucc
    have := rangeg i.succ
    omega
  have same : (∀ i, g i ≤ 13) ∨ (∀ i, 22 ≤ g i) := by
    by_cases h : g 0 ≤ 13
    · left
      intro i
      induction i using Fin.induction with
      | zero => exact h
      | succ j ih => have := links j; omega
    · right
      intro i
      induction i using Fin.induction with
      | zero => have e := links 0; change (g 0 ≤ 13 ∧ _) ∨ (22 ≤ g 0 ∧ _) at e; omega
      | succ j ih => have := links j; omega
  have count : (Finset.univ.image g).card = 6 := by simp [Finset.card_image_of_injective _ gi]
  rcases same with h|h
  · have sub : Finset.univ.image g ⊆ Finset.Icc 10 13 := by
      intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨(rangeg i).1, h i⟩
    have := Finset.card_le_card sub
    simp [count] at this
  · have sub : Finset.univ.image g ⊆ Finset.Icc 22 23 := by
      intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨h i, (rangeg i).2⟩
    have := Finset.card_le_card sub
    simp [count] at this

end OMA.P_arxiv_2008_09754

open OMA.S_arxiv_2008_09754 OMA.P_arxiv_2008_09754 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2008_09754.main) := by
  intro h
  have hn : ¬ listed legs := by unfold listed; decide +kernel
  obtain ⟨f, hf, hc⟩ := (h 9 legs (by decide) (by decide +kernel) (by decide +kernel) hn).1
  exact impossible f hf.1 hc

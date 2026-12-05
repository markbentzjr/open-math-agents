import OMAStatements.S_mo_120027

-- Credit: @pmcao
open OMA.S_mo_120027

private lemma upper {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hf : FeasibleOutdegree n m d) : d ≤ n / 2 := by
  classical
  obtain ⟨adj, _, hclosed, hdeg⟩ := hf
  by_contra! h
  let ins (v : Fin n) := Finset.univ.filter fun u => adj u v
  have total : (∑ v, outdegree adj v) = ∑ v, (ins v).card := by
    simp only [outdegree, ins, Finset.card_filter]
    rw [Finset.sum_comm]
  have hin : ∃ v, d ≤ (ins v).card := by
    by_contra! hall
    have hlt : (∑ v, (ins v).card) < ∑ _ : Fin n, d := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      · exact fun v _ => hall v
    have hle : (∑ _ : Fin n, d) ≤ ∑ v, outdegree adj v :=
      Finset.sum_le_sum fun i _ => hdeg i
    omega
  obtain ⟨v, hv⟩ := hin
  have two (u : Fin n) : Walk adj u v 2 := by
    let outs := Finset.univ.filter (adj u)
    have hcard : d ≤ outs.card := hdeg u
    have hi : (outs ∩ ins v).Nonempty := by
      by_contra! he
      have hzero : (outs ∩ ins v).card = 0 := by
        exact Finset.card_eq_zero.mpr he
      have hu := Finset.card_union_add_card_inter outs (ins v)
      have hle : (outs ∪ ins v).card ≤ n := by
        simpa using (Finset.card_le_univ (outs ∪ ins v))
      omega
    obtain ⟨w, hw⟩ := hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hw
    exact .step (Finset.mem_filter.mp h1).2 (.step (Finset.mem_filter.mp h2).2 (.nil v))
  have paths (k : ℕ) (u : Fin n) : Walk adj u v (2+k) := by
    induction k generalizing u with
    | zero => exact two u
    | succ k ih =>
      have hp : 0 < (Finset.univ.filter (adj u)).card := by
        have hu := hdeg u
        unfold outdegree at hu
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
      exact .step (Finset.mem_filter.mp hw).2 (ih w)
  exact hclosed v (by simpa [Nat.add_sub_of_le hm] using paths (m-2) v)

private lemma bipartite_feasible (n m : ℕ) (hm : Odd m) : FeasibleOutdegree n m (n / 2) := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n/2) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  let adj (u v : Fin n) := ¬ (u ∈ s ↔ v ∈ s)
  refine ⟨adj, by simp [adj], ?_, ?_⟩
  · have parity {u v : Fin n} {k : ℕ} (p : Walk adj u v k) :
        k % 2 = if (u ∈ s ↔ v ∈ s) then 0 else 1 := by
      induction p with
      | nil => simp
      | @step u v w k huv _ ih =>
        change ¬ (u ∈ s ↔ v ∈ s) at huv
        by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;>
          simp_all <;> omega
    intro v p
    have := parity p
    simp only [iff_self, if_true] at this
    obtain ⟨j, hj⟩ := hm
    omega
  · intro v
    by_cases hv : v ∈ s
    · have he : outdegree adj v = sᶜ.card := by
        unfold outdegree
        congr 1
        ext; simp [adj, hv]
      rw [he, Finset.card_compl, Fintype.card_fin, hs]
      omega
    · have he : outdegree adj v = s.card := by
        unfold outdegree
        congr 1
        ext; simp [adj, hv]
      rw [he, hs]

theorem OMA.solution : type_of% @OMA.S_mo_120027.main := by
  classical
  constructor
  · intro n m d hn hm hf
    by_cases hone : m = 1
    · subst m
      obtain ⟨a, hloop, _, hd⟩ := hf
      let v : Fin n := ⟨0, hn⟩
      have hsub : (Finset.univ.filter (a v)) ⊂ Finset.univ :=
        Finset.ssubset_iff_of_subset (Finset.subset_univ _ ) |>.mpr
          ⟨v, Finset.mem_univ _, by simp [hloop]⟩
      have ht := Finset.card_lt_card hsub
      have hd' := hd v
      simp only [Finset.card_univ, Fintype.card_fin] at ht
      unfold outdegree at hd'
      simpa using (lt_of_le_of_lt hd' ht)
    · have hb := upper hn (by omega : 2 ≤ m) hf
      have hle := Nat.mul_le_mul_left m (show 2*d ≤ n by omega)
      have he : m*d*2 = d*(2*m-1)+d := by
        have he' : 2*m = 2*m-1+1 := by omega
        calc
          _ = d*(2*m) := by ring
          _ = _ := by conv_lhs => rw [he', Nat.mul_add, Nat.mul_one]
      by_cases hd : d = 0
      · subst d; simp [Nat.mul_pos hm hn]
      · nlinarith
  · intro n m hn hm hodd
    exact ⟨bipartite_feasible n m hodd, fun _ hd => upper hn (by omega) hd⟩

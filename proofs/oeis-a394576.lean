import OMAStatements.S_oeis_a394576

namespace OMA.S_oeis_a394576

-- The bounds are indexed chronologically, while the list stores newest terms first.
private def Fits (k : ℕ) (l : List ℕ) : Prop :=
  l.length = k + 1 ∧ ∀ i ≤ k,
    (4 * (k - i) + 1) / 3 ≤ l.getD i 0 ∧
      l.getD i 0 ≤ (4 * (k - i) + 3) / 3

private theorem fits_cons {k x : ℕ} {l : List ℕ} (h : Fits k l)
    (hx : (4 * (k + 1) + 1) / 3 ≤ x) (hx' : x ≤ (4 * (k + 1) + 3) / 3) :
    Fits (k + 1) (x :: l) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro i hi
  cases i with
  | zero => simpa using And.intro hx hx'
  | succ i =>
    have he : k + 1 - (i + 1) = k - i := by omega
    simpa [he] using h i (by omega)

private def triple (l : List ℕ) (i : ℕ) : ℕ :=
  l.getD i 0 + l.getD (i + 1) 0 + l.getD (i + 2) 0

private theorem mem_triples {l : List ℕ} {t : ℕ} :
    t ∈ triples l ↔ ∃ i < l.length - 2, triple l i = t := by
  simp [triples, triple]

-- The triple starting at chronological index j lies between 4*(j+1) and 4*(j+1)+2.
private theorem triple_bounds {k : ℕ} {l : List ℕ} (h : Fits k l)
    {i : ℕ} (hi : i < l.length - 2) :
    4 * (k - i - 1) ≤ triple l i ∧ triple l i ≤ 4 * (k - i - 1) + 2 := by
  obtain ⟨hlen, h⟩ := h
  have h₀ := h i (by omega)
  have h₁ := h (i + 1) (by omega)
  have h₂ := h (i + 2) (by omega)
  unfold triple
  have hmod : (k - (i + 2)) % 3 = 0 ∨ (k - (i + 2)) % 3 = 1 ∨
      (k - (i + 2)) % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  all_goals omega

private theorem mem_triples_cons {l : List ℕ} {t : ℕ} (h : t ∈ triples l)
    (x : ℕ) : t ∈ triples (x :: l) := by
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp h
  apply mem_triples.mpr
  refine ⟨i + 1, ?_, ?_⟩
  · simp only [List.length_cons]
    omega
  · simp [triple, Nat.add_assoc]

private theorem block_unique {k b t m : ℕ} {l : List ℕ} (h : Fits k l)
    (ht : t ∈ triples l) (ht₁ : 4 * b ≤ t) (ht₂ : t ≤ 4 * b + 3)
    (hm₁ : 4 * b ≤ m) (hm₂ : m ≤ 4 * b + 3) :
    m ∈ triples l ↔ m = t := by
  refine ⟨?_, fun he => he.symm ▸ ht⟩
  intro hm
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp ht
  obtain ⟨j, hj, rfl⟩ := mem_triples.mp hm
  have hb₁ := triple_bounds h hi
  have hb₂ := triple_bounds h hj
  have hlen := h.1
  have : j = i := by omega
  rw [this]

private theorem next_eq {l : List ℕ} {m : ℕ} (hhead : l.headD 0 < m)
    (hm : m ∉ triples l)
    (hskip : ∀ j, l.headD 0 < j → j < m → j ∈ triples l) :
    next l = m := by
  have hmem : m ∈ {j : ℕ | l.headD 0 < j ∧ j ∉ triples l} := ⟨hhead, hm⟩
  have hle : next l ≤ m := Nat.sInf_le hmem
  have hn : l.headD 0 < next l ∧ next l ∉ triples l := Nat.sInf_mem ⟨m, hmem⟩
  exact le_antisymm hle (Nat.le_of_not_gt fun hlt => hn.2 (hskip _ hn.1 hlt))


private theorem next_in_block {k b p m t : ℕ} {l : List ℕ}
    (h : Fits k l) (ht : t ∈ triples l) (ht₁ : 4 * b ≤ t) (ht₂ : t ≤ 4 * b + 2)
    (hp : l.headD 0 = p) (hm₁ : 4 * b ≤ m) (hm₂ : m ≤ 4 * b + 3)
    (hpm : p < m) (hne : m ≠ t) (hskip : ∀ j, p < j → j < m → j = t)
    (hstart : 4 * b ≤ p + 1) : next l = m := by
  apply next_eq (by omega) (fun hm => hne ((block_unique h ht ht₁ (by omega) hm₁ hm₂).mp hm))
  intro j hj hj'
  exact (block_unique h ht ht₁ (by omega) (by omega) (by omega)).mpr
    (hskip j (by omega) hj')

-- The earlier terms already contain the triple that excludes one entry of this block.
-- Its other three entries are therefore appended in order.
private theorem finish_block {b : ℕ} (hb : 0 < b)
    (hf : Fits (3 * b - 1) (terms (3 * b - 1)))
    (hh : (terms (3 * b - 1)).headD 0 = 4 * b - 1) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) := by
  let k := 3 * b - 1
  let l := terms k
  let i := k - b - 1
  let t := triple l i
  have hi : i < l.length - 2 := by
    have hlen := hf.1
    dsimp [i, l, k]
    omega
  have ht : t ∈ triples l := mem_triples.mpr ⟨i, hi, rfl⟩
  have hbounds := triple_bounds hf hi
  have he : k - i - 1 = b := by dsimp [i, k]; omega
  rw [he] at hbounds
  change 4 * b ≤ t ∧ t ≤ 4 * b + 2 at hbounds
  obtain ⟨ht₁, ht₂⟩ := hbounds
  let x := if t = 4 * b then 4 * b + 1 else 4 * b
  let y := if t = 4 * b + 2 then 4 * b + 1 else 4 * b + 2
  have hxy : (x = 4 * b + 1 ∧ y = 4 * b + 2 ∧ t = 4 * b) ∨
      (x = 4 * b ∧ y = 4 * b + 2 ∧ t = 4 * b + 1) ∨
      (x = 4 * b ∧ y = 4 * b + 1 ∧ t = 4 * b + 2) := by
    have ht' : t = 4 * b ∨ t = 4 * b + 1 ∨ t = 4 * b + 2 := by omega
    dsimp [x, y]
    split_ifs <;> omega
  have hfirst : next l = x := by
    apply next_in_block hf ht ht₁ ht₂ hh <;> omega
  have hk : 3 * b = k + 1 := by dsimp [k]; omega
  have hl₁ : terms (3 * b) = x :: l := by rw [hk, terms, hfirst]
  have hf₁ : Fits (3 * b) (terms (3 * b)) := by
    rw [hl₁, hk]
    apply fits_cons hf <;> omega
  have hsecond : next (terms (3 * b)) = y := by
    have ht' : t ∈ triples (terms (3 * b)) := hl₁ ▸ mem_triples_cons ht x
    have hh' : (terms (3 * b)).headD 0 = x := by simp [hl₁]
    apply next_in_block hf₁ ht' ht₁ ht₂ hh' <;> omega
  have hl₂ : terms (3 * b + 1) = y :: terms (3 * b) := by rw [terms, hsecond]
  have hf₂ : Fits (3 * b + 1) (terms (3 * b + 1)) := by
    rw [hl₂]
    apply fits_cons hf₁ <;> omega
  have hthird : next (terms (3 * b + 1)) = 4 * b + 3 := by
    have ht' : t ∈ triples (terms (3 * b + 1)) := by
      rw [hl₂, hl₁]
      exact mem_triples_cons (mem_triples_cons ht x) y
    have hh' : (terms (3 * b + 1)).headD 0 = y := by simp [hl₂]
    apply next_in_block hf₂ ht' ht₁ ht₂ hh' <;> omega
  refine ⟨hf₁, hf₂, ?_⟩
  change Fits (3 * b + 1 + 1) (terms (3 * b + 1 + 1))
  rw [terms, hthird]
  apply fits_cons hf₂ <;> omega

private theorem base_terms : terms 2 = [3, 2, 1] := by
  have h₁ : next [1] = 2 := by
    apply next_eq <;> simp [triples]
  have h₂ : next [2, 1] = 3 := by
    apply next_eq <;> simp [triples]
    omega
  change next (next [1] :: [1]) :: next [1] :: [1] = _
  rw [h₁, h₂]

private theorem fits_cons_base : Fits 0 [1] := by
  refine ⟨rfl, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst i
  decide

private theorem fits_block (b : ℕ) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) := by
  induction b with
  | zero =>
    have h₂ := base_terms
    have h₁ : terms 1 = [2, 1] := by
      change next (terms 1) :: terms 1 = _ at h₂
      exact (List.cons.inj h₂).2
    refine ⟨?_, ?_, ?_⟩
    · change Fits 0 [1]
      exact fits_cons_base
    · change Fits 1 (terms 1)
      rw [h₁]
      exact fits_cons (show Fits 0 [1] from fits_cons_base) (by decide) (by decide)
    · change Fits (1 + 1) (terms 2)
      rw [h₂]
      exact fits_cons (fits_cons (show Fits 0 [1] from fits_cons_base) (by decide)
        (by decide)) (by decide) (by decide)
  | succ b ih =>
    have he : 3 * (b + 1) - 1 = 3 * b + 2 := by omega
    have hf := ih.2.2
    have hh : (terms (3 * b + 2)).headD 0 = 4 * (b + 1) - 1 := by
      have h := hf.2 0 (Nat.zero_le _)
      change _ ≤ (terms (3 * b + 2)).headD 0 ∧
        (terms (3 * b + 2)).headD 0 ≤ _ at h
      omega
    exact finish_block (by omega) (he.symm ▸ hf) (he.symm ▸ hh)

end OMA.S_oeis_a394576

theorem OMA.solution : type_of% @OMA.S_oeis_a394576.main := by
  intro n hn
  open OMA.S_oeis_a394576 in
    have hf : Fits (n - 1) (terms (n - 1)) := by
      obtain ⟨h₀, h₁, h₂⟩ := fits_block ((n - 1) / 3)
      have hr : n - 1 = 3 * ((n - 1) / 3) ∨ n - 1 = 3 * ((n - 1) / 3) + 1 ∨
          n - 1 = 3 * ((n - 1) / 3) + 2 := by omega
      rcases hr with h | h | h
      · exact h.symm ▸ h₀
      · exact h.symm ▸ h₁
      · exact h.symm ▸ h₂
    have h := (hf.2 0 (Nat.zero_le _)).2
    have hhead (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
    rw [hhead] at h
    unfold a
    omega

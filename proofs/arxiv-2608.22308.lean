import OMAStatements.S_arxiv_2608_22308
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2608_22308_Proof

open OMA.S_arxiv_2608_22308

section BasicCapacities

lemma card_leftAfter {n : ℕ} (r : Fin (n + 1)) :
    Fintype.card (LeftAfter r) = n := by
  classical
  simp [LeftAfter]

lemma hasCapacities_iff_card_filter {n m : ℕ} {r : Fin (n + 1)}
    (β : Fin m → ℕ) (f : LeftAfter r → Fin m) :
    HasCapacities β f ↔
      ∀ b : Fin m, (Finset.univ.filter (fun a : LeftAfter r => f a = b)).card = β b := by
  classical
  constructor
  · intro hf b
    have h1 := hf b
    rw [Set.ncard_eq_toFinset_card'] at h1
    convert h1 using 2
    ext a
    simp
  · intro hf b
    rw [Set.ncard_eq_toFinset_card']
    convert hf b using 2
    ext a
    simp

lemma exists_hasCapacities {n m : ℕ} (β : Fin m → ℕ)
    (hsum : ∑ b : Fin m, β b = n) (r : Fin (n + 1)) :
    ∃ f : LeftAfter r → Fin m, HasCapacities β f := by
  classical
  have hcard : Fintype.card (LeftAfter r) = Fintype.card (Σ b : Fin m, Fin (β b)) := by
    rw [card_leftAfter, Fintype.card_sigma]
    simp [hsum]
  let e : LeftAfter r ≃ (Σ b : Fin m, Fin (β b)) := Fintype.equivOfCardEq hcard
  refine ⟨fun a => (e a).1, ?_⟩
  rw [hasCapacities_iff_card_filter]
  intro b
  symm
  have hbij : (Finset.univ : Finset (Fin (β b))).card =
      (Finset.univ.filter (fun a : LeftAfter r => (e a).1 = b)).card := by
    refine Finset.card_bij (fun i _ => e.symm ⟨b, i⟩) ?_ ?_ ?_
    · intro i _
      simp
    · intro i₁ _ i₂ _ heq
      have h := e.symm.injective heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro a ha
      have hab : (e a).1 = b := (Finset.mem_filter.mp ha).2
      refine ⟨⟨(e a).2.val, hab ▸ (e a).2.isLt⟩, Finset.mem_univ _, ?_⟩
      apply e.injective
      simp only [Equiv.apply_symm_apply]
      refine Sigma.ext hab.symm ?_
      subst hab
      rfl
  simpa using hbij

lemma exists_isOptimal {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (β : Fin m → ℕ) (hsum : ∑ b : Fin m, β b = n) (r : Fin (n + 1)) :
    ∃ f : LeftAfter r → Fin m, IsOptimal W β f := by
  classical
  let S : Finset (LeftAfter r → Fin m) := Finset.univ.filter (HasCapacities β)
  obtain ⟨f₁, hf₁⟩ := exists_hasCapacities β hsum r
  have hS : S.Nonempty := ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁⟩⟩
  obtain ⟨f₀, hf₀S, hf₀min⟩ := Finset.exists_min_image S (AssignmentCost W) hS
  refine ⟨f₀, (Finset.mem_filter.mp hf₀S).2, ?_⟩
  intro g hg
  exact hf₀min g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)

lemma hasCapacities_comp_equiv {n m : ℕ} {r : Fin (n + 1)}
    {β : Fin m → ℕ} {f : LeftAfter r → Fin m}
    (hf : HasCapacities β f) (σ : Equiv.Perm (LeftAfter r)) :
    HasCapacities β (f ∘ σ) := by
  classical
  rw [hasCapacities_iff_card_filter] at hf ⊢
  intro b
  rw [← hf b]
  refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro a₁ _ a₂ _ h
    exact σ.injective h
  · intro a ha
    refine ⟨σ.symm a, ?_, by simp⟩
    simpa using ha

end BasicCapacities

section ResidualWalks

variable {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
variable {r₀ : Fin (n + 1)} (f₀ : LeftAfter r₀ → Fin m)

noncomputable def stepCost (x : Fin (n + 1)) (y : LeftAfter r₀) : ℝ :=
  W x (f₀ y) - W y.val (f₀ y)

lemma stepCost_self (y : LeftAfter r₀) : stepCost W f₀ y.val y = 0 := by
  simp [stepCost]

noncomputable def walkWeightFrom (x : Fin (n + 1)) : List (LeftAfter r₀) → ℝ
  | [] => 0
  | y :: ys => stepCost W f₀ x y + walkWeightFrom y.val ys

lemma walkWeightFrom_append (x : Fin (n + 1))
    (L₁ : List (LeftAfter r₀)) (y : LeftAfter r₀) (L₂ : List (LeftAfter r₀)) :
    walkWeightFrom W f₀ x (L₁ ++ y :: L₂) =
      walkWeightFrom W f₀ x (L₁ ++ [y]) + walkWeightFrom W f₀ y.val L₂ := by
  induction L₁ generalizing x with
  | nil => simp [walkWeightFrom]
  | cons z zs ih =>
    simp only [List.cons_append, walkWeightFrom]
    rw [ih z.val]
    ring

lemma walkWeightFrom_dup (x : Fin (n + 1)) (L₁ : List (LeftAfter r₀)) (z : LeftAfter r₀)
    (L₂ L₃ : List (LeftAfter r₀)) :
    walkWeightFrom W f₀ x (L₁ ++ z :: L₂ ++ z :: L₃) =
      walkWeightFrom W f₀ x (L₁ ++ z :: L₃) + walkWeightFrom W f₀ z.val (L₂ ++ [z]) := by
  have h1 : L₁ ++ z :: L₂ ++ z :: L₃ = L₁ ++ z :: (L₂ ++ z :: L₃) := by simp
  rw [h1, walkWeightFrom_append W f₀ x L₁ z (L₂ ++ z :: L₃),
    walkWeightFrom_append W f₀ z.val L₂ z L₃,
    walkWeightFrom_append W f₀ x L₁ z L₃]
  ring

lemma exists_dup_split {α : Type*} {L : List α} (h : ¬ L.Nodup) :
    ∃ L₁ z L₂ L₃, L = L₁ ++ z :: L₂ ++ z :: L₃ := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons a L' ih =>
    rw [List.nodup_cons] at h
    push Not at h
    by_cases ha : a ∈ L'
    · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, L₂, L₃, by simp⟩
    · obtain ⟨L₁, z, L₂, L₃, rfl⟩ := ih (h ha)
      exact ⟨a :: L₁, z, L₂, L₃, by simp⟩

lemma walkWeightFrom_eq_fin_sum (x : LeftAfter r₀) (xs : List (LeftAfter r₀))
    (target : LeftAfter r₀) :
    walkWeightFrom W f₀ x.val (xs ++ [target]) =
      ∑ i : Fin (x :: xs).length,
        stepCost W f₀ (x :: xs)[i].val
          (if h : i.val + 1 < (x :: xs).length then (x :: xs)[i.val + 1] else target) := by
  induction xs generalizing x with
  | nil =>
    simp [walkWeightFrom]
  | cons z zs ih =>
    simp only [List.cons_append, walkWeightFrom]
    rw [ih z]
    have hrhs :
        (∑ i : Fin ((z :: zs).length + 1),
          stepCost W f₀ (x :: z :: zs)[i.val].val
            (if h : i.val + 1 < (z :: zs).length + 1 then (x :: z :: zs)[i.val + 1] else target)) =
        stepCost W f₀ x.val z +
          ∑ i : Fin (z :: zs).length,
            stepCost W f₀ (z :: zs)[i].val
              (if h : i.val + 1 < (z :: zs).length then (z :: zs)[i.val + 1] else target) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_add, Nat.lt_add_left_iff_pos,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_succ]
      have h0 : 0 < (z :: zs).length := List.length_pos_of_ne_nil (List.cons_ne_nil z zs)
      simp only [h0, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val + 1 < (z :: zs).length
      · have h' : i.val + 1 + 1 < (z :: zs).length + 1 := by omega
        simp only [h, h', ↓reduceDIte]
        rfl
      · have h' : ¬ (i.val + 1 + 1 < (z :: zs).length + 1) := by omega
        simp only [h, h', ↓reduceDIte]
        rfl
    exact hrhs.symm

lemma walkWeightFrom_cycle_eq_sum_formPerm [DecidableEq (LeftAfter r₀)]
    (y : LeftAfter r₀) (M : List (LeftAfter r₀)) (hnd : (y :: M).Nodup) :
    walkWeightFrom W f₀ y.val (M ++ [y]) =
      ∑ a : LeftAfter r₀, stepCost W f₀ a.val ((y :: M).formPerm a) := by
  let L := y :: M
  have h1 : ∑ a : LeftAfter r₀, stepCost W f₀ a.val (L.formPerm a) =
      ∑ a ∈ L.toFinset, stepCost W f₀ a.val (L.formPerm a) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have hnot : a ∉ L := by simpa using ha
    rw [List.formPerm_apply_of_notMem hnot, stepCost_self]
  rw [h1, List.sum_toFinset _ hnd]
  rw [← Fin.sum_univ_getElem (l := L.map (fun a => stepCost W f₀ a.val (L.formPerm a)))]
  rw [walkWeightFrom_eq_fin_sum W f₀ y M y]
  have hlen : (L.map (fun a => stepCost W f₀ a.val (L.formPerm a))).length = L.length :=
    List.length_map _
  refine (Finset.sum_equiv (finCongr hlen) (fun _ => by simp) ?_).symm
  intro i _
  have hi : i.val < L.length := by simpa [hlen] using i.isLt
  simp only [List.getElem_map, finCongr_apply, Fin.val_cast]
  rw [List.formPerm_apply_getElem L hnd i.val hi]
  by_cases hlt : i.val + 1 < L.length
  · simp only [Nat.mod_eq_of_lt hlt, L]
    simp only [show i.val + 1 < (y :: M).length from hlt, ↓reduceDIte]
    rfl
  · have heq : i.val + 1 = L.length := by omega
    simp [L, heq]

lemma nonneg_nodup_cycle {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀)
    (y : LeftAfter r₀) (M : List (LeftAfter r₀)) (hnd : (y :: M).Nodup) :
    0 ≤ walkWeightFrom W f₀ y.val (M ++ [y]) := by
  classical
  let σ : Equiv.Perm (LeftAfter r₀) := (y :: M).formPerm
  have hcap : HasCapacities β (f₀ ∘ σ) := hasCapacities_comp_equiv hf₀.1 σ
  have hle : AssignmentCost W f₀ ≤ AssignmentCost W (f₀ ∘ σ) := hf₀.2 (f₀ ∘ σ) hcap
  have hdiff : walkWeightFrom W f₀ y.val (M ++ [y]) =
      AssignmentCost W (f₀ ∘ σ) - AssignmentCost W f₀ := by
    rw [walkWeightFrom_cycle_eq_sum_formPerm W f₀ y M hnd]
    unfold AssignmentCost stepCost
    simp only [Function.comp_apply]
    rw [Finset.sum_sub_distrib]
    congr 1
    exact Equiv.sum_comp σ (fun a : LeftAfter r₀ => W a.val (f₀ a))
  linarith

lemma nonneg_closed_walk {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀) :
    ∀ (k : ℕ) (y : LeftAfter r₀) (M : List (LeftAfter r₀)),
      M.length ≤ k → 0 ≤ walkWeightFrom W f₀ y.val (M ++ [y]) := by
  intro k
  induction k with
  | zero =>
    intro y M hM
    cases M with
    | nil => simp [walkWeightFrom, stepCost_self]
    | cons _ _ => simp at hM
  | succ k ih =>
    intro y M hM
    by_cases hnd : (y :: M).Nodup
    · exact nonneg_nodup_cycle W f₀ hf₀ y M hnd
    · rw [List.nodup_cons] at hnd
      push Not at hnd
      by_cases hy : y ∈ M
      · obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hy
        have h1 : M₁.length ≤ k := by simp at hM; omega
        have h2 : M₂.length ≤ k := by simp at hM; omega
        have hsplit : (M₁ ++ y :: M₂) ++ [y] = M₁ ++ y :: (M₂ ++ [y]) := by simp
        rw [hsplit, walkWeightFrom_append W f₀ y.val M₁ y (M₂ ++ [y])]
        exact add_nonneg (ih y M₁ h1) (ih y M₂ h2)
      · obtain ⟨L₁, z, L₂, L₃, rfl⟩ := exists_dup_split (hnd hy)
        have h1 : (L₁ ++ z :: L₃).length ≤ k := by simp at hM ⊢; omega
        have h2 : L₂.length ≤ k := by simp at hM; omega
        have hsplit : (L₁ ++ z :: L₂ ++ z :: L₃) ++ [y] =
            L₁ ++ z :: L₂ ++ z :: (L₃ ++ [y]) := by simp
        have hsplit2 : L₁ ++ z :: (L₃ ++ [y]) = (L₁ ++ z :: L₃) ++ [y] := by simp
        rw [hsplit, walkWeightFrom_dup W f₀ y.val L₁ z L₂ (L₃ ++ [y]), hsplit2]
        exact add_nonneg (ih y (L₁ ++ z :: L₃) h1) (ih z L₂ h2)

lemma shorten_walk {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀) :
    ∀ (k : ℕ) (L : List (LeftAfter r₀)) (y : LeftAfter r₀),
      L.length ≤ k →
      ∃ L' : List (LeftAfter r₀),
        (L' ++ [y]).Nodup ∧
        walkWeightFrom W f₀ r₀ (L' ++ [y]) ≤ walkWeightFrom W f₀ r₀ (L ++ [y]) := by
  intro k
  induction k with
  | zero =>
    intro L y hL
    cases L with
    | nil => exact ⟨[], by simp, le_rfl⟩
    | cons _ _ => simp at hL
  | succ k ih =>
    intro L y hL
    by_cases hnd : (L ++ [y]).Nodup
    · exact ⟨L, hnd, le_rfl⟩
    · by_cases hy : y ∈ L
      · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hy
        have h1 : L₁.length ≤ k := by simp at hL; omega
        obtain ⟨L', hL'nd, hL'le⟩ := ih L₁ y h1
        refine ⟨L', hL'nd, ?_⟩
        have hsplit : (L₁ ++ y :: L₂) ++ [y] = L₁ ++ y :: (L₂ ++ [y]) := by simp
        rw [hsplit, walkWeightFrom_append W f₀ r₀ L₁ y (L₂ ++ [y])]
        have hcyc := nonneg_closed_walk W f₀ hf₀ L₂.length y L₂ le_rfl
        linarith
      · have hnotL : ¬ L.Nodup := by
          intro hLnd
          apply hnd
          rw [List.nodup_append]
          refine ⟨hLnd, List.nodup_singleton y, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          intro heq
          subst heq
          exact hy ha
        obtain ⟨L₁, z, L₂, L₃, rfl⟩ := exists_dup_split hnotL
        have h1 : (L₁ ++ z :: L₃).length ≤ k := by simp at hL ⊢; omega
        obtain ⟨L', hL'nd, hL'le⟩ := ih (L₁ ++ z :: L₃) y h1
        refine ⟨L', hL'nd, ?_⟩
        have hsplit : (L₁ ++ z :: L₂ ++ z :: L₃) ++ [y] =
            L₁ ++ z :: L₂ ++ z :: (L₃ ++ [y]) := by simp
        have hsplit2 : L₁ ++ z :: (L₃ ++ [y]) = (L₁ ++ z :: L₃) ++ [y] := by simp
        rw [hsplit, walkWeightFrom_dup W f₀ r₀ L₁ z L₂ (L₃ ++ [y]), hsplit2]
        have hcyc := nonneg_closed_walk W f₀ hf₀ L₂.length z L₂ le_rfl
        linarith

end ResidualWalks

section BellmanFordAndDuals

variable {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
variable {r₀ : Fin (n + 1)} (f₀ : LeftAfter r₀ → Fin m)

noncomputable def dp : ℕ → Fin (n + 1) → ℝ
  | 0, a => if h : a = r₀ then 0 else stepCost W f₀ r₀ ⟨a, h⟩
  | k + 1, a => if h : a = r₀ then 0 else
      Finset.univ.inf' Finset.univ_nonempty
        (fun x : Fin (n + 1) => dp k x + stepCost W f₀ x ⟨a, h⟩)

lemma dp_root (k : ℕ) : dp W f₀ k r₀ = 0 := by
  cases k <;> simp [dp]

lemma dp_le_walkWeightFrom :
    ∀ (k : ℕ) (y : LeftAfter r₀) (L : List (LeftAfter r₀)),
      L.length ≤ k →
      dp W f₀ k y.val ≤ walkWeightFrom W f₀ r₀ (L ++ [y]) := by
  intro k
  induction k with
  | zero =>
    intro y L hL
    cases L with
    | nil =>
      simp [dp, y.property, walkWeightFrom]
    | cons _ _ => simp at hL
  | succ k ih =>
    intro y L hL
    simp only [dp, y.property, ↓reduceDIte]
    cases hLnil : L.reverse with
    | nil =>
      have hL0 : L = [] := List.reverse_eq_nil_iff.mp hLnil
      subst hL0
      have hle := Finset.inf'_le (fun x : Fin (n + 1) => dp W f₀ k x + stepCost W f₀ x y)
        (Finset.mem_univ r₀)
      rw [dp_root, zero_add] at hle
      simpa only [List.nil_append, walkWeightFrom, add_zero] using hle
    | cons z zs =>
      have hLrev : L = zs.reverse ++ [z] := by
        have h := congrArg List.reverse hLnil
        simpa using h
      subst hLrev
      have hlen : zs.reverse.length ≤ k := by simp at hL ⊢; omega
      have hle1 := Finset.inf'_le (fun x : Fin (n + 1) => dp W f₀ k x + stepCost W f₀ x y)
        (Finset.mem_univ z.val)
      have hle2 := ih z zs.reverse hlen
      have hsplit : (zs.reverse ++ [z]) ++ [y] = zs.reverse ++ z :: [y] := by simp
      rw [hsplit, walkWeightFrom_append]
      simp only [walkWeightFrom, add_zero]
      linarith

lemma exists_walk_eq_dp :
    ∀ (k : ℕ) (y : LeftAfter r₀),
      ∃ L : List (LeftAfter r₀), dp W f₀ k y.val = walkWeightFrom W f₀ r₀ (L ++ [y]) := by
  intro k
  induction k with
  | zero =>
    intro y
    exact ⟨[], by simp [dp, y.property, walkWeightFrom]⟩
  | succ k ih =>
    intro y
    simp only [dp, y.property, ↓reduceDIte]
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun x : Fin (n + 1) => dp W f₀ k x + stepCost W f₀ x y)
    rw [hx]
    by_cases hxr : x = r₀
    · subst hxr
      exact ⟨[], by simp [dp_root, walkWeightFrom]⟩
    · obtain ⟨L, hL⟩ := ih ⟨x, hxr⟩
      refine ⟨L ++ [⟨x, hxr⟩], ?_⟩
      have hsplit : (L ++ [⟨x, hxr⟩]) ++ [y] = L ++ ⟨x, hxr⟩ :: [y] := by simp
      rw [hsplit, walkWeightFrom_append]
      simp only [walkWeightFrom, add_zero]
      linarith

noncomputable def distPot (a : Fin (n + 1)) : ℝ := dp W f₀ n a

lemma distPot_root : distPot W f₀ r₀ = 0 := dp_root W f₀ n

lemma distPot_triangle {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀)
    (x : Fin (n + 1)) (y : LeftAfter r₀) :
    distPot W f₀ y.val ≤ distPot W f₀ x + stepCost W f₀ x y := by
  unfold distPot
  by_cases hxr : x = r₀
  · subst hxr
    rw [dp_root, zero_add]
    have h := dp_le_walkWeightFrom W f₀ n y [] (Nat.zero_le n)
    simpa [walkWeightFrom] using h
  · obtain ⟨L, hL⟩ := exists_walk_eq_dp W f₀ n ⟨x, hxr⟩
    let x' : LeftAfter r₀ := ⟨x, hxr⟩
    obtain ⟨L', hL'nd, hL'le⟩ := shorten_walk W f₀ hf₀ (L ++ [x']).length
      (L ++ [x']) y le_rfl
    have hcard : (L' ++ [y]).length ≤ n := by
      have h1 : (L' ++ [y]).length ≤ Fintype.card (LeftAfter r₀) :=
        hL'nd.length_le_card
      simpa [card_leftAfter] using h1
    have hlen : L'.length ≤ n := by simp at hcard; omega
    have hdp := dp_le_walkWeightFrom W f₀ n y L' hlen
    have hsplit : (L ++ [x']) ++ [y] = L ++ x' :: [y] := by simp
    rw [hsplit, walkWeightFrom_append W f₀ r₀ L x' [y]] at hL'le
    simp only [walkWeightFrom, add_zero] at hL'le
    linarith

noncomputable def uPot (a : Fin (n + 1)) : ℝ := - distPot W f₀ a

noncomputable def vPot (b : Fin m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Fin (n + 1) => distPot W f₀ a + W a b)

def tightRel (a : Fin (n + 1)) (b : Fin m) : Prop :=
  uPot W f₀ a + vPot W f₀ b = W a b

lemma uPot_add_vPot_le (a : Fin (n + 1)) (b : Fin m) :
    uPot W f₀ a + vPot W f₀ b ≤ W a b := by
  unfold uPot vPot
  have h := Finset.inf'_le (fun x : Fin (n + 1) => distPot W f₀ x + W x b) (Finset.mem_univ a)
  linarith

lemma tightRel_of_f₀ {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀) (y : LeftAfter r₀) :
    tightRel W f₀ y.val (f₀ y) := by
  unfold tightRel
  apply le_antisymm (uPot_add_vPot_le W f₀ y.val (f₀ y))
  unfold uPot vPot
  have hle : distPot W f₀ y.val + W y.val (f₀ y) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun x : Fin (n + 1) => distPot W f₀ x + W x (f₀ y)) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun x _ => ?_
    have htri := distPot_triangle W f₀ hf₀ x y
    unfold stepCost at htri
    linarith
  linarith

lemma tightRel_of_step_eq {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀)
    (x : Fin (n + 1)) (y : LeftAfter r₀)
    (hstep : distPot W f₀ y.val = distPot W f₀ x + stepCost W f₀ x y) :
    tightRel W f₀ x (f₀ y) := by
  have hty := tightRel_of_f₀ W f₀ hf₀ y
  unfold tightRel uPot at hty ⊢
  unfold stepCost at hstep
  linarith

end BellmanFordAndDuals

section TightGraphTree

variable {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
variable {r₀ : Fin (n + 1)} (f₀ : LeftAfter r₀ → Fin m)

def tightGraph : SimpleGraph (Fin (n + 1) ⊕ Fin m) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl a, Sum.inr b => tightRel W f₀ a b
    | _, _ => False

lemma tightGraph_adj_inl_inr (a : Fin (n + 1)) (b : Fin m) :
    (tightGraph W f₀).Adj (Sum.inl a) (Sum.inr b) ↔ tightRel W f₀ a b := by
  simp [tightGraph, SimpleGraph.fromRel_adj]

lemma tightGraph_adj_inr_inl (b : Fin m) (a : Fin (n + 1)) :
    (tightGraph W f₀).Adj (Sum.inr b) (Sum.inl a) ↔ tightRel W f₀ a b := by
  simp [tightGraph, SimpleGraph.fromRel_adj]

lemma not_tightGraph_adj_inl_inl (a₁ a₂ : Fin (n + 1)) :
    ¬ (tightGraph W f₀).Adj (Sum.inl a₁) (Sum.inl a₂) := by
  simp [tightGraph, SimpleGraph.fromRel_adj]

lemma not_tightGraph_adj_inr_inr (b₁ b₂ : Fin m) :
    ¬ (tightGraph W f₀).Adj (Sum.inr b₁) (Sum.inr b₂) := by
  simp [tightGraph, SimpleGraph.fromRel_adj]

lemma cyclicSuccessor_bijective {k : ℕ} : Function.Bijective (@cyclicSuccessor k) := by
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  have hval : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi' : i.val + 1 < k <;> by_cases hj' : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval
    omega
  · have hje : j.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt hi', hje, Nat.mod_self] at hval
    omega
  · have hie : i.val + 1 = k := by omega
    rw [hie, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval
    omega
  · omega

lemma tightGraph_walk_parity {a₀ : Fin (n + 1)} {w : Fin (n + 1) ⊕ Fin m}
    (p : (tightGraph W f₀).Walk (Sum.inl a₀) w) :
    ∀ j ≤ p.length,
      (Even j → ∃ a, p.getVert j = Sum.inl a) ∧
      (Odd j → ∃ b, p.getVert j = Sum.inr b) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨a₀, by simp⟩, fun h => absurd h (by simp)⟩
  | succ j ih =>
    intro hj
    have hjlt : j < p.length := by omega
    have hadj := p.adj_getVert_succ hjlt
    obtain ⟨heven, hodd⟩ := ih (by omega)
    constructor
    · intro hje
      have hjodd : Odd j := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hje)
      obtain ⟨b, hb⟩ := hodd hjodd
      rw [hb] at hadj
      cases hnext : p.getVert (j + 1) with
      | inl a => exact ⟨a, rfl⟩
      | inr b' =>
        rw [hnext] at hadj
        exact absurd hadj (not_tightGraph_adj_inr_inr W f₀ b b')
    · intro hjodd
      have hjeven : Even j := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hjodd)
      obtain ⟨a, ha⟩ := heven hjeven
      rw [ha] at hadj
      cases hnext : p.getVert (j + 1) with
      | inr b => exact ⟨b, rfl⟩
      | inl a' =>
        rw [hnext] at hadj
        exact absurd hadj (not_tightGraph_adj_inl_inl W f₀ a a')

lemma tightGraph_isAcyclic (hW : GenericWeights W) :
    (tightGraph W f₀).IsAcyclic := by
  classical
  intro v c hc
  have hcyc_inl : ∃ (a₀ : Fin (n + 1)) (c' : (tightGraph W f₀).Walk (Sum.inl a₀) (Sum.inl a₀)),
      c'.IsCycle := by
    cases v with
    | inl a₀ => exact ⟨a₀, c, hc⟩
    | inr b₀ =>
      cases c with
      | nil => exact absurd rfl hc.isCircuit.ne_nil
      | @cons _ y _ hadj rest =>
        cases y with
        | inr b₁ => exact absurd hadj (not_tightGraph_adj_inr_inr W f₀ b₀ b₁)
        | inl a₀ =>
          have hmem : Sum.inl a₀ ∈ (SimpleGraph.Walk.cons hadj rest).support := by simp
          exact ⟨a₀, (SimpleGraph.Walk.cons hadj rest).rotate (Sum.inl a₀) hmem,
            hc.rotate hmem⟩
  obtain ⟨a₀, c', hc'⟩ := hcyc_inl
  have heven_len : Even c'.length := by
    by_contra hnot
    have hodd : Odd c'.length := Nat.not_even_iff_odd.mp hnot
    obtain ⟨b, hb⟩ := (tightGraph_walk_parity W f₀ c' c'.length le_rfl).2 hodd
    rw [SimpleGraph.Walk.getVert_length] at hb
    exact Sum.inl_ne_inr hb
  obtain ⟨k, hk_len⟩ := heven_len
  have hlen_eq : c'.length = 2 * k := by omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 1 := by omega
    interval_cases k
    · have h0 : c'.length = 0 := by omega
      cases c' with
      | nil => exact hc'.isCircuit.ne_nil rfl
      | cons _ _ => simp at h0
    · have h2 : c'.length = 2 := by omega
      cases c' with
      | nil => simp at h2
      | cons h₁ p₁ =>
        cases p₁ with
        | nil => simp at h2
        | cons h₂ p₂ =>
          cases p₂ with
          | nil =>
            have hnd := hc'.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
              List.nodup_cons, List.mem_singleton] at hnd
            exact hnd.1 Sym2.eq_swap
          | cons _ _ => simp at h2
  have ha_ex : ∀ i : Fin k, ∃ a : Fin (n + 1), c'.getVert (2 * i.val) = Sum.inl a := by
    intro i
    exact (tightGraph_walk_parity W f₀ c' (2 * i.val) (by omega)).1 (even_two_mul i.val)
  have hb_ex : ∀ i : Fin k, ∃ b : Fin m, c'.getVert (2 * i.val + 1) = Sum.inr b := by
    intro i
    exact (tightGraph_walk_parity W f₀ c' (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
  choose a ha using ha_ex
  choose b hb using hb_ex
  have ha_succ : ∀ i : Fin k, c'.getVert (2 * i.val + 2) = Sum.inl (a (cyclicSuccessor i)) := by
    intro i
    by_cases hlt : i.val + 1 < k
    · have hcs : (cyclicSuccessor i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
      have h2 : 2 * i.val + 2 = 2 * (cyclicSuccessor i).val := by omega
      rw [h2, ha]
    · have heq : i.val + 1 = k := by omega
      have hcs : (cyclicSuccessor i).val = 0 := by
        simp [cyclicSuccessor, heq]
      have h2 : 2 * i.val + 2 = c'.length := by omega
      rw [h2, SimpleGraph.Walk.getVert_length]
      have h0 := ha (cyclicSuccessor i)
      rw [hcs] at h0
      simpa using h0
  have htail_len : c'.support.tail.length = 2 * k := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, hlen_eq]
    omega
  have htail_get : ∀ t (ht : t < 2 * k),
      c'.support.tail[t]'(by omega) = c'.getVert (t + 1) := by
    intro t ht
    rw [List.getElem_tail]
    exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hi : 2 * i.val < c'.support.tail.length := by omega
    have hj : 2 * j.val < c'.support.tail.length := by omega
    have heq : c'.support.tail[2 * i.val]'hi = c'.support.tail[2 * j.val]'hj := by
      rw [htail_get (2 * i.val) (by omega), htail_get (2 * j.val) (by omega), hb i, hb j, hij]
    have hidx := (List.Nodup.getElem_inj_iff hc'.support_nodup).mp heq
    exact Fin.ext (by omega)
  have ha_comp_inj : Function.Injective (a ∘ cyclicSuccessor) := by
    intro i j hij
    have hi : 2 * i.val + 1 < c'.support.tail.length := by omega
    have hj : 2 * j.val + 1 < c'.support.tail.length := by omega
    have heq : c'.support.tail[2 * i.val + 1]'hi = c'.support.tail[2 * j.val + 1]'hj := by
      rw [htail_get (2 * i.val + 1) (by omega), htail_get (2 * j.val + 1) (by omega)]
      simpa [ha_succ] using hij
    have hidx := (List.Nodup.getElem_inj_iff hc'.support_nodup).mp heq
    exact Fin.ext (by omega)
  have ha_inj : Function.Injective a := by
    intro i j hij
    obtain ⟨i', rfl⟩ := cyclicSuccessor_bijective.2 i
    obtain ⟨j', rfl⟩ := cyclicSuccessor_bijective.2 j
    exact congrArg cyclicSuccessor (ha_comp_inj hij)
  have htight1 : ∀ i : Fin k, uPot W f₀ (a i) + vPot W f₀ (b i) = W (a i) (b i) := by
    intro i
    have hadj := c'.adj_getVert_succ (i := 2 * i.val) (by omega)
    rw [ha i, hb i, tightGraph_adj_inl_inr] at hadj
    exact hadj
  have htight2 : ∀ i : Fin k,
      uPot W f₀ (a (cyclicSuccessor i)) + vPot W f₀ (b i) = W (a (cyclicSuccessor i)) (b i) := by
    intro i
    have hadj := c'.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
    rw [hb i, ha_succ i, tightGraph_adj_inr_inl] at hadj
    exact hadj
  have hsum_eq : (∑ i : Fin k, W (a i) (b i)) =
      ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i) := by
    have h1 : (∑ i : Fin k, W (a i) (b i)) =
        (∑ i : Fin k, uPot W f₀ (a i)) + ∑ i : Fin k, vPot W f₀ (b i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (htight1 i).symm
    have h2 : (∑ i : Fin k, W (a (cyclicSuccessor i)) (b i)) =
        (∑ i : Fin k, uPot W f₀ (a (cyclicSuccessor i))) + ∑ i : Fin k, vPot W f₀ (b i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (htight2 i).symm
    have hperm : (∑ i : Fin k, uPot W f₀ (a (cyclicSuccessor i))) =
        ∑ i : Fin k, uPot W f₀ (a i) :=
      Equiv.sum_comp (Equiv.ofBijective cyclicSuccessor cyclicSuccessor_bijective)
        (fun i => uPot W f₀ (a i))
    rw [h1, h2, hperm]
  exact hW k hk2 ⟨a, ha_inj⟩ ⟨b, hb_inj⟩ hsum_eq

def walkEnd (x : Fin (n + 1)) : List (LeftAfter r₀) → Fin (n + 1)
  | [] => x
  | y :: ys => walkEnd y.val ys

lemma walkEnd_append_singleton (x : Fin (n + 1)) (L : List (LeftAfter r₀)) (y : LeftAfter r₀) :
    walkEnd x (L ++ [y]) = y.val := by
  induction L generalizing x with
  | nil => rfl
  | cons z zs ih => exact ih z.val

lemma distPot_walkEnd_le {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀)
    (x : Fin (n + 1)) (M : List (LeftAfter r₀)) :
    distPot W f₀ (walkEnd x M) ≤ distPot W f₀ x + walkWeightFrom W f₀ x M := by
  induction M generalizing x with
  | nil => simp [walkEnd, walkWeightFrom]
  | cons q M' ih =>
    simp only [walkEnd, walkWeightFrom]
    have h1 := distPot_triangle W f₀ hf₀ x q
    have h2 := ih q.val
    linarith

lemma tight_walk_props {β : Fin m → ℕ} (hf₀ : IsOptimal W β f₀)
    (x : Fin (n + 1)) (M : List (LeftAfter r₀))
    (heq : distPot W f₀ (walkEnd x M) = distPot W f₀ x + walkWeightFrom W f₀ x M) :
    (tightGraph W f₀).Reachable (Sum.inl x) (Sum.inl (walkEnd x M)) ∧
    ∀ P : Fin (n + 1) → Prop, ¬ P x → P (walkEnd x M) →
      ∃ (p : Fin (n + 1)) (q : LeftAfter r₀), ¬ P p ∧ P q.val ∧ tightRel W f₀ p (f₀ q) := by
  induction M generalizing x with
  | nil =>
    simp only [walkEnd]
    exact ⟨SimpleGraph.Reachable.refl _, fun _ hnx hx => absurd hx hnx⟩
  | cons q M' ih =>
    simp only [walkEnd, walkWeightFrom] at heq ⊢
    have htri := distPot_triangle W f₀ hf₀ x q
    have hrest_le := distPot_walkEnd_le W f₀ hf₀ q.val M'
    have hstep : distPot W f₀ q.val = distPot W f₀ x + stepCost W f₀ x q := by linarith
    have hrest : distPot W f₀ (walkEnd q.val M') =
        distPot W f₀ q.val + walkWeightFrom W f₀ q.val M' := by linarith
    have htight_xq : tightRel W f₀ x (f₀ q) := tightRel_of_step_eq W f₀ hf₀ x q hstep
    have htight_qq : tightRel W f₀ q.val (f₀ q) := tightRel_of_f₀ W f₀ hf₀ q
    obtain ⟨hreach', hpred'⟩ := ih q.val hrest
    constructor
    · have h1 : (tightGraph W f₀).Adj (Sum.inl x) (Sum.inr (f₀ q)) :=
        (tightGraph_adj_inl_inr W f₀ x (f₀ q)).mpr htight_xq
      have h2 : (tightGraph W f₀).Adj (Sum.inr (f₀ q)) (Sum.inl q.val) :=
        (tightGraph_adj_inr_inl W f₀ (f₀ q) q.val).mpr htight_qq
      exact (h1.reachable.trans h2.reachable).trans hreach'
    · intro P hnx hPend
      by_cases hPq : P q.val
      · exact ⟨x, q, hnx, hPq, htight_xq⟩
      · exact hpred' P hPq hPend

lemma tightGraph_connected {β : Fin m → ℕ} (hβ : ∀ b : Fin m, 0 < β b)
    (hf₀ : IsOptimal W β f₀) :
    (tightGraph W f₀).Connected := by
  have hreach_inl : ∀ a : Fin (n + 1), (tightGraph W f₀).Reachable (Sum.inl r₀) (Sum.inl a) := by
    intro a
    by_cases har : a = r₀
    · subst har; exact SimpleGraph.Reachable.refl _
    · obtain ⟨L, hL⟩ := exists_walk_eq_dp W f₀ n ⟨a, har⟩
      have heq : distPot W f₀ (walkEnd r₀ (L ++ [⟨a, har⟩])) =
          distPot W f₀ r₀ + walkWeightFrom W f₀ r₀ (L ++ [⟨a, har⟩]) := by
        rw [walkEnd_append_singleton, distPot_root, zero_add]
        exact hL
      have hr := (tight_walk_props W f₀ hf₀ r₀ (L ++ [⟨a, har⟩]) heq).1
      rwa [walkEnd_append_singleton] at hr
  have hreach_all : ∀ v : Fin (n + 1) ⊕ Fin m, (tightGraph W f₀).Reachable (Sum.inl r₀) v := by
    intro v
    cases v with
    | inl a => exact hreach_inl a
    | inr b =>
      have hne : ({a : LeftAfter r₀ | f₀ a = b} : Set (LeftAfter r₀)).Nonempty := by
        have hpos : 0 < ({a : LeftAfter r₀ | f₀ a = b} : Set (LeftAfter r₀)).ncard := by
          rw [hf₀.1 b]
          exact hβ b
        exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨y, hy⟩ := hne
      have hadj : (tightGraph W f₀).Adj (Sum.inl y.val) (Sum.inr b) := by
        rw [tightGraph_adj_inl_inr, ← hy]
        exact tightRel_of_f₀ W f₀ hf₀ y
      exact (hreach_inl y.val).trans hadj.reachable
  refine ⟨fun u v => (hreach_all u).symm.trans (hreach_all v)⟩

lemma tightGraph_isTree {β : Fin m → ℕ} (hβ : ∀ b : Fin m, 0 < β b)
    (hW : GenericWeights W) (hf₀ : IsOptimal W β f₀) :
    (tightGraph W f₀).IsTree :=
  ⟨tightGraph_connected W f₀ hβ hf₀, tightGraph_isAcyclic W f₀ hW⟩

lemma degree_inr_ge {β : Fin m → ℕ} (hβ : ∀ b : Fin m, 0 < β b)
    (hf₀ : IsOptimal W β f₀) (b : Fin m) :
    β b + 1 ≤ ((tightGraph W f₀).neighborSet (Sum.inr b)).ncard := by
  classical
  let P : Fin (n + 1) → Prop := fun a => ∃ h : a ≠ r₀, f₀ ⟨a, h⟩ = b
  have hne : ({a : LeftAfter r₀ | f₀ a = b} : Set (LeftAfter r₀)).Nonempty := by
    have hpos : 0 < ({a : LeftAfter r₀ | f₀ a = b} : Set (LeftAfter r₀)).ncard := by
      rw [hf₀.1 b]
      exact hβ b
    exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨L, hL⟩ := exists_walk_eq_dp W f₀ n y
  have heq : distPot W f₀ (walkEnd r₀ (L ++ [y])) =
      distPot W f₀ r₀ + walkWeightFrom W f₀ r₀ (L ++ [y]) := by
    rw [walkEnd_append_singleton, distPot_root, zero_add]
    exact hL
  have hnPr₀ : ¬ P r₀ := fun ⟨h, _⟩ => h rfl
  have hPy : P (walkEnd r₀ (L ++ [y])) := by
    rw [walkEnd_append_singleton]
    exact ⟨y.property, hy⟩
  obtain ⟨p, q, hnPp, hPq, htight_pq⟩ :=
    (tight_walk_props W f₀ hf₀ r₀ (L ++ [y]) heq).2 P hnPr₀ hPy
  have hfq : f₀ q = b := by
    obtain ⟨hq, hfq⟩ := hPq
    exact hfq
  rw [hfq] at htight_pq
  let S : Finset (Fin (n + 1) ⊕ Fin m) :=
    (Finset.univ.filter (fun a : LeftAfter r₀ => f₀ a = b)).image (fun a => Sum.inl a.val)
  have hScard : S.card = β b := by
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => Subtype.ext (Sum.inl.inj h))]
    exact (hasCapacities_iff_card_filter β f₀).mp hf₀.1 b
  have hp_not_mem : Sum.inl p ∉ S := by
    intro hmem
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨a, hab, hpa⟩ := hmem
    have hpa' : a.val = p := Sum.inl.inj hpa
    have ha_eq : (⟨p, hpa' ▸ a.property⟩ : LeftAfter r₀) = a := Subtype.ext hpa'.symm
    exact hnPp ⟨hpa' ▸ a.property, by rw [ha_eq]; exact hab⟩
  have hsub : insert (Sum.inl p) S ⊆ (tightGraph W f₀).neighborFinset (Sum.inr b) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact (tightGraph_adj_inr_inl W f₀ b p).mpr htight_pq
    · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
      obtain ⟨a, hab, rfl⟩ := hvS
      rw [tightGraph_adj_inr_inl, ← hab]
      exact tightRel_of_f₀ W f₀ hf₀ a
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hp_not_mem, hScard] at hle
  rw [Set.ncard_eq_toFinset_card']
  simpa [SimpleGraph.neighborFinset] using hle

lemma card_edgeFinset_eq_sum_degree_inr [DecidableRel (tightGraph W f₀).Adj] :
    (tightGraph W f₀).edgeFinset.card =
      ∑ b : Fin m, ((tightGraph W f₀).neighborFinset (Sum.inr b)).card := by
  classical
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij
    (fun (p : Σ _ : Fin m, Fin (n + 1) ⊕ Fin m) _ => s(p.2, Sum.inr p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset]
    exact hp.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and]
      at hp₁ hp₂
    cases hv1 : p₁.2 with
    | inr b₁' =>
      rw [hv1] at hp₁
      exact absurd hp₁ (not_tightGraph_adj_inr_inr W f₀ p₁.1 b₁')
    | inl a₁ =>
      cases hv2 : p₂.2 with
      | inr b₂' =>
        rw [hv2] at hp₂
        exact absurd hp₂ (not_tightGraph_adj_inr_inr W f₀ p₂.1 b₂')
      | inl a₂ =>
        rw [hv1, hv2] at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨h1, _⟩
        · have hb' : p₁.1 = p₂.1 := Sum.inr.inj hb
          cases p₁; cases p₂
          simp only at hb' hv1 hv2 ha
          subst hb'
          congr
          rw [hv1, hv2, ha]
        · exact absurd h1 Sum.inl_ne_inr
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (tightGraph W f₀).Adj x y := he
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact absurd hadj (not_tightGraph_adj_inl_inl W f₀ a a')
        | inr b =>
          refine ⟨⟨b, Sum.inl a⟩, ?_, rfl⟩
          simp [SimpleGraph.mem_neighborFinset, hadj.symm]
      | inr b =>
        cases y with
        | inr b' => exact absurd hadj (not_tightGraph_adj_inr_inr W f₀ b b')
        | inl a =>
          refine ⟨⟨b, Sum.inl a⟩, ?_, Sym2.eq_swap⟩
          simp [SimpleGraph.mem_neighborFinset, hadj]

lemma degree_inr_eq {β : Fin m → ℕ} (hβ : ∀ b : Fin m, 0 < β b)
    (hsum : ∑ b : Fin m, β b = n) (hW : GenericWeights W) (hf₀ : IsOptimal W β f₀) :
    ∀ b : Fin m, ((tightGraph W f₀).neighborSet (Sum.inr b)).ncard = β b + 1 := by
  classical
  have htree := tightGraph_isTree W f₀ hβ hW hf₀
  have hedge := htree.card_edgeFinset
  have hVcard : Fintype.card (Fin (n + 1) ⊕ Fin m) = n + 1 + m := by
    simp [Fintype.card_sum]
  have hedge_card : (tightGraph W f₀).edgeFinset.card = n + m := by omega
  have hsum_deg : ∑ b : Fin m, ((tightGraph W f₀).neighborFinset (Sum.inr b)).card =
      ∑ b : Fin m, (β b + 1) := by
    rw [← card_edgeFinset_eq_sum_degree_inr W f₀, hedge_card, Finset.sum_add_distrib, hsum]
    simp
  have hle : ∀ b ∈ (Finset.univ : Finset (Fin m)),
      β b + 1 ≤ ((tightGraph W f₀).neighborFinset (Sum.inr b)).card := by
    intro b _
    have h := degree_inr_ge W f₀ hβ hf₀ b
    rw [Set.ncard_eq_toFinset_card'] at h
    simpa [SimpleGraph.neighborFinset] using h
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_deg.symm
  intro b
  rw [Set.ncard_eq_toFinset_card']
  have hb := heq b (Finset.mem_univ b)
  simpa [SimpleGraph.neighborFinset] using hb.symm

end TightGraphTree

section TreeOrientationAndUnion

variable {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
variable {r₀ : Fin (n + 1)} (f₀ : LeftAfter r₀ → Fin m)

def IsParent (r : Fin (n + 1)) (x y : Fin (n + 1) ⊕ Fin m) : Prop :=
  (tightGraph W f₀).Adj x y ∧
    ∃ p : (tightGraph W f₀).Walk y (Sum.inl r), p.IsPath ∧ x ∉ p.support

lemma existsUnique_isParent (htree : (tightGraph W f₀).IsTree)
    (r : Fin (n + 1)) {x : Fin (n + 1) ⊕ Fin m} (hx : x ≠ Sum.inl r) :
    ∃! y, IsParent W f₀ r x y := by
  obtain ⟨p, hp, huniq⟩ := htree.existsUnique_path x (Sum.inl r)
  cases p with
  | nil => exact absurd rfl hx
  | @cons _ y _ hadj rest =>
    have hrest : rest.IsPath := hp.of_cons
    have hxnot : x ∉ rest.support := by
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    refine ⟨y, ⟨hadj, rest, hrest, hxnot⟩, ?_⟩
    intro y' ⟨hadj', rest', hrest', hxnot'⟩
    have hp' : (SimpleGraph.Walk.cons hadj' rest').IsPath := hrest'.cons hxnot'
    have h1 := huniq (SimpleGraph.Walk.cons hadj' rest') hp'
    cases h1
    rfl

lemma not_isParent_root (htree : (tightGraph W f₀).IsTree)
    (r : Fin (n + 1)) (y : Fin (n + 1) ⊕ Fin m) :
    ¬ IsParent W f₀ r (Sum.inl r) y := by
  intro ⟨hadj, rest, hrest, hnot⟩
  obtain ⟨_, _, huniq⟩ := htree.existsUnique_path (Sum.inl r) (Sum.inl r)
  have h1 := huniq (SimpleGraph.Walk.cons hadj rest) (hrest.cons hnot)
  have h2 := huniq SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
  have heq := h1.trans h2.symm
  cases heq

lemma isParent_asymm (htree : (tightGraph W f₀).IsTree)
    (r : Fin (n + 1)) {x y : Fin (n + 1) ⊕ Fin m}
    (hxy : IsParent W f₀ r x y) : ¬ IsParent W f₀ r y x := by
  intro hyx
  obtain ⟨_, p, hp, hxnot⟩ := hxy
  obtain ⟨hadj', q, hq, hynot⟩ := hyx
  obtain ⟨_, _, huniq⟩ := htree.existsUnique_path y (Sum.inl r)
  have h1 := huniq p hp
  have h2 := huniq (SimpleGraph.Walk.cons hadj' q) (hq.cons hynot)
  have heq : p = SimpleGraph.Walk.cons hadj' q := h1.trans h2.symm
  have hxmem : x ∈ (SimpleGraph.Walk.cons hadj' q).support := by
    simp
  rw [← heq] at hxmem
  exact hxnot hxmem

lemma isParent_or_symm (htree : (tightGraph W f₀).IsTree)
    (r : Fin (n + 1)) {x y : Fin (n + 1) ⊕ Fin m}
    (hadj : (tightGraph W f₀).Adj x y) :
    IsParent W f₀ r x y ∨ IsParent W f₀ r y x := by
  classical
  obtain ⟨p, hp, _⟩ := htree.existsUnique_path y (Sum.inl r)
  by_cases hx : x ∈ p.support
  · right
    refine ⟨hadj.symm, p.dropUntil x hx, hp.dropUntil hx, ?_⟩
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact absurd hx hadj.ne
    | @cons _ z _ hadj' rest =>
      have hne : x ≠ y := hadj.ne
      have hx' : x ∈ rest.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        exact hx.resolve_left hne
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hdrop : (SimpleGraph.Walk.cons hadj' rest).dropUntil x hx = rest.dropUntil x hx' := by
        simp [SimpleGraph.Walk.dropUntil, hne.symm]
      rw [hdrop]
      intro hmem
      exact hnd.1 (SimpleGraph.Walk.support_dropUntil_subset_support rest hx' hmem)
  · left
    exact ⟨hadj, p, hp, hx⟩

lemma exists_treeAssign (htree : (tightGraph W f₀).IsTree) (r : Fin (n + 1)) :
    ∃ f : LeftAfter r → Fin m, ∀ a : LeftAfter r, IsParent W f₀ r (Sum.inl a.val) (Sum.inr (f a)) := by
  have h1 : ∀ a : LeftAfter r, ∃ b : Fin m, IsParent W f₀ r (Sum.inl a.val) (Sum.inr b) := by
    intro a
    have hne : (Sum.inl a.val : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl r :=
      fun h => a.property (Sum.inl.inj h)
    obtain ⟨y, hy, _⟩ := existsUnique_isParent W f₀ htree r hne
    cases y with
    | inl a' => exact absurd hy.1 (not_tightGraph_adj_inl_inl W f₀ a.val a')
    | inr b => exact ⟨b, hy⟩
  exact Classical.axiomOfChoice h1

lemma hasCapacities_of_isParent (htree : (tightGraph W f₀).IsTree)
    {β : Fin m → ℕ}
    (hdeg : ∀ b : Fin m, ((tightGraph W f₀).neighborSet (Sum.inr b)).ncard = β b + 1)
    (r : Fin (n + 1)) (f : LeftAfter r → Fin m)
    (hf : ∀ a : LeftAfter r, IsParent W f₀ r (Sum.inl a.val) (Sum.inr (f a))) :
    HasCapacities β f := by
  classical
  intro b
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_isParent W f₀ htree r (Sum.inr_ne_inl (a := r) (b := b))
  have hz_mem : z ∈ (tightGraph W f₀).neighborSet (Sum.inr b) := hz.1
  have hcard_diff : ((tightGraph W f₀).neighborSet (Sum.inr b) \ {z}).ncard = β b := by
    rw [Set.ncard_sdiff_singleton_of_mem hz_mem, hdeg b]
    omega
  rw [← hcard_diff]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun a _ => Sum.inl a.val) ?_ ?_ ?_
  · intro a ha
    have hab : f a = b := by simpa using ha
    have hpar : IsParent W f₀ r (Sum.inl a.val) (Sum.inr b) := hab ▸ hf a
    simp only [Set.mem_toFinset, Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨hpar.1.symm, ?_⟩
    intro heq
    subst heq
    exact isParent_asymm W f₀ htree r hpar hz
  · intro a₁ _ a₂ _ h
    exact Subtype.ext (Sum.inl.inj h)
  · intro v hv
    simp only [Set.mem_toFinset, Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      at hv
    obtain ⟨hadj, hvz⟩ := hv
    cases v with
    | inr b' => exact absurd hadj (not_tightGraph_adj_inr_inr W f₀ b b')
    | inl a =>
      have har : a ≠ r := by
        intro heq
        subst a
        have hpar_r : IsParent W f₀ r (Sum.inr b) (Sum.inl r) :=
          ⟨hadj, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
        exact hvz (hz_uniq (Sum.inl r) hpar_r)
      have hnot_par : ¬ IsParent W f₀ r (Sum.inr b) (Sum.inl a) :=
        fun h => hvz (hz_uniq (Sum.inl a) h)
      have hpar_ab : IsParent W f₀ r (Sum.inl a) (Sum.inr b) :=
        (isParent_or_symm W f₀ htree r hadj.symm).resolve_right hnot_par
      have hfa : f ⟨a, har⟩ = b := by
        have hne : (Sum.inl a : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl r :=
          fun h => har (Sum.inl.inj h)
        obtain ⟨_, _, huniq⟩ := existsUnique_isParent W f₀ htree r hne
        have heq := (huniq (Sum.inr (f ⟨a, har⟩)) (hf ⟨a, har⟩)).trans
          (huniq (Sum.inr b) hpar_ab).symm
        exact Sum.inr.inj heq
      exact ⟨⟨a, har⟩, by simpa using hfa, rfl⟩

noncomputable def dualConst (β : Fin m → ℕ) : ℝ :=
  (∑ a : Fin (n + 1), uPot W f₀ a) + ∑ b : Fin m, (β b : ℝ) * vPot W f₀ b

lemma sum_uPot_add_vPot {β : Fin m → ℕ} {r : Fin (n + 1)}
    (g : LeftAfter r → Fin m) (hg : HasCapacities β g) :
    (∑ a : LeftAfter r, (uPot W f₀ a.val + vPot W f₀ (g a))) =
      dualConst W f₀ β - uPot W f₀ r := by
  classical
  rw [Finset.sum_add_distrib]
  have hu : (∑ a : LeftAfter r, uPot W f₀ a.val) + uPot W f₀ r =
      ∑ a : Fin (n + 1), uPot W f₀ a := by
    have h1 : (∑ a : LeftAfter r, uPot W f₀ a.val) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => a ≠ r), uPot W f₀ a := by
      refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
      · intro a _; simp [a.property]
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
      · intro a _; rfl
    rw [h1]
    have h2 : Finset.univ.filter (fun a : Fin (n + 1) => a ≠ r) = Finset.univ.erase r := by
      ext a; simp [and_comm]
    rw [h2, Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hv : (∑ a : LeftAfter r, vPot W f₀ (g a)) =
      ∑ b : Fin m, (β b : ℝ) * vPot W f₀ b := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcard : (Finset.univ.filter (fun a : LeftAfter r => g a = b)).card = β b :=
      (hasCapacities_iff_card_filter β g).mp hg b
    calc
      ∑ a ∈ Finset.univ.filter (fun a : LeftAfter r => g a = b), vPot W f₀ (g a)
          = ∑ _a ∈ Finset.univ.filter (fun a : LeftAfter r => g a = b), vPot W f₀ b := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [(Finset.mem_filter.mp ha).2]
      _ = ((Finset.univ.filter (fun a : LeftAfter r => g a = b)).card : ℝ) * vPot W f₀ b := by
            simp
      _ = (β b : ℝ) * vPot W f₀ b := by rw [hcard]
  unfold dualConst
  linarith

lemma dual_lower_bound {β : Fin m → ℕ} {r : Fin (n + 1)}
    (g : LeftAfter r → Fin m) (hg : HasCapacities β g) :
    dualConst W f₀ β - uPot W f₀ r ≤ AssignmentCost W g := by
  classical
  rw [← sum_uPot_add_vPot W f₀ g hg]
  unfold AssignmentCost
  exact Finset.sum_le_sum fun a _ => uPot_add_vPot_le W f₀ a.val (g a)

lemma dual_eq_iff_tight {β : Fin m → ℕ} {r : Fin (n + 1)}
    (g : LeftAfter r → Fin m) (hg : HasCapacities β g) :
    AssignmentCost W g = dualConst W f₀ β - uPot W f₀ r ↔
      ∀ a : LeftAfter r, tightRel W f₀ a.val (g a) := by
  classical
  rw [← sum_uPot_add_vPot W f₀ g hg]
  unfold AssignmentCost tightRel
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le (fun a _ => uPot_add_vPot_le W f₀ a.val (g a))]
  simp

lemma assignmentUnion_eq_tightGraph {β : Fin m → ℕ} (hβ : ∀ b : Fin m, 0 < β b)
    (hsum : ∑ b : Fin m, β b = n) (hW : GenericWeights W) (hf₀ : IsOptimal W β f₀) :
    AssignmentUnion W β = tightGraph W f₀ := by
  have htree := tightGraph_isTree W f₀ hβ hW hf₀
  have hdeg := degree_inr_eq W f₀ hβ hsum hW hf₀
  have hopt_tree : ∀ r : Fin (n + 1),
      ∃ f : LeftAfter r → Fin m,
        IsOptimal W β f ∧ ∀ a : LeftAfter r, IsParent W f₀ r (Sum.inl a.val) (Sum.inr (f a)) := by
    intro r
    obtain ⟨f, hf⟩ := exists_treeAssign W f₀ htree r
    have hcap := hasCapacities_of_isParent W f₀ htree hdeg r f hf
    have hcost : AssignmentCost W f = dualConst W f₀ β - uPot W f₀ r := by
      rw [dual_eq_iff_tight W f₀ f hcap]
      intro a
      exact (tightGraph_adj_inl_inr W f₀ a.val (f a)).mp (hf a).1
    refine ⟨f, ⟨hcap, fun g hg => ?_⟩, hf⟩
    rw [hcost]
    exact dual_lower_bound W f₀ g hg
  have hiff : ∀ (a : Fin (n + 1)) (b : Fin m), UsesEdge W β a b ↔ tightRel W f₀ a b := by
    intro a b
    constructor
    · rintro ⟨r, har, f, hfopt, hfab⟩
      obtain ⟨fr, hfr_opt, hfr_par⟩ := hopt_tree r
      have hfr_cost : AssignmentCost W fr = dualConst W f₀ β - uPot W f₀ r := by
        rw [dual_eq_iff_tight W f₀ fr hfr_opt.1]
        intro x
        exact (tightGraph_adj_inl_inr W f₀ x.val (fr x)).mp (hfr_par x).1
      have h1 : dualConst W f₀ β - uPot W f₀ r ≤ AssignmentCost W f :=
        dual_lower_bound W f₀ f hfopt.1
      have h2 : AssignmentCost W f ≤ AssignmentCost W fr := hfopt.2 fr hfr_opt.1
      have hcost : AssignmentCost W f = dualConst W f₀ β - uPot W f₀ r := by linarith
      have htight := (dual_eq_iff_tight W f₀ f hfopt.1).mp hcost ⟨a, har⟩
      simpa [hfab] using htight
    · intro htight
      have hmem : Sum.inl a ∈ (tightGraph W f₀).neighborSet (Sum.inr b) :=
        (tightGraph_adj_inr_inl W f₀ b a).mpr htight
      have hcard_pos : 0 < ((tightGraph W f₀).neighborSet (Sum.inr b) \ {Sum.inl a}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hmem, hdeg b]
        have := hβ b
        omega
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hcard_pos)
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff] at hw
      obtain ⟨hadj_bw, hwa⟩ := hw
      cases w with
      | inr b' => exact absurd hadj_bw (not_tightGraph_adj_inr_inr W f₀ b b')
      | inl r =>
        have har : a ≠ r := fun h => hwa (by rw [h])
        obtain ⟨fr, hfr_opt, hfr_par⟩ := hopt_tree r
        have hpar_ab : IsParent W f₀ r (Sum.inl a) (Sum.inr b) := by
          refine ⟨(tightGraph_adj_inl_inr W f₀ a b).mpr htight,
            SimpleGraph.Walk.cons hadj_bw SimpleGraph.Walk.nil, ?_, ?_⟩
          · exact SimpleGraph.Walk.IsPath.nil.cons (by simp)
          · simp [har]
        have hfr_ab : fr ⟨a, har⟩ = b := by
          have hne : (Sum.inl a : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl r :=
            fun h => har (Sum.inl.inj h)
          obtain ⟨_, _, huniq⟩ := existsUnique_isParent W f₀ htree r hne
          have heq := (huniq (Sum.inr (fr ⟨a, har⟩)) (hfr_par ⟨a, har⟩)).trans
            (huniq (Sum.inr b) hpar_ab).symm
          exact Sum.inr.inj heq
        exact ⟨r, har, fr, hfr_opt, hfr_ab⟩
  unfold AssignmentUnion tightGraph
  congr 1
  funext u v
  cases u <;> cases v <;> simp [hiff]

end TreeOrientationAndUnion

end OMA.S_arxiv_2608_22308_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22308.main := by
  intro n m W β hβ hsum hW
  let r₀ : Fin (n + 1) := 0
  obtain ⟨f₀, hf₀⟩ := OMA.S_arxiv_2608_22308_Proof.exists_isOptimal W β hsum r₀
  have heq := OMA.S_arxiv_2608_22308_Proof.assignmentUnion_eq_tightGraph W f₀ hβ hsum hW hf₀
  dsimp only
  rw [heq]
  exact ⟨OMA.S_arxiv_2608_22308_Proof.tightGraph_isTree W f₀ hβ hW hf₀,
    OMA.S_arxiv_2608_22308_Proof.degree_inr_eq W f₀ hβ hsum hW hf₀⟩

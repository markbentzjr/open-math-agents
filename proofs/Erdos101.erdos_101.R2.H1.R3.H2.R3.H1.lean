import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

/-!
# Barycentric Ratio Law, First-Entry Cherry Energy, and Middle-Pivot Bijection
Proved hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R2.H1.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R2H1R3H2R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem h1_barycentric_identities :
    ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)) (a b d : S → S → ℝˣ),
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      ∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²)) := by
  intro S T₀ a b d habd e he
  obtain ⟨hab1, hvec, hdeq⟩ := habd e he
  have hda_u : d e.1 e.2.1 * a e.1 e.2.2 = b e.2.1 e.2.2 := by
    rw [hdeq, div_mul_cancel]
  have hda : (d e.1 e.2.1 : ℝ) * (a e.1 e.2.2 : ℝ) = (b e.2.1 e.2.2 : ℝ) := by
    exact congrArg Units.val hda_u
  have hmul1 : (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 := by
    nlinarith
  have hne0 : (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul1
    exact zero_ne_one hmul1
  refine ⟨hne0, hmul1, ?_⟩
  rw [← hvec, smul_sub]
  have hx1 : (e.1 : ℝ²) = ((a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ)) • (e.1 : ℝ²) := by
    rw [hab1, one_smul]
  conv_lhs => rhs; rw [hx1]
  rw [add_smul]
  abel

theorem h2_first_coord_cherry :
    ∀ η₀ : ℝ, 0 < η₀ →
      ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)),
        ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
        (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) ∧
        η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
  intro η₀ hη₀ S T₀ hED hT₀
  have hcap : ∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card := fun x => by
    let Fx := T₀.filter (fun e => e.1 = x)
    let f : S × S × S → S := fun e => e.2.1
    have hmaps : (Fx : Set (S × S × S)).MapsTo f ((Finset.univ : Finset S) : Set S) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hinj : (Fx : Set (S × S × S)).InjOn f := by
      intro e1 he1 e2 he2 heq
      obtain ⟨h1T, hx1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
      obtain ⟨h2T, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
      rcases e1 with ⟨x1, y1, z1⟩
      rcases e2 with ⟨x2, y2, z2⟩
      dsimp only [f] at heq hx1 hx2
      subst hx1; subst hx2; subst heq
      have hz : z1 = z2 := hED.inj₂ h1T h2T
      subst hz
      rfl
    calc
      Fx.card ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : η₀ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum_nat : ∑ x : S, (T₀.filter (fun e => e.1 = x)).card = T₀.card := by
    have h1 : ∀ x ∈ (Finset.univ : Finset S), (T₀.filter (fun e => e.1 = x)).card =
        ∑ e ∈ T₀, if e.1 = x then 1 else 0 := fun x _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T₀, (∑ x : S, if e.1 = x then 1 else 0) = 1 := fun e _ => by
      simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) = (T₀.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
    (fun x => ((T₀.filter (fun e => e.1 = x)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3) = (η₀ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T₀.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT₀ 2
      _ ≤ (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
  exact le_of_mul_le_mul_left hmul hSR_pos

theorem h3_middle_pivot_star :
    ∀ η₀ : ℝ, 0 < η₀ →
      ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)),
        1 ≤ S.card → ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
        ∃ y₀ : S,
          η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
          ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
            (T₀.filter (fun e => e.2.1 = y₀)).card := by
  intro η₀ hη₀ S T₀ hS1 hED hT₀
  have hSpos : 0 < S.card := by omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hSpos
  have huniv_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨p₀, hp₀⟩, Finset.mem_univ _⟩
  have hsum_nat : ∑ y : S, (T₀.filter (fun e => e.2.1 = y)).card = T₀.card := by
    have h1 : ∀ y ∈ (Finset.univ : Finset S), (T₀.filter (fun e => e.2.1 = y)).card =
        ∑ e ∈ T₀, if e.2.1 = y then 1 else 0 := fun y _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T₀, (∑ y : S, if e.2.1 = y then 1 else 0) = 1 := fun e _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ y : S, ((T₀.filter (fun e => e.2.1 = y)).card : ℝ) = (T₀.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex : ∃ y₀ : S, η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card := by
    by_contra! hlt
    have hsum_lt : ∑ y : S, ((T₀.filter (fun e => e.2.1 = y)).card : ℝ) <
        ∑ _y : S, η₀ * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne (fun y _ => hlt y)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_lt
    nlinarith
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, Finset.card_image_of_injOn ?_⟩
  intro e1 he1 e2 he2 heq
  obtain ⟨h1T, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
  obtain ⟨h2T, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
  rcases e1 with ⟨x1, y1, z1⟩
  rcases e2 with ⟨x2, y2, z2⟩
  dsimp only at heq hy1 hy2
  subst heq; subst hy1; subst hy2
  have hz : z1 = z2 := hED.inj₂ h1T h2T
  subst hz
  rfl

end Scratch101R2H1R3H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H1 := Scratch101R2H1R3H2R3.h1_barycentric_identities

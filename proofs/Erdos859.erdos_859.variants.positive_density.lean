import FormalConjectures.ErdosProblems.«859»
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.GCongr

open Filter
open scoped Topology

theorem OMA.solution : type_of% @Erdos859.erdos_859.variants.positive_density := by
  classical
  intro t
  by_cases ht : t = 0
  · rw [ht, Erdos859.erdos_859.variants.trivial_case]
    exact ⟨1, one_pos, Set.HasDensity.univ⟩
  let d := t.factorial
  let p (n : ℕ) := ∃ s : Finset ℕ, (∀ i ∈ s, 0 < i ∧ i ∣ n) ∧ t = ∑ i ∈ s, i
  have hd : 0 < d := Nat.factorial_pos _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : p 0 := ⟨{t}, by simp [Nat.pos_of_ne_zero ht], by simp⟩
  have hp : Function.Periodic p d := fun n => propext <| exists_congr fun s =>
    and_congr_left fun hs => forall_congr' fun i => imp_congr_right fun hi =>
      and_congr_right fun h0 => (Nat.dvd_add_iff_left (Nat.dvd_factorial h0
        (hs ▸ Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi))).symm
  have hblk (q r : ℕ) : Nat.count p (q * d + r) = q * Nat.count p d + Nat.count p r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add',
        congrArg (fun f : ℕ → Prop => Nat.count f _) (funext hp), ih, Nat.succ_mul, add_right_comm]
  let c : ℝ := (Nat.count p d : ℝ) / d
  refine ⟨c, div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.mpr ⟨0, hd, hp0⟩)) hd', ?_⟩
  have sm (b : ℕ → ℕ) (hb : ∀ n, b n ≤ d) : Tendsto (fun n : ℕ => (b n : ℝ) / n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => by gcongr; exact_mod_cast hb n)
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ)).sub (sm (· % d) fun n => (Nat.mod_lt n hd).le)).const_mul c).add
    (sm (fun n => Nat.count p (n % d)) fun n => (Nat.count_le (p := p)).trans (Nat.mod_lt n hd).le)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  simp only [sub_zero, mul_one, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hset : {m | p m} = insert 0 (Erdos859.DivisorSumSet t) := by
    ext m; rcases eq_or_ne m 0 with rfl | hm
    · simp [hp0]
    · simp only [Set.mem_setOf_eq, Set.mem_insert_iff, or_iff_right hm]
      constructor <;> rintro ⟨s, h, hs⟩ <;> refine ⟨s, fun i hi => ?_, hs⟩
      · exact Nat.mem_divisors.mpr ⟨(h i hi).2, hm⟩
      · have h1 := (Nat.mem_divisors.mp (h hi)).1; exact ⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hm), h1⟩
  have hz : 0 ∉ Erdos859.DivisorSumSet t := by
    rintro ⟨s, hs, hsum⟩; exact ht (by simpa [Finset.subset_empty.mp (by simpa using hs)] using hsum)
  have hnc : ({m | p m} ∩ Set.Iio n).ncard = Nat.count p n := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp [and_comm]
  have hcard : (Erdos859.DivisorSumSet t ∩ Set.Iio n).ncard + 1 = Nat.count p n := by
    rw [← hnc, hset, Set.insert_inter_of_mem (Set.mem_Iio.mpr hn), Set.ncard_insert_of_notMem fun h => hz h.1]
  have hsp := Nat.div_add_mod' n d
  have hct := hsp ▸ hblk (n / d) (n % d)
  have hn0 : (n : ℝ) ≠ 0 := by norm_cast; omega
  have hsp' := congrArg (Nat.cast : ℕ → ℝ) hsp
  have hct' := congrArg (Nat.cast : ℕ → ℝ) hct
  have hcard' := congrArg (Nat.cast : ℕ → ℝ) hcard
  push_cast at hsp' hct' hcard'
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, c]
  field_simp [hd'.ne', hn0]
  nlinarith [hsp', hct', hcard']

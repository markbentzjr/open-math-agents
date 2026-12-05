import OMAStatements.S_oeis_a105183

-- Problem: oeis-a105183
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a105183.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a105183 Filter
open scoped Topology

namespace A105183

lemma constant_bounds {c : ℝ}
    (hlo : (decimalDigits : ℝ) / 10 ^ 102 ≤ c)
    (hhi : c < ((decimalDigits : ℝ) + 1) / 10 ^ 102) : 0 < c ∧ c < 2 := by
  constructor
  · exact lt_of_lt_of_le (by norm_num [decimalDigits]) hlo
  · exact lt_trans hhi (by norm_num [decimalDigits])

lemma sequence_lower_bound (n : ℕ) : 2 ^ (2 ^ n) ≤ a n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    calc
      2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
        rw [pow_succ (2 : ℕ) n, pow_mul, pow_two]
      _ ≤ a n * a n := Nat.mul_le_mul ih ih
      _ ≤ a (n + 1) := by
        change a n * a n ≤ 1 + a n * (a n + 1)
        rw [Nat.mul_add, Nat.mul_one]
        omega

lemma scale_le_term {c : ℝ} (hc : 0 < c) (hc' : c < 2) (n : ℕ) :
    scale c n ≤ (a n : ℝ) := by
  calc
    scale c n ≤ (2 : ℝ) ^ (2 ^ n : ℕ) := pow_le_pow_left₀ hc.le hc'.le _
    _ ≤ (a n : ℝ) := by exact_mod_cast sequence_lower_bound n

end A105183

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105183.main) := by
  rintro ⟨c, hlo, hhi, tail, hlimit⟩
  obtain ⟨hc, hc'⟩ := A105183.constant_bounds hlo hhi
  have hzero : Tendsto (fun n : ℕ => (a n : ℝ) - (scale c n - 1 / 2))
      atTop (𝓝 0) := by
    simpa [truncation] using hlimit 0
  have he : ∀ᶠ n : ℕ in atTop, (a n : ℝ) - (scale c n - 1 / 2) < 1 / 4 :=
    hzero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨n, hn⟩ := he.exists
  linarith [A105183.scale_le_term hc hc' n]

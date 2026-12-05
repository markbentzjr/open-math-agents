import OMAReductions.R_oeis_a000954_R1
import Mathlib

/-!
Goldbach for the even numbers up to 1002: for every `k ≤ 501` a witness `p` is packed in seven
bits of one numeral, the partner is `2 * k - p`, and the kernel checks that both are prime.
-/

/-- The witness table: seven bits of `W` per `k`, starting at `k = 2`. -/
private def W : ℕ :=
  0xa0c3850724385061c2830e14185067c68b561c2830e141870a0c283261c28316443850634385061419f264498d163438506141830a0c98d163438506141830a0cf8d164c385062c5870a0c185060c58b0e141831a2c9870a0c5970e141931a2c6870a0c2831a1c2830a0c385063438506141870a0c385064c385062c8870a0c9870a0c5910e141930e141870a0c2831a2c5870a0c1870a0c3850614183165c385063458b0e141830a0c385061c283061c2830e1418b221c2830e141830e141870a0c5af0e141870a0c991223458b0e141831a2c9870a0c385061418d0e14185067c385063458d0e14185060c283261c2830e14185061c283062c5870a0c18b221c2831a1c2830a0c9870a0c38506141870a0c385064c385061c2830a0c18b3a1c2830e141931a2c6870a0c283061419f1a2c9870a0c58b0e141830a0c385060c385061c2830e1418b161c283061c2830a0c18506345970e1418d162c385060c283062c5870a0c1870a0c38506141870a0c385060c58b0e141830e14185064c68b1a1c2830a0c185060c283261c2830e14185061c28306141870a0c1870a0c38506141830a0c385060c38506141830a0c185060c182

/-- The witness `p` for `k`. -/
private def pw (k : ℕ) : ℕ := W >>> (7 * (k - 2)) &&& 127

set_option maxHeartbeats 4000000 in
private theorem cert (k : ℕ) (h1 : 2 ≤ k) (h2 : k ≤ 501) :
    (pw k).Prime ∧ (2 * k - pw k).Prime ∧ pw k + (2 * k - pw k) = k + k := by
  interval_cases k <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a000954_R1.H1 := by
  intro n h2 he hn
  obtain ⟨k, rfl⟩ := he
  obtain ⟨hp, hq, hs⟩ := cert k (by omega) (by omega)
  exact ⟨pw k, 2 * k - pw k, hp, hq, hs⟩

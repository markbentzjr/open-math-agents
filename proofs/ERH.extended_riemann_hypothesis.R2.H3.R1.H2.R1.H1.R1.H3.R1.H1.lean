import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

/-! Independent construction of the dense Behrend set. -/

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

open Finset Behrend

/-- Equality of radii forces the intermediate digit vector to be an endpoint. -/
private theorem equal_digits {n i a k : ℕ} {u v w : Fin n → ℕ} (ha : 0 < a)
    (hu : ∑ l, u l ^ 2 = k) (hv : ∑ l, v l ^ 2 = k) (hw : ∑ l, w l ^ 2 = k)
    (rel : (i + a) • v = i • w + a • u) : v = u := by
  have ru : ∑ l, (u l : ℤ) ^ 2 = k := by exact_mod_cast hu
  have rv : ∑ l, (v l : ℤ) ^ 2 = k := by exact_mod_cast hv
  have rw₀ : ∑ l, (w l : ℤ) ^ 2 = k := by exact_mod_cast hw
  have squares (l : Fin n) :
      ((i : ℤ) + a) * (a * ((u l : ℤ) - v l) ^ 2 + i * (v l : ℤ) ^ 2) =
        i * (i * (w l : ℤ) ^ 2 + a * (u l : ℤ) ^ 2) := by
    have hnat : (i + a) * v l = i * w l + a * u l := congrFun rel l
    have hz : ((i : ℤ) + a) * v l = i * w l + a * u l := by exact_mod_cast hnat
    linear_combination (((i : ℤ) + a) * v l - a * u l + i * w l) * hz
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ ↦ squares l)
  simp only [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, ru, rv, rw₀] at hsum
  have hzero : ∑ l, ((u l : ℤ) - v l) ^ 2 = 0 := by
    have hprod : ((i : ℤ) + a) * a * (∑ l, ((u l : ℤ) - v l) ^ 2) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  funext l
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((u j : ℤ) - v j))).mp hzero l
    (Finset.mem_univ l)
  exact_mod_cast (show (v l : ℤ) = u l by nlinarith)

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro G H _ _ φ c g n M L hL h
  obtain ⟨k, hk⟩ := exists_large_sphere n M
  have := pow_injOn_Iio_orderOf.comp map_injOn fun _ k ↦ h.trans' (finFunctionFinEquiv (⟨_, k ·⟩)).2
  use image (c * g ^ map (L * M) ·) (sphere n M k)
  rw [card_image_iff.2 fun _ a _ b _ ↦ this.mono (fun v k ↦ show ∀ i, _ from fun i ↦ ?_)
    a b ?_] <;> simp_all
    [← map_pow, sphere, Behrend.box, -map_apply, ↓forall_mem_image] <;> try nlinarith [k.1 i]
  intro i j _ o _ u hu _ v hv _ w hw _ H
  obtain ⟨a, ha, rfl⟩ := lt_iff_exists_add.1 o
  have e := @this ((i + a) • v) (by simp; nlinarith [hv ·]) (i • w + a • u)
    (by simp; nlinarith [hu ·, hw ‹_›]) (by simpa [pow_add, pow_mul', ↓div_pow,
    div_eq_iff_eq_mul, ← mul_assoc, -map_apply, -nsmul_eq_mul] using H)
  have hvu := equal_digits ha ‹∑ l, u l ^ 2 = k› ‹∑ l, v l ^ 2 = k› ‹∑ l, w l ^ 2 = k› e
  simp [hvu]

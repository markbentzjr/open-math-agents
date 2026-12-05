import FormalConjectures.Other.VCDimConvex

/-!
# Convex sets of infinite `VCₙ` dimension in `ℝ^{n + 2}`

We prove `VCDimConvex.exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost`: for every
`n : ℕ`, there exists a convex set `C ⊆ ℝ^{n + 2}` such that `¬ HasAddVCNDimAtMost C n d` for
every `d : ℕ`.

## Proof outline
1. Since `Fin n → ℕ` is countable, `|Set (Fin n → ℕ)| ≤ 2^ℵ₀ = |ℝ|`, giving an injection
   `e : Set (Fin n → ℕ) ↪ ℝ`.
2. For `p : Fin (n + 2) → ℝ`, let `q p = ∑ j : Fin (n + 1), (p j.castSucc)^2` and
   `z p = p (Fin.last (n + 1))`. Define the strict paraboloid epigraph
   `Kopen = { p | q p < z p }`, the boundary family
   `E = { bd S f | S : Set (Fin n → ℕ), f ∈ S }` where `bd S f` has coordinates
   `(f 0, ..., f (n - 1), e S, (e S)^2 + ∑ k, (f k)^2)`, and `C = Kopen ∪ E`.
3. By strict convexity of `q`, every open line segment between two distinct points of `C` lies
   strictly inside `Kopen ⊆ C`, so `C` is convex.
4. For any `d : ℕ`, define `x k m` with `(m : ℝ)` in coordinate `k` and `(m : ℝ)^2` in the last
   coordinate (and `0` elsewhere), and `y s` with `e (lift '' s)` in coordinate `n` and
   `(e (lift '' s))^2` in the last coordinate. Because the paraboloid height splits additively
   across the first `n` coordinates, `y s + ∑ k, x k (i k) = bd (lift '' s) (lift i)` lies on the
   paraboloid boundary, hence belongs to `C` if and only if it belongs to `E`, which by injectivity
   of `e` holds if and only if `i ∈ s`.
-/

-- Problem: VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² — exists convex rn add two vc n forall not hasAddVCNDimAtMost
-- Upstream: formal-conjectures FormalConjectures/Other/VCDimConvex.lean:54 (declaration VCDimConvex.exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost)
-- Credit: @TheWaler (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

abbrev P {n : ℕ} (u : Fin n → ℝ) (v w : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) u v) w

lemma cv {n : ℕ} (E : Set (Fin (n + 2) → ℝ))
    (hE : ∀ p ∈ E, ∑ j : Fin (n + 1), p j.castSucc ^ 2 = p (Fin.last _)) :
    Convex ℝ ({p : Fin (n + 2) → ℝ | ∑ j : Fin (n + 1), p j.castSucc ^ 2 < p (Fin.last _)} ∪ E) := by
  rw [convex_iff_pairwise_pos]
  intro p hp q hq hpq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hle : ∀ r ∈ {p : Fin (n + 2) → ℝ | ∑ j : Fin (n + 1), p j.castSucc ^ 2 < p (Fin.last _)} ∪ E,
      ∑ j : Fin (n + 1), r j.castSucc ^ 2 ≤ r (Fin.last _) :=
    fun r hr => hr.elim (fun h => h.le) fun h => (hE r h).le
  have hid : ∑ j : Fin (n + 1), (a • p + (1 - a) • q) j.castSucc ^ 2 +
      a * (1 - a) * ∑ j : Fin (n + 1), (p j.castSucc - q j.castSucc) ^ 2 =
      a * ∑ j : Fin (n + 1), p j.castSucc ^ 2 + (1 - a) * ∑ j : Fin (n + 1), q j.castSucc ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  left
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hid ⊢
  have h1 := mul_le_mul_of_nonneg_left (hle p hp) ha.le
  have h2 := mul_le_mul_of_nonneg_left (hle q hq) hb.le
  by_cases h : ∀ j : Fin (n + 1), p j.castSucc = q j.castSucc
  · have hD : ∑ j : Fin (n + 1), (p j.castSucc - q j.castSucc) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [h j]
    rw [hD, mul_zero, add_zero] at hid
    have : ∑ j : Fin (n + 1), p j.castSucc ^ 2 < p (Fin.last _) ∨
        ∑ j : Fin (n + 1), q j.castSucc ^ 2 < q (Fin.last _) := by
      rcases hp with hp | hp
      · exact .inl hp
      rcases hq with hq | hq
      · exact .inr hq
      exact absurd (funext (Fin.lastCases ((hE p hp).symm.trans
        ((Finset.sum_congr rfl fun (j : Fin (n + 1)) _ => by rw [h j]).trans (hE q hq))) h)) hpq
    rcases this with s | s
    · nlinarith [mul_lt_mul_of_pos_left s ha]
    · nlinarith [mul_lt_mul_of_pos_left s hb]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    nlinarith [mul_pos (mul_pos ha hb) (Finset.sum_pos' (fun j _ => sq_nonneg (p j.castSucc - q j.castSucc))
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.2 hj)⟩)]

open VCDimConvex

theorem OMA.solution :
    type_of% @VCDimConvex.exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost := by
  intro n
  obtain ⟨e⟩ : Nonempty (Set (Fin n → ℕ) ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_set, Cardinal.mk_real]
    exact (Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0).trans_eq
      Cardinal.two_power_aleph0
  let bd (S : Set (Fin n → ℕ)) (f : Fin n → ℕ) :=
    P (fun k => (f k : ℝ)) (e S) (e S ^ 2 + ∑ k : Fin n, (f k : ℝ) ^ 2)
  have hb (S f) : ∑ j : Fin (n + 1), bd S f j.castSucc ^ 2 = bd S f (Fin.last _) := by
    simp [bd, Fin.sum_univ_castSucc, add_comm]
  refine ⟨_, cv {p | ∃ S f, f ∈ S ∧ p = bd S f} ?_, fun d hvc => ?_⟩
  · rintro p ⟨S, f, _, rfl⟩; exact hb S f
  have hL : Function.Injective (fun (i : Fin n → Fin (d + 1)) k => ((i k : Fin (d + 1)) : ℕ)) :=
    fun a b h => funext fun k => Fin.ext (congrFun h k)
  refine hvc (fun k m => P (Pi.single k (m : ℝ)) 0 ((m : ℝ) ^ 2))
    (fun s => P 0 (e ((fun i k => ((i k : Fin (d + 1)) : ℕ)) '' s))
      (e ((fun i k => ((i k : Fin (d + 1)) : ℕ)) '' s) ^ 2)) fun i s => ?_
  have hsum : P 0 (e ((fun i k => ((i k : Fin (d + 1)) : ℕ)) '' s))
      (e ((fun i k => ((i k : Fin (d + 1)) : ℕ)) '' s) ^ 2) +
      ∑ k : Fin n, P (Pi.single k ((i k : Fin (d + 1)) : ℝ)) 0 (((i k : Fin (d + 1)) : ℝ) ^ 2) =
      bd ((fun i k => ((i k : Fin (d + 1)) : ℕ)) '' s) (fun k => ((i k : Fin (d + 1)) : ℕ)) := by
    ext j
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    all_goals simp [bd, Finset.sum_apply]
  rw [hsum]
  refine ⟨?_, fun h => Set.mem_union_right _ ⟨_, _, Set.mem_image_of_mem _ h, rfl⟩⟩
  rintro (h | ⟨S', f', hf', heq⟩)
  · simp only [Set.mem_ofPred_eq] at h
    exact absurd (hb _ _) h.ne
  · have h1 := congrFun heq (Fin.last n).castSucc
    have h2 := congrFun heq
    have := e.injective (by simpa [bd] using h1)
    subst this
    have : (fun k => ((i k : Fin (d + 1)) : ℕ)) = f' := funext fun k =>
      Nat.cast_injective (R := ℝ) (by simpa [bd] using h2 k.castSucc.castSucc)
    subst this
    exact hL.mem_set_image.1 hf'

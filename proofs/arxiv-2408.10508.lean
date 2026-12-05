import OMAStatements.S_arxiv_2408_10508

open scoped BigOperators

namespace ChipProof

def bit (b : Bool) : ℤ := if b then 1 else 0

def sign (b : Bool) : ℤ := 2 * bit b - 1

def switch (a b : Bool) : ℤ := if a = b then 0 else 1

private noncomputable def firstDouble (word : ℕ → Bool) : Bool := by
  classical
  exact if h : ∃ k, word k = word (k + 1) then word (Nat.find h + 1) else false

private theorem firstDouble_eq_of_repeat (word : ℕ → Bool) (h : word 0 = word 1) :
    firstDouble word = word 1 := by
  classical
  let he : ∃ k, word k = word (k + 1) := ⟨0, h⟩
  have hzero : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he h)
  simp only [firstDouble, dif_pos he, hzero, Nat.zero_add]

private theorem firstDouble_shift (word : ℕ → Bool) (h : word 0 ≠ word 1) :
    firstDouble word = firstDouble (fun k => word (k + 1)) := by
  classical
  by_cases he : ∃ k, word k = word (k + 1)
  · have hn : 0 < Nat.find he := by
      by_contra hn
      have hz : Nat.find he = 0 := by omega
      exact h (by simpa only [hz, Nat.zero_add] using Nat.find_spec he)
    let tail := fun k : ℕ => word (k + 1)
    have hTail : ∃ k, tail k = tail (k + 1) := by
      refine ⟨Nat.find he - 1, ?_⟩
      simpa only [tail, Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)] using Nat.find_spec he
    have hfind : Nat.find he = Nat.find hTail + 1 := by
      apply Nat.le_antisymm
      · exact Nat.find_min' he (Nat.find_spec hTail)
      · have hmin : Nat.find hTail ≤ Nat.find he - 1 := by
          apply Nat.find_min'
          simpa only [tail, Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)] using Nat.find_spec he
        omega
    change firstDouble word = firstDouble tail
    simp only [firstDouble, dif_pos he, dif_pos hTail, hfind, tail]
  · have ht : ¬ ∃ k, word (k + 1) = word ((k + 1) + 1) :=
      fun ⟨k, hk⟩ => he ⟨k + 1, hk⟩
    simp only [firstDouble, dif_neg he, dif_neg ht]

/-- Use the symbol in the first double at or after this round. -/
noncomputable def region (word : ℕ → Bool) (t : ℕ) : Bool :=
  firstDouble fun k => word (k + t)

theorem region_eq_of_repeat (word : ℕ → Bool) {t : ℕ} (h : word t = word (t + 1)) :
    region word t = word (t + 1) := by
  have h' : word (0 + t) = word (1 + t) := by simpa [Nat.add_comm] using h
  simpa [region, Nat.add_comm] using firstDouble_eq_of_repeat (fun k => word (k + t)) h'

theorem region_eq_next_of_ne (word : ℕ → Bool) {t : ℕ} (h : word t ≠ word (t + 1)) :
    region word t = region word (t + 1) := by
  have h' : word (0 + t) ≠ word (1 + t) := by simpa [Nat.add_comm] using h
  have he : (fun k => word (k + 1 + t)) = (fun k => word (k + (t + 1))) := by
    funext k
    congr 1
    omega
  unfold region
  rw [← he]
  exact firstDouble_shift (fun k => word (k + t)) h'

theorem region_periodic {word : ℕ → Bool} {T : ℕ} (hp : ∀ t, word (t + T) = word t)
    (t : ℕ) : region word (t + T) = region word t := by
  unfold region
  congr 1
  funext k
  rw [← Nat.add_assoc, hp]

/-- A potential on two triples: current bit, next bit, and sector bit at each vertex. -/
def potential (a b r d e s : Bool) : ℤ :=
  let values : Array ℤ := #[0, 0, 0, -1, -1, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, -1, -1, -2, 0, -2, -1, 0, -1, -2, -2, -1, 0, -1,
    -1, 0, -1, -2, -2, -1, 0, -1, -2, 0, -2, -1, -1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, -1, -1, 0, 0, 0]
  values[((if a then 32 else 0) + (if b then 16 else 0) + (if r then 8 else 0) +
    (if d then 4 else 0) + (if e then 2 else 0) + (if s then 1 else 0))]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem potential_step :
    ∀ (a b c r r' d e f s s' : Bool),
      (a = b → r = b) → (b = c → r' = c) → (a ≠ b → r = r') →
      (d = e → s = e) → (e = f → s' = f) → (d ≠ e → s = s') →
      potential b c r' e f s' - potential a b r d e s ≤
        sign r * (bit b - bit d) - switch r r' +
          (sign s * (bit e - bit a) - switch s s') := by
  intro a b c r r' d e f s s'
  cases a <;> cases b <;> cases c <;> cases r <;> cases r' <;>
    cases d <;> cases e <;> cases f <;> cases s <;> cases s' <;> decide +kernel

theorem sum_rotate (f : ℕ → ℤ) {T : ℕ} (h : f T = f 0) :
    (∑ t ∈ Finset.range T, f (t + 1)) = ∑ t ∈ Finset.range T, f t := by
  have h1 := Finset.sum_range_succ f T
  have h2 := Finset.sum_range_succ' f T
  omega

end ChipProof

namespace ChipProof

open OMA.S_arxiv_2408_10508 (step)

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def state (σ : V → ℕ) (t : ℕ) : V → ℕ := (step G)^[t] σ

def fire (σ : V → ℕ) (t : ℕ) (v : V) : Bool := decide (G.degree v ≤ state G σ t v)

def count (σ : V → ℕ) (t : ℕ) (v : V) : ℤ :=
  ∑ k ∈ Finset.range t, bit (fire G σ k v)

def lap (u : V → ℤ) (v : V) : ℤ := ∑ w ∈ G.neighborFinset v, (u v - u w)

theorem state_zero (σ : V → ℕ) : state G σ 0 = σ := rfl

theorem state_succ (σ : V → ℕ) (t : ℕ) : state G σ (t + 1) = step G (state G σ t) :=
  Function.iterate_succ_apply' _ _ _

theorem state_shift (σ : V → ℕ) (a t : ℕ) :
    state G σ (a + t) = state G (state G σ a) t := by
  rw [Nat.add_comm a t]
  exact Function.iterate_add_apply (step G) t a σ

theorem fire_true {σ : V → ℕ} {t : ℕ} {v : V} :
    fire G σ t v = true ↔ G.degree v ≤ state G σ t v := by simp [fire]

theorem fire_false {σ : V → ℕ} {t : ℕ} {v : V} :
    fire G σ t v = false ↔ state G σ t v < G.degree v := by simp [fire, not_le]

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide

theorem count_bounds (σ : V → ℕ) (t : ℕ) (v : V) :
    0 ≤ count G σ t v ∧ count G σ t v ≤ (t : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun k _ => (bit_bounds (fire G σ k v)).1
  · calc
      _ ≤ ∑ _k ∈ Finset.range t, (1 : ℤ) :=
        Finset.sum_le_sum fun k _ => (bit_bounds (fire G σ k v)).2
      _ = _ := by simp

theorem count_zero (σ : V → ℕ) (v : V) : count G σ 0 v = 0 := by simp [count]

theorem count_succ (σ : V → ℕ) (t : ℕ) (v : V) :
    count G σ (t + 1) v = count G σ t v + bit (fire G σ t v) :=
  Finset.sum_range_succ _ _

theorem neighbor_sum_const (v : V) (c : ℤ) :
    (∑ _w ∈ G.neighborFinset v, c) = (G.degree v : ℤ) * c := by
  simp [G.card_neighborFinset_eq_degree]

theorem fire_sum_bounds (σ : V → ℕ) (t : ℕ) (v : V) :
    0 ≤ (∑ w ∈ G.neighborFinset v, bit (fire G σ t w)) ∧
      (∑ w ∈ G.neighborFinset v, bit (fire G σ t w)) ≤ (G.degree v : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun w _ => (bit_bounds (fire G σ t w)).1
  · calc
      _ ≤ ∑ _w ∈ G.neighborFinset v, (1 : ℤ) :=
        Finset.sum_le_sum fun w _ => (bit_bounds (fire G σ t w)).2
      _ = _ := by rw [neighbor_sum_const G, mul_one]

theorem state_succ_formula (σ : V → ℕ) (t : ℕ) (v : V) :
    (state G σ (t + 1) v : ℤ) =
      (state G σ t v : ℤ) - (G.degree v : ℤ) * bit (fire G σ t v) +
        ∑ w ∈ G.neighborFinset v, bit (fire G σ t w) := by
  have hin :
      (((G.neighborFinset v).filter fun w => G.degree w ≤ state G σ t w).card : ℤ) =
        ∑ w ∈ G.neighborFinset v, bit (fire G σ t w) := by
    calc
      _ = ∑ _w ∈ (G.neighborFinset v).filter (fun w => G.degree w ≤ state G σ t w),
          (1 : ℤ) := by simp
      _ = _ := by simp [bit, fire]
  rw [state_succ]
  unfold step
  rw [Nat.cast_add, hin]
  by_cases hf : G.degree v ≤ state G σ t v
  · rw [if_pos hf, Nat.cast_sub hf]
    simp [bit, fire, hf]
  · simp [bit, fire, hf]

theorem lap_formula (u : V → ℤ) (v : V) :
    lap G u v = (G.degree v : ℤ) * u v - ∑ w ∈ G.neighborFinset v, u w := by
  rw [lap, Finset.sum_sub_distrib, neighbor_sum_const]

theorem state_lap_count (σ : V → ℕ) (t : ℕ) (v : V) :
    (state G σ t v : ℤ) = (σ v : ℤ) - lap G (count G σ t) v := by
  induction t with
  | zero => simp [state_zero, lap, count_zero]
  | succ t ih =>
    rw [state_succ_formula, ih]
    simp only [lap_formula, count_succ, Finset.sum_add_distrib]
    ring

theorem adj_sum_swap (f : V → V → ℤ) :
    (∑ v, ∑ w ∈ G.neighborFinset v, f v w) =
      ∑ v, ∑ w ∈ G.neighborFinset v, f w v := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by simp only [G.adj_comm v w]

theorem adj_pair_sum (f : V → V → ℤ) :
    (∑ v, ∑ w ∈ G.neighborFinset v, (f v w + f w v)) =
      2 * (∑ v, ∑ w ∈ G.neighborFinset v, f v w) := by
  simp_rw [Finset.sum_add_distrib]
  rw [← adj_sum_swap G f]
  ring

theorem sum_lap (u : V → ℤ) : (∑ v, lap G u v) = 0 := by
  simp only [lap, Finset.sum_sub_distrib]
  rw [adj_sum_swap G (fun v _ => u v), sub_self]

theorem conserved (σ : V → ℕ) (t : ℕ) : (∑ v, state G σ t v) = ∑ v, σ v := by
  have h : (∑ v, (state G σ t v : ℤ)) = ∑ v, (σ v : ℤ) := by
    simp_rw [state_lap_count, Finset.sum_sub_distrib, sum_lap, sub_zero]
  exact_mod_cast h

theorem eventual_orbit (σ : V → ℕ) :
    ∃ a T : ℕ, 0 < T ∧ state G (state G σ a) T = state G σ a := by
  let m : ℕ := ∑ v, σ v
  have hb (t : ℕ) (v : V) : state G σ t v < m + 1 := by
    have hl : state G σ t v ≤ ∑ w, state G σ t w :=
      Finset.single_le_sum (f := state G σ t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [conserved] at hl
    exact Nat.lt_succ_of_le hl
  let code (t : ℕ) (v : V) : Fin (m + 1) := ⟨state G σ t v, hb t v⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite code
  have hst : state G σ i = state G σ j := funext fun v =>
    congrArg (fun f : V → Fin (m + 1) => (f v).val) he
  obtain h | h := lt_or_gt_of_ne hij
  · refine ⟨i, j - i, by omega, ?_⟩
    rw [← state_shift, show i + (j - i) = j by omega, hst]
  · refine ⟨j, i - j, by omega, ?_⟩
    rw [← state_shift, show j + (i - j) = i by omega, hst]

theorem orbit_periodic (σ : V → ℕ) {T : ℕ} (hT : state G σ T = σ) (t : ℕ) :
    state G σ (t + T) = state G σ t := by
  rw [Nat.add_comm t T, state_shift, hT]

theorem orbit_fire_periodic (σ : V → ℕ) {T : ℕ} (hT : state G σ T = σ) (t : ℕ) (v : V) :
    fire G σ (t + T) v = fire G σ t v := by simp only [fire, orbit_periodic G σ hT]

theorem lap_zero_constant (hG : G.Connected) (u : V → ℤ)
    (hz : ∀ v, lap G u v = 0) : ∃ q : ℤ, ∀ v, u v = q := by
  let : Nonempty V := hG.nonempty
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) u Finset.univ_nonempty
  have hmax (v : V) : u v ≤ u m := hm v (Finset.mem_univ v)
  have prop (v w : V) (hv : u v = u m) (ha : G.Adj v w) : u w = u m := by
    have hs : (∑ x ∈ G.neighborFinset v, (u v - u x)) = 0 := hz v
    have hw : u v - u w = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (by rw [hv]; exact hmax x)).mp
        hs w ((G.mem_neighborFinset _ _).mpr ha)
    omega
  have along {v w : V} (p : G.Walk v w) : u v = u m → u w = u m := by
    induction p with
    | nil => exact id
    | cons ha tail ih => intro hv; exact ih (prop _ _ hv ha)
  exact ⟨u m, fun v => (hG.preconnected m v).elim fun p => along p rfl⟩

theorem orbit_count (hG : G.Connected) (σ : V → ℕ) {T : ℕ} (hT : state G σ T = σ) :
    ∃ q : ℤ, ∀ v, count G σ T v = q := by
  apply lap_zero_constant G hG
  intro v
  have h := state_lap_count G σ T v
  rw [hT] at h
  omega

end ChipProof

namespace ChipProof

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (σ : V → ℕ) (T : ℕ) (q : ℤ)

def height (t : ℕ) (v : V) : ℤ := (T : ℤ) * count G σ t v - q * (t : ℤ)

theorem height_succ (t : ℕ) (v : V) :
    height G σ T q (t + 1) v =
      height G σ T q t v + (T : ℤ) * bit (fire G σ t v) - q := by
  unfold height
  rw [count_succ]
  push_cast
  ring

theorem height_period_end (hc : ∀ v, count G σ T v = q) (v : V) :
    height G σ T q T v = height G σ T q 0 v := by
  simp [height, hc, count_zero, mul_comm]

/-- The round before a minimum can be chosen before the periodic endpoint. -/
theorem before_min {T : ℕ} (hT : 0 < T) (f : ℕ → ℤ) (h : f T = f 0) :
    ∃ τ < T, ∀ t ≤ T, f (τ + 1) ≤ f t := by
  have hn : (Finset.Icc 1 T).Nonempty := ⟨T, Finset.mem_Icc.mpr ⟨hT, le_rfl⟩⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.Icc 1 T) f hn
  have hi' := Finset.mem_Icc.mp hi
  refine ⟨i - 1, by omega, ?_⟩
  intro t ht
  rw [show i - 1 + 1 = i by omega]
  by_cases hz : t = 0
  · rw [hz, ← h]
    exact hm T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  · exact hm t (Finset.mem_Icc.mpr ⟨by omega, ht⟩)

def debit (τ : V → ℕ) (v w : V) : ℤ := count G σ (τ v) v - count G σ (τ v) w

theorem debit_pair (τ : V → ℕ) (v w : V) :
    (T : ℤ) * (debit G σ τ v w + debit G σ τ w v) =
      (height G σ T q (τ v) v - height G σ T q (τ w) v) +
        (height G σ T q (τ w) w - height G σ T q (τ v) w) := by
  unfold debit height
  ring

theorem debit_sum_nonpos (τ : V → ℕ)
    (h : ∀ v w, debit G σ τ v w + debit G σ τ w v ≤ 0) :
    (∑ v, ∑ w ∈ G.neighborFinset v, debit G σ τ v w) ≤ 0 := by
  have hs : (∑ v, ∑ w ∈ G.neighborFinset v,
      (debit G σ τ v w + debit G σ τ w v)) ≤ 0 :=
    Finset.sum_nonpos fun v _ => Finset.sum_nonpos fun w _ => h v w
  rw [adj_pair_sum] at hs
  omega

theorem debit_sum_nonneg (τ : V → ℕ)
    (h : ∀ v w, 0 ≤ debit G σ τ v w + debit G σ τ w v) :
    0 ≤ ∑ v, ∑ w ∈ G.neighborFinset v, debit G σ τ v w := by
  have hs : 0 ≤ ∑ v, ∑ w ∈ G.neighborFinset v,
      (debit G σ τ v w + debit G σ τ w v) :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => h v w
  rw [adj_pair_sum] at hs
  omega

theorem activity_low (hT : 0 < T) (hc : ∀ v, count G σ T v = q)
    (hl : 2 * q < (T : ℤ)) :
    (∑ v, (σ v : ℤ)) ≤ (∑ v, (G.degree v : ℤ)) - (Fintype.card V : ℤ) := by
  classical
  choose τ hτ hm using fun v => before_min hT (fun t => height G σ T q t v)
    (height_period_end G σ T q hc v)
  have hwait (v : V) : fire G σ (τ v) v = false := by
    cases hf : fire G σ (τ v) v
    · rfl
    · have h := height_succ G σ T q (τ v) v
      rw [hf, show bit true = 1 by rfl, mul_one] at h
      have hp := hm v (τ v) (hτ v).le
      omega
  have hnear (v : V) (t : ℕ) (ht : t ≤ T) :
      height G σ T q (τ v) v - height G σ T q t v ≤ q := by
    have h := height_succ G σ T q (τ v) v
    rw [hwait v, show bit false = 0 by rfl, mul_zero, add_zero] at h
    have hp := hm v t ht
    omega
  have hp (v w : V) : debit G σ τ v w + debit G σ τ w v ≤ 0 := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ _ by omega : 1 ≤
      debit G σ τ v w + debit G σ τ w v) (Nat.cast_nonneg T : 0 ≤ (T : ℤ))
    rw [mul_one, debit_pair G σ T q] at hmul
    have hv := hnear v (τ w) (hτ w).le
    have hw := hnear w (τ v) (hτ v).le
    omega
  have hsum := debit_sum_nonpos G σ τ hp
  have hx (v : V) : (σ v : ℤ) ≤ (G.degree v : ℤ) - 1 +
        ∑ w ∈ G.neighborFinset v, debit G σ τ v w := by
    have hs := state_lap_count G σ (τ v) v
    have hw : (state G σ (τ v) v : ℤ) < (G.degree v : ℤ) := by
      exact_mod_cast (fire_false G).mp (hwait v)
    change (state G σ (τ v) v : ℤ) =
      (σ v : ℤ) - ∑ w ∈ G.neighborFinset v, debit G σ τ v w at hs
    omega
  have hf := Finset.sum_le_sum (s := Finset.univ) fun v _ => hx v
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at hf
  omega

theorem activity_high (hT : 0 < T) (hc : ∀ v, count G σ T v = q)
    (hh : (T : ℤ) < 2 * q) :
    (∑ v, (G.degree v : ℤ)) ≤ ∑ v, (σ v : ℤ) := by
  classical
  choose τ hτ hm using fun v => before_min hT (fun t => -height G σ T q t v)
    (congrArg Neg.neg (height_period_end G σ T q hc v))
  have hfire (v : V) : fire G σ (τ v) v = true := by
    cases hf : fire G σ (τ v) v
    · have h := height_succ G σ T q (τ v) v
      rw [hf, show bit false = 0 by rfl, mul_zero, add_zero] at h
      have hp := hm v (τ v) (hτ v).le
      omega
    · rfl
  have hnear (v : V) (t : ℕ) (ht : t ≤ T) :
      height G σ T q t v - height G σ T q (τ v) v ≤ (T : ℤ) - q := by
    have h := height_succ G σ T q (τ v) v
    rw [hfire v, show bit true = 1 by rfl, mul_one] at h
    have hp := hm v t ht
    omega
  have hp (v w : V) : 0 ≤ debit G σ τ v w + debit G σ τ w v := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_left (show
      debit G σ τ v w + debit G σ τ w v ≤ -1 by omega)
      (Nat.cast_nonneg T : 0 ≤ (T : ℤ))
    rw [debit_pair G σ T q, mul_neg_one] at hmul
    have hv := hnear v (τ w) (hτ w).le
    have hw := hnear w (τ v) (hτ v).le
    omega
  have hsum := debit_sum_nonneg G σ τ hp
  have hx (v : V) : (G.degree v : ℤ) + (∑ w ∈ G.neighborFinset v, debit G σ τ v w) ≤
      (σ v : ℤ) := by
    have hs := state_lap_count G σ (τ v) v
    have hw : (G.degree v : ℤ) ≤ (state G σ (τ v) v : ℤ) := by
      exact_mod_cast (fire_true G).mp (hfire v)
    change (state G σ (τ v) v : ℤ) =
      (σ v : ℤ) - ∑ w ∈ G.neighborFinset v, debit G σ τ v w at hs
    omega
  have hf := Finset.sum_le_sum (s := Finset.univ) fun v _ => hx v
  rw [Finset.sum_add_distrib] at hf
  omega

theorem activity_half (hT : 0 < T) (hc : ∀ v, count G σ T v = q)
    (hl : 2 * G.edgeFinset.card - Fintype.card V < ∑ v, σ v)
    (hu : ∑ v, σ v < 2 * G.edgeFinset.card) : 2 * q = (T : ℤ) := by
  have hd : (∑ v, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  by_contra hn
  obtain h | h := lt_or_gt_of_ne hn
  · have hlow := activity_low G σ T q hT hc h
    rw [hd] at hlow
    have hn : ((∑ v, σ v : ℕ) : ℤ) ≤
        2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
      simpa only [Nat.cast_sum] using hlow
    omega
  · have hhigh := activity_high G σ T q hT hc h
    rw [hd, ← Nat.cast_sum] at hhigh
    omega

end ChipProof

namespace ChipProof

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (F : ℕ → V → Bool)

noncomputable def sector (t : ℕ) (v : V) : Bool := region (fun k => F k v) t

noncomputable def direction (t : ℕ) (v : V) : ℤ := sign (sector F t v)

noncomputable def changes (t : ℕ) (v : V) : ℤ := switch (sector F t v) (sector F (t + 1) v)

noncomputable def edgeCost (t : ℕ) (v w : V) : ℤ :=
  direction F t v * (bit (F (t + 1) v) - bit (F t w)) - changes F t v

noncomputable def edgePotential (t : ℕ) (v w : V) : ℤ :=
  potential (F t v) (F (t + 1) v) (sector F t v)
    (F t w) (F (t + 1) w) (sector F t w)

omit [Fintype V] in
theorem sector_periodic {T : ℕ} (hp : ∀ t v, F (t + T) v = F t v) (t : ℕ) (v : V) :
    sector F (t + T) v = sector F t v := region_periodic (fun k => hp k v) t

omit [Fintype V] in
theorem edge_potential_diff (t : ℕ) (v w : V) :
    edgePotential F (t + 1) v w - edgePotential F t v w ≤ edgeCost F t v w + edgeCost F t w v :=
  potential_step (F t v) (F (t + 1) v) (F (t + 1 + 1) v)
    (sector F t v) (sector F (t + 1) v)
    (F t w) (F (t + 1) w) (F (t + 1 + 1) w)
    (sector F t w) (sector F (t + 1) w)
    (region_eq_of_repeat (fun k => F k v) (t := t))
    (region_eq_of_repeat (fun k => F k v) (t := t + 1))
    (region_eq_next_of_ne (fun k => F k v) (t := t))
    (region_eq_of_repeat (fun k => F k w) (t := t))
    (region_eq_of_repeat (fun k => F k w) (t := t + 1))
    (region_eq_next_of_ne (fun k => F k w) (t := t))

theorem total_cost_nonneg {T : ℕ} (hp : ∀ t v, F (t + T) v = F t v) :
    0 ≤ ∑ v, ∑ w ∈ G.neighborFinset v, ∑ t ∈ Finset.range T, edgeCost F t v w := by
  have he (v w : V) :
      0 ≤ (∑ t ∈ Finset.range T, edgeCost F t v w) + ∑ t ∈ Finset.range T, edgeCost F t w v := by
    have hP : edgePotential F T v w = edgePotential F 0 v w := by
      simpa only [Nat.zero_add] using (show edgePotential F (0 + T) v w =
        edgePotential F 0 v w by
          unfold edgePotential
          simp only [show 0 + T + 1 = 1 + T by omega, hp, sector_periodic F hp])
    have hz := sum_rotate (fun t => edgePotential F t v w) hP
    have hlen := Finset.sum_le_sum (s := Finset.range T) <|
      fun t _ => edge_potential_diff F t v w
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hlen
    omega
  have hsum : 0 ≤ ∑ v, ∑ w ∈ G.neighborFinset v,
      ((∑ t ∈ Finset.range T, edgeCost F t v w) + ∑ t ∈ Finset.range T, edgeCost F t w v) :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => he v w
  rw [adj_pair_sum] at hsum
  omega

theorem vertex_cost {T : ℕ} (R : ℕ → V → ℤ)
    (hr : ∀ t v, R t v - R (t + 1) v =
      (G.degree v : ℤ) * bit (F (t + 1) v) - ∑ w ∈ G.neighborFinset v, bit (F t w))
    (v : V) :
    (∑ w ∈ G.neighborFinset v, ∑ t ∈ Finset.range T, edgeCost F t v w) =
      ∑ t ∈ Finset.range T,
        (direction F t v * (R t v - R (t + 1) v) - (G.degree v : ℤ) * changes F t v) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [hr]
  simp only [edgeCost, Finset.sum_sub_distrib, ← Finset.mul_sum, neighbor_sum_const]

theorem direction_change_bound (a b : Bool) (D R : ℤ) (h0 : 0 ≤ R) (hD : R < D) :
    (sign b - sign a) * R ≤ (D - 1) * (switch a b + bit b - bit a) := by
  cases a <;> cases b <;> simp [sign, switch, bit] <;> omega

/-- The sector charge at a vertex is at most minus its number of sector changes. -/
theorem vertex_cost_bound {T : ℕ} (hp : ∀ t v, F (t + T) v = F t v)
    (R : ℕ → V → ℤ) (hRp : ∀ t v, R (t + T) v = R t v)
    (hR : ∀ t v, 0 ≤ R t v ∧ R t v < (G.degree v : ℤ))
    (hr : ∀ t v, R t v - R (t + 1) v =
      (G.degree v : ℤ) * bit (F (t + 1) v) - ∑ w ∈ G.neighborFinset v, bit (F t w))
    (v : V) :
    (∑ w ∈ G.neighborFinset v, ∑ t ∈ Finset.range T, edgeCost F t v w) ≤
      -(∑ t ∈ Finset.range T, changes F t v) := by
  have hs : sector F T v = sector F 0 v := by
    simpa only [Nat.zero_add] using sector_periodic F hp 0 v
  have hR0 : R T v = R 0 v := by simpa only [Nat.zero_add] using hRp 0 v
  have hprod := sum_rotate (fun t => direction F t v * R t v)
    (T := T) (by simp only [direction, hs, hR0])
  have hb := sum_rotate (fun t => bit (sector F t v)) (congrArg bit hs)
  have hibp :
      (∑ t ∈ Finset.range T, direction F t v * (R t v - R (t + 1) v)) =
        ∑ t ∈ Finset.range T, (direction F (t + 1) v - direction F t v) * R (t + 1) v := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    omega
  have hpt := Finset.sum_le_sum (s := Finset.range T) fun t _ =>
    direction_change_bound (sector F t v) (sector F (t + 1) v) (G.degree v) (R (t + 1) v)
      (hR (t + 1) v).1 (hR (t + 1) v).2
  change (∑ t ∈ Finset.range T, (direction F (t + 1) v - direction F t v) * R (t + 1) v) ≤
    ∑ t ∈ Finset.range T, ((G.degree v : ℤ) - 1) *
      (changes F t v + bit (sector F (t + 1) v) - bit (sector F t v)) at hpt
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hb,
    add_sub_cancel_right, ← hibp] at hpt
  rw [vertex_cost G F R hr v, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem no_sector_changes {T : ℕ} (hp : ∀ t v, F (t + T) v = F t v)
    (R : ℕ → V → ℤ) (hRp : ∀ t v, R (t + T) v = R t v)
    (hR : ∀ t v, 0 ≤ R t v ∧ R t v < (G.degree v : ℤ))
    (hr : ∀ t v, R t v - R (t + 1) v =
      (G.degree v : ℤ) * bit (F (t + 1) v) - ∑ w ∈ G.neighborFinset v, bit (F t w))
    (t : ℕ) (ht : t < T) (v : V) : sector F t v = sector F (t + 1) v := by
  have hb := Finset.sum_le_sum (s := Finset.univ) fun v _ => vertex_cost_bound G F hp R hRp hR hr v
  rw [Finset.sum_neg_distrib] at hb
  have h0 := total_cost_nonneg G F hp
  have hle (t : ℕ) (v : V) : 0 ≤ changes F t v := by
    unfold changes switch
    split <;> decide
  have hN (v : V) : 0 ≤ ∑ t ∈ Finset.range T, changes F t v :=
    Finset.sum_nonneg fun t _ => hle t v
  have hg : 0 ≤ ∑ v, ∑ t ∈ Finset.range T, changes F t v :=
    Finset.sum_nonneg fun v _ => hN v
  have hz : (∑ v, ∑ t ∈ Finset.range T, changes F t v) = 0 := by omega
  have hzv := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hN v)).mp hz v (Finset.mem_univ v)
  have hzt := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hle t v)).mp hzv t
    (Finset.mem_range.mpr ht)
  by_contra hn
  simp [changes, switch, hn] at hzt

omit [Fintype V] in
theorem alternates_at_zero {T : ℕ} (hT : 0 < T) (hp : ∀ t v, F (t + T) v = F t v)
    (hhalf : ∀ v, 2 * (∑ t ∈ Finset.range T, bit (F t v)) = (T : ℤ))
    (hc : ∀ t < T, ∀ v, sector F t v = sector F (t + 1) v) (v : V) :
    F 0 v ≠ F 1 v := by
  have hs (t : ℕ) (ht : t ≤ T) : sector F t v = sector F 0 v := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (hc t (by omega) v).symm.trans (ih (by omega))
  have hrot := sum_rotate (fun t => bit (F t v))
    (T := T) (by simpa only [Nat.zero_add] using congrArg bit (hp 0 v))
  let p (t : ℕ) := bit (F t v) + bit (F (t + 1) v)
  have hsum : (∑ t ∈ Finset.range T, p t) = (T : ℤ) := by
    dsimp only [p]
    rw [Finset.sum_add_distrib, hrot]
    have he := hhalf v
    omega
  have hp0 : p 0 = 1 := by
    cases hcur : sector F 0 v
    · have hpoint (t : ℕ) (ht : t ∈ Finset.range T) : 0 ≤ 1 - p t := by
        have hsec := (hs t (Finset.mem_range.mp ht).le).trans hcur
        have hn : ¬ (F t v = true ∧ F (t + 1) v = true) := by
          intro ⟨h1, h2⟩
          have hnext := region_eq_of_repeat (fun k => F k v) (h1.trans h2.symm)
          change sector F t v = F (t + 1) v at hnext
          rw [hsec, h2] at hnext
          contradiction
        cases h1 : F t v <;> cases h2 : F (t + 1) v <;> simp_all [p, bit]
      have hz : (∑ t ∈ Finset.range T, (1 - p t)) = 0 := by
        simp [Finset.sum_sub_distrib, hsum]
      have he := (Finset.sum_eq_zero_iff_of_nonneg hpoint).mp hz 0 (Finset.mem_range.mpr hT)
      omega
    · have hpoint (t : ℕ) (ht : t ∈ Finset.range T) : 0 ≤ p t - 1 := by
        have hsec := (hs t (Finset.mem_range.mp ht).le).trans hcur
        have hn : ¬ (F t v = false ∧ F (t + 1) v = false) := by
          intro ⟨h1, h2⟩
          have hnext := region_eq_of_repeat (fun k => F k v) (h1.trans h2.symm)
          change sector F t v = F (t + 1) v at hnext
          rw [hsec, h2] at hnext
          contradiction
        cases h1 : F t v <;> cases h2 : F (t + 1) v <;> simp_all [p, bit]
      have hz : (∑ t ∈ Finset.range T, (p t - 1)) = 0 := by
        simp [Finset.sum_sub_distrib, hsum]
      have he := (Finset.sum_eq_zero_iff_of_nonneg hpoint).mp hz 0 (Finset.mem_range.mpr hT)
      omega
  intro he
  change bit (F 0 v) + bit (F 1 v) = 1 at hp0
  rw [← he] at hp0
  omega

end ChipProof

namespace ChipProof

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (σ : V → ℕ)

def residue (t : ℕ) (v : V) : ℤ :=
  (state G σ t v : ℤ) - (G.degree v : ℤ) * bit (fire G σ t v)

theorem residue_periodic {T : ℕ} (hT : state G σ T = σ) (t : ℕ) (v : V) :
    residue G σ (t + T) v = residue G σ t v := by
  simp only [residue, orbit_periodic G σ hT, orbit_fire_periodic G σ hT]

theorem residue_step (t : ℕ) (v : V) :
    residue G σ t v - residue G σ (t + 1) v =
      (G.degree v : ℤ) * bit (fire G σ (t + 1) v) -
        ∑ w ∈ G.neighborFinset v, bit (fire G σ t w) := by
  unfold residue
  rw [state_succ_formula]
  ring

theorem exists_wait {T : ℕ} (v : V) (hq : count G σ T v < (T : ℤ)) :
    ∃ t < T, fire G σ t v = false := by
  by_contra! h
  have hf (t : ℕ) (ht : t ∈ Finset.range T) : fire G σ t v = true := by
    cases he : fire G σ t v
    · exact (h t (Finset.mem_range.mp ht) he).elim
    · rfl
  have hs : count G σ T v = (T : ℤ) := by
    unfold count
    calc
      _ = ∑ _t ∈ Finset.range T, (1 : ℤ) :=
        Finset.sum_congr rfl fun t ht => by rw [hf t ht]; rfl
      _ = _ := by simp
  omega

theorem state_below_double {T : ℕ} (hT : state G σ T = σ)
    (hq : ∀ v, count G σ T v < (T : ℤ)) (t : ℕ) (v : V) :
    (state G σ t v : ℤ) < 2 * (G.degree v : ℤ) := by
  have below_after_wait (t : ℕ) (hf : fire G σ t v = false) :
      (state G σ (t + 1) v : ℤ) < 2 * (G.degree v : ℤ) := by
    have hu : (state G σ t v : ℤ) < (G.degree v : ℤ) := by exact_mod_cast (fire_false G).mp hf
    have hsum := (fire_sum_bounds G σ t v).2
    have h := state_succ_formula G σ t v
    rw [hf, show bit false = 0 by rfl, mul_zero, sub_zero] at h
    omega
  have below_step (t : ℕ) (ht : (state G σ t v : ℤ) < 2 * (G.degree v : ℤ)) :
      (state G σ (t + 1) v : ℤ) < 2 * (G.degree v : ℤ) := by
    cases hf : fire G σ t v
    · exact below_after_wait t hf
    · have hsum := (fire_sum_bounds G σ t v).2
      have h := state_succ_formula G σ t v
      rw [hf, show bit true = 1 by rfl, mul_one] at h
      omega
  obtain ⟨a, ha, haw⟩ := exists_wait G σ v (hq v)
  have hchain (s : ℕ) : (state G σ (a + 1 + s) v : ℤ) < 2 * (G.degree v : ℤ) := by
    induction s with
    | zero => simpa only [Nat.add_zero] using below_after_wait a haw
    | succ s ih => exact below_step (a + 1 + s) ih
  have h := hchain (t + T - (a + 1))
  rw [show a + 1 + (t + T - (a + 1)) = t + T by omega, orbit_periodic G σ hT] at h
  exact h

theorem residue_bounds {T : ℕ} (hT : state G σ T = σ)
    (hq : ∀ v, count G σ T v < (T : ℤ)) (t : ℕ) (v : V) :
    0 ≤ residue G σ t v ∧ residue G σ t v < (G.degree v : ℤ) := by
  unfold residue
  have h0 : 0 ≤ (state G σ t v : ℤ) := Nat.cast_nonneg _
  have h2 := state_below_double G σ hT hq t v
  cases hf : fire G σ t v
  · have hu : (state G σ t v : ℤ) < (G.degree v : ℤ) := by exact_mod_cast (fire_false G).mp hf
    simp only [bit, Bool.false_eq_true, if_false, mul_zero, sub_zero]
    exact ⟨h0, hu⟩
  · have hu : (G.degree v : ℤ) ≤ (state G σ t v : ℤ) := by exact_mod_cast (fire_true G).mp hf
    simp only [bit, if_true, mul_one]
    omega

theorem period_two_from_half (hG : G.Connected) {T : ℕ} (hT : 0 < T)
    (hp : state G σ T = σ) (hhalf : ∀ v, 2 * count G σ T v = (T : ℤ)) :
    state G σ 2 = σ ∧ state G σ 1 ≠ σ := by
  have hq (v : V) : count G σ T v < (T : ℤ) := by
    have h := hhalf v
    omega
  have hf : ∀ t v, fire G σ (t + T) v = fire G σ t v := orbit_fire_periodic G σ hp
  have hn := no_sector_changes G (fire G σ) hf (residue G σ)
    (residue_periodic G σ hp) (residue_bounds G σ hp hq) (residue_step G σ)
  have hdiff (v : V) : fire G σ 0 v ≠ fire G σ 1 v :=
    alternates_at_zero (fire G σ) hT hf hhalf hn v
  have hc (v : V) : count G σ 2 v = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, count_succ, show (1 : ℕ) = 0 + 1 by decide,
      count_succ, count_zero, zero_add]
    have h := hdiff v
    cases h0 : fire G σ 0 v <;> cases h1 : fire G σ 1 v <;> simp_all [bit]
  constructor
  · funext v
    have h := state_lap_count G σ 2 v
    simp only [lap, hc, sub_self, Finset.sum_const_zero, sub_zero] at h
    exact_mod_cast h
  · intro he
    obtain ⟨v⟩ := hG.nonempty
    apply hdiff v
    simp only [fire, state_zero, he]
    rfl

end ChipProof

open ChipProof

/-- Wang and Lannan, Theorem 1.2, using a finite local potential for the
non-clumpiness argument of Jiang, Scully and Zhang. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_10508.main := by
  intro V instF instEq G instAdj hG σ hl hu
  obtain ⟨a, T, hT, hp⟩ := eventual_orbit G σ
  let τ := state G σ a
  change state G τ T = τ at hp
  obtain ⟨q, hc⟩ := orbit_count G hG τ hp
  have hhal := activity_half G τ T q hT hc
    (by simpa only [τ, conserved G σ a] using hl)
    (by simpa only [τ, conserved G σ a] using hu)
  have hhalf (v : V) : 2 * count G τ T v = (T : ℤ) := by rw [hc v, hhal]
  obtain ⟨he, hn⟩ := period_two_from_half G τ hG hT hp hhalf
  refine ⟨a, ?_, ?_⟩
  · change state G σ (a + 2) = state G σ a
    rw [state_shift]
    exact he
  · change state G σ (a + 1) ≠ state G σ a
    rw [state_shift]
    exact hn

import OMAStatements.S_oeis_a288665

namespace A9

open OMA.S_oeis_a288665

/-- Expansion of a block word: none is 00, some false is 0110, some true is 010. -/
def ex : List (Option Bool) → List Bool
  | [] => []
  | none :: l => false :: false :: ex l
  | some false :: l => false :: true :: true :: false :: ex l
  | some true :: l => false :: true :: false :: ex l

def sg : List (Option Bool) → List (Option Bool)
  | [] => []
  | none :: l => some false :: sg l
  | some false :: l => some true :: none :: sg l
  | some true :: l => none :: none :: sg l

def c0 : List (Option Bool) → ℕ
  | [] => 0
  | none :: l => c0 l + 1
  | some false :: l => c0 l
  | some true :: l => c0 l

def c1 : List (Option Bool) → ℕ
  | [] => 0
  | none :: l => c1 l
  | some false :: l => c1 l + 1
  | some true :: l => c1 l

def c2 : List (Option Bool) → ℕ
  | [] => 0
  | none :: l => c2 l
  | some false :: l => c2 l
  | some true :: l => c2 l + 1

def bw : ℕ → List (Option Bool)
  | 0 => [none]
  | n + 1 => sg (bw n)

theorem scan_ex : ∀ l : List (Option Bool), scan (ex l) = ex (sg l)
  | [] => by simp [ex, sg, scan]
  | none :: l => by simp [ex, sg, scan, scan_ex l]
  | some false :: l => by simp [ex, sg, scan, scan_ex l]
  | some true :: l => by simp [ex, sg, scan, scan_ex l]

theorem len_ex : ∀ l : List (Option Bool),
    (ex l).length = 2 * c0 l + 4 * c1 l + 3 * c2 l
  | [] => by simp [ex, c0, c1, c2]
  | none :: l => by
    have h := len_ex l
    simp only [ex, c0, c1, c2, List.length_cons]
    omega
  | some false :: l => by
    have h := len_ex l
    simp only [ex, c0, c1, c2, List.length_cons]
    omega
  | some true :: l => by
    have h := len_ex l
    simp only [ex, c0, c1, c2, List.length_cons]
    omega

theorem c0_sg : ∀ l : List (Option Bool), c0 (sg l) = c1 l + 2 * c2 l
  | [] => by simp [sg, c0, c1, c2]
  | none :: l => by
    have h := c0_sg l
    simp only [sg, c0, c1, c2] <;> omega
  | some false :: l => by
    have h := c0_sg l
    simp only [sg, c0, c1, c2] <;> omega
  | some true :: l => by
    have h := c0_sg l
    simp only [sg, c0, c1, c2] <;> omega

theorem c1_sg : ∀ l : List (Option Bool), c1 (sg l) = c0 l
  | [] => by simp [sg, c0, c1]
  | none :: l => by
    have h := c1_sg l
    simp only [sg, c0, c1] <;> omega
  | some false :: l => by
    have h := c1_sg l
    simp only [sg, c0, c1] <;> omega
  | some true :: l => by
    have h := c1_sg l
    simp only [sg, c0, c1] <;> omega

theorem c2_sg : ∀ l : List (Option Bool), c2 (sg l) = c1 l
  | [] => by simp [sg, c1, c2]
  | none :: l => by
    have h := c2_sg l
    simp only [sg, c1, c2] <;> omega
  | some false :: l => by
    have h := c2_sg l
    simp only [sg, c1, c2] <;> omega
  | some true :: l => by
    have h := c2_sg l
    simp only [sg, c1, c2] <;> omega

theorem word_eq : ∀ n : ℕ, word n = ex (bw n) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show scan (word k) = ex (sg (bw k))
    rw [ih, scan_ex]

theorem len_word (j : ℕ) :
    (word j).length = 2 * c0 (bw j) + 4 * c1 (bw j) + 3 * c2 (bw j) := by
  rw [word_eq, len_ex]

theorem key : ∀ m : ℕ, (word m).length = a288668 m ∧
    (word (m + 1)).length = a288668 (m + 1) ∧
    (word (m + 2)).length = a288668 (m + 2) := by
  intro m
  induction m with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> first | decide | rfl | simp [word, scan, a288668]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    show (word (k + 3)).length = a288668 (k + 3)
    have e : a288668 (k + 3) = a288668 (k + 1) + 2 * a288668 k := by
      first | rfl | simp only [a288668]
    have l0 := len_word k
    have l1 := len_word (k + 1)
    have l3 := len_word (k + 3)
    have a1 : c0 (bw (k + 1)) = c1 (bw k) + 2 * c2 (bw k) := c0_sg (bw k)
    have a2 : c0 (bw (k + 2)) = c1 (bw (k + 1)) + 2 * c2 (bw (k + 1)) := c0_sg (bw (k + 1))
    have a3 : c0 (bw (k + 3)) = c1 (bw (k + 2)) + 2 * c2 (bw (k + 2)) := c0_sg (bw (k + 2))
    have b1 : c1 (bw (k + 1)) = c0 (bw k) := c1_sg (bw k)
    have b2 : c1 (bw (k + 2)) = c0 (bw (k + 1)) := c1_sg (bw (k + 1))
    have b3 : c1 (bw (k + 3)) = c0 (bw (k + 2)) := c1_sg (bw (k + 2))
    have d1 : c2 (bw (k + 1)) = c1 (bw k) := c2_sg (bw k)
    have d2 : c2 (bw (k + 2)) = c1 (bw (k + 1)) := c2_sg (bw (k + 1))
    have d3 : c2 (bw (k + 3)) = c1 (bw (k + 2)) := c2_sg (bw (k + 2))
    omega

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a288665.main := by
  intro n
  exact (A9.key n).1

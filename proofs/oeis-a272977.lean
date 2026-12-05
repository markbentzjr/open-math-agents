import OMAStatements.S_oeis_a272977

-- Problem: A272977 (representations n = x^2 + y^2 + z^2 + w^2 with 3 x^2 y + z^2 w a square)
-- Upstream: statements/oeis-a272977.lean (declaration OMA.S_oeis_a272977.main)
-- Credit: @Coglizer
--
-- Disproof. The statement says a(n) = 1 only for n in a finite list or n = 16^k * m with m in a
-- second finite list. But a(13884) = 1: the only admissible tuple is (x, y, z, w) =
-- (41, 51, 41, -89), where 41^2 + 51^2 + 41^2 + 89^2 = 13884 and
-- 3 * 41^2 * 51 - 41^2 * 89 = 107584 = 328^2, while 13884 is in neither list.
--
-- Uniqueness is a finite search. Since 13884 = 0 mod 4, the four numbers share a parity, so the
-- search runs over x < 118, z <= x and y < 118 of that parity (one kernel-checked slice per x).
-- Non-squares are certified by k^2 < m < (k + 1)^2, so no square-root correctness is needed.

namespace A272977

open OMA.S_oeis_a272977

/-- One binary step of an integer square root. -/
def bstep (r w b : ℕ) : ℕ := cond (Nat.ble ((w + b) * (w + b)) r) (w + b) w

/-- Candidate square root, 7 binary steps. Used only through certificates. -/
def bs7 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r 0 64) 32) 16) 8) 4) 2) 1

/-- Candidate square root, 12 binary steps. Used only through certificates. -/
def bs12 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r
    (bstep r (bstep r 0 2048) 1024) 512) 256) 128) 64) 32) 16) 8) 4) 2) 1

/-- Certificate that `m` is not a square: `k ^ 2 < m < (k + 1) ^ 2`. -/
def notSqB (k m : ℕ) : Bool := Nat.blt (k * k) m && Nat.blt m ((k + 1) * (k + 1))

def g2 (x y z w p q : ℕ) : Bool :=
  notSqB (bs12 (p + q)) (p + q) &&
    (Nat.blt p q || notSqB (bs12 (p - q)) (p - q) ||
      (Nat.beq x 41 && Nat.beq y 51 && Nat.beq z 41 && Nat.beq w 89))

def f2 (x y z r k : ℕ) : Bool :=
  notSqB k r || (Nat.beq (k * k) r && g2 x y z k (3 * x * x * y) (z * z * k))

def f1 (x y z s : ℕ) : Bool :=
  cond (Nat.blt s 13884) (f2 x y z (13884 - s) (bs7 (13884 - s))) true

/-- All `z ≤ x` and `y < 118` with the parity of `x`. -/
def chk (x : ℕ) : Bool :=
  (List.range ((x - x % 2) / 2 + 1)).all fun i => (List.range 59).all fun j =>
    f1 x (x % 2 + 2 * j) (x % 2 + 2 * i)
      (x * x + (x % 2 + 2 * j) * (x % 2 + 2 * j) + (x % 2 + 2 * i) * (x % 2 + 2 * i))

lemma c_x0 : chk 0 = true := by decide +kernel

lemma c_x1 : chk 1 = true := by decide +kernel

lemma c_x2 : chk 2 = true := by decide +kernel

lemma c_x3 : chk 3 = true := by decide +kernel

lemma c_x4 : chk 4 = true := by decide +kernel

lemma c_x5 : chk 5 = true := by decide +kernel

lemma c_x6 : chk 6 = true := by decide +kernel

lemma c_x7 : chk 7 = true := by decide +kernel

lemma c_x8 : chk 8 = true := by decide +kernel

lemma c_x9 : chk 9 = true := by decide +kernel

lemma c_x10 : chk 10 = true := by decide +kernel

lemma c_x11 : chk 11 = true := by decide +kernel

lemma c_x12 : chk 12 = true := by decide +kernel

lemma c_x13 : chk 13 = true := by decide +kernel

lemma c_x14 : chk 14 = true := by decide +kernel

lemma c_x15 : chk 15 = true := by decide +kernel

lemma c_x16 : chk 16 = true := by decide +kernel

lemma c_x17 : chk 17 = true := by decide +kernel

lemma c_x18 : chk 18 = true := by decide +kernel

lemma c_x19 : chk 19 = true := by decide +kernel

lemma c_x20 : chk 20 = true := by decide +kernel

lemma c_x21 : chk 21 = true := by decide +kernel

lemma c_x22 : chk 22 = true := by decide +kernel

lemma c_x23 : chk 23 = true := by decide +kernel

lemma c_x24 : chk 24 = true := by decide +kernel

lemma c_x25 : chk 25 = true := by decide +kernel

lemma c_x26 : chk 26 = true := by decide +kernel

lemma c_x27 : chk 27 = true := by decide +kernel

lemma c_x28 : chk 28 = true := by decide +kernel

lemma c_x29 : chk 29 = true := by decide +kernel

lemma c_x30 : chk 30 = true := by decide +kernel

lemma c_x31 : chk 31 = true := by decide +kernel

lemma c_x32 : chk 32 = true := by decide +kernel

lemma c_x33 : chk 33 = true := by decide +kernel

lemma c_x34 : chk 34 = true := by decide +kernel

lemma c_x35 : chk 35 = true := by decide +kernel

lemma c_x36 : chk 36 = true := by decide +kernel

lemma c_x37 : chk 37 = true := by decide +kernel

lemma c_x38 : chk 38 = true := by decide +kernel

lemma c_x39 : chk 39 = true := by decide +kernel

lemma c_x40 : chk 40 = true := by decide +kernel

lemma c_x41 : chk 41 = true := by decide +kernel

lemma c_x42 : chk 42 = true := by decide +kernel

lemma c_x43 : chk 43 = true := by decide +kernel

lemma c_x44 : chk 44 = true := by decide +kernel

lemma c_x45 : chk 45 = true := by decide +kernel

lemma c_x46 : chk 46 = true := by decide +kernel

lemma c_x47 : chk 47 = true := by decide +kernel

lemma c_x48 : chk 48 = true := by decide +kernel

lemma c_x49 : chk 49 = true := by decide +kernel

lemma c_x50 : chk 50 = true := by decide +kernel

lemma c_x51 : chk 51 = true := by decide +kernel

lemma c_x52 : chk 52 = true := by decide +kernel

lemma c_x53 : chk 53 = true := by decide +kernel

lemma c_x54 : chk 54 = true := by decide +kernel

lemma c_x55 : chk 55 = true := by decide +kernel

lemma c_x56 : chk 56 = true := by decide +kernel

lemma c_x57 : chk 57 = true := by decide +kernel

lemma c_x58 : chk 58 = true := by decide +kernel

lemma c_x59 : chk 59 = true := by decide +kernel

lemma c_x60 : chk 60 = true := by decide +kernel

lemma c_x61 : chk 61 = true := by decide +kernel

lemma c_x62 : chk 62 = true := by decide +kernel

lemma c_x63 : chk 63 = true := by decide +kernel

lemma c_x64 : chk 64 = true := by decide +kernel

lemma c_x65 : chk 65 = true := by decide +kernel

lemma c_x66 : chk 66 = true := by decide +kernel

lemma c_x67 : chk 67 = true := by decide +kernel

lemma c_x68 : chk 68 = true := by decide +kernel

lemma c_x69 : chk 69 = true := by decide +kernel

lemma c_x70 : chk 70 = true := by decide +kernel

lemma c_x71 : chk 71 = true := by decide +kernel

lemma c_x72 : chk 72 = true := by decide +kernel

lemma c_x73 : chk 73 = true := by decide +kernel

lemma c_x74 : chk 74 = true := by decide +kernel

lemma c_x75 : chk 75 = true := by decide +kernel

lemma c_x76 : chk 76 = true := by decide +kernel

lemma c_x77 : chk 77 = true := by decide +kernel

lemma c_x78 : chk 78 = true := by decide +kernel

lemma c_x79 : chk 79 = true := by decide +kernel

lemma c_x80 : chk 80 = true := by decide +kernel

lemma c_x81 : chk 81 = true := by decide +kernel

lemma c_x82 : chk 82 = true := by decide +kernel

lemma c_x83 : chk 83 = true := by decide +kernel

lemma c_x84 : chk 84 = true := by decide +kernel

lemma c_x85 : chk 85 = true := by decide +kernel

lemma c_x86 : chk 86 = true := by decide +kernel

lemma c_x87 : chk 87 = true := by decide +kernel

lemma c_x88 : chk 88 = true := by decide +kernel

lemma c_x89 : chk 89 = true := by decide +kernel

lemma c_x90 : chk 90 = true := by decide +kernel

lemma c_x91 : chk 91 = true := by decide +kernel

lemma c_x92 : chk 92 = true := by decide +kernel

lemma c_x93 : chk 93 = true := by decide +kernel

lemma c_x94 : chk 94 = true := by decide +kernel

lemma c_x95 : chk 95 = true := by decide +kernel

lemma c_x96 : chk 96 = true := by decide +kernel

lemma c_x97 : chk 97 = true := by decide +kernel

lemma c_x98 : chk 98 = true := by decide +kernel

lemma c_x99 : chk 99 = true := by decide +kernel

lemma c_x100 : chk 100 = true := by decide +kernel

lemma c_x101 : chk 101 = true := by decide +kernel

lemma c_x102 : chk 102 = true := by decide +kernel

lemma c_x103 : chk 103 = true := by decide +kernel

lemma c_x104 : chk 104 = true := by decide +kernel

lemma c_x105 : chk 105 = true := by decide +kernel

lemma c_x106 : chk 106 = true := by decide +kernel

lemma c_x107 : chk 107 = true := by decide +kernel

lemma c_x108 : chk 108 = true := by decide +kernel

lemma c_x109 : chk 109 = true := by decide +kernel

lemma c_x110 : chk 110 = true := by decide +kernel

lemma c_x111 : chk 111 = true := by decide +kernel

lemma c_x112 : chk 112 = true := by decide +kernel

lemma c_x113 : chk 113 = true := by decide +kernel

lemma c_x114 : chk 114 = true := by decide +kernel

lemma c_x115 : chk 115 = true := by decide +kernel

lemma c_x116 : chk 116 = true := by decide +kernel

lemma c_x117 : chk 117 = true := by decide +kernel

lemma c_lt_0 : ∀ x < 0 + 1, chk x = true := by
  intro x hx
  obtain rfl : x = 0 := by omega
  exact c_x0

lemma c_lt_1 : ∀ x < 1 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_0 x h
  · exact c_x1

lemma c_lt_2 : ∀ x < 2 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_1 x h
  · exact c_x2

lemma c_lt_3 : ∀ x < 3 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_2 x h
  · exact c_x3

lemma c_lt_4 : ∀ x < 4 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_3 x h
  · exact c_x4

lemma c_lt_5 : ∀ x < 5 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_4 x h
  · exact c_x5

lemma c_lt_6 : ∀ x < 6 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_5 x h
  · exact c_x6

lemma c_lt_7 : ∀ x < 7 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_6 x h
  · exact c_x7

lemma c_lt_8 : ∀ x < 8 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_7 x h
  · exact c_x8

lemma c_lt_9 : ∀ x < 9 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_8 x h
  · exact c_x9

lemma c_lt_10 : ∀ x < 10 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_9 x h
  · exact c_x10

lemma c_lt_11 : ∀ x < 11 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_10 x h
  · exact c_x11

lemma c_lt_12 : ∀ x < 12 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_11 x h
  · exact c_x12

lemma c_lt_13 : ∀ x < 13 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_12 x h
  · exact c_x13

lemma c_lt_14 : ∀ x < 14 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_13 x h
  · exact c_x14

lemma c_lt_15 : ∀ x < 15 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_14 x h
  · exact c_x15

lemma c_lt_16 : ∀ x < 16 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_15 x h
  · exact c_x16

lemma c_lt_17 : ∀ x < 17 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_16 x h
  · exact c_x17

lemma c_lt_18 : ∀ x < 18 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_17 x h
  · exact c_x18

lemma c_lt_19 : ∀ x < 19 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_18 x h
  · exact c_x19

lemma c_lt_20 : ∀ x < 20 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_19 x h
  · exact c_x20

lemma c_lt_21 : ∀ x < 21 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_20 x h
  · exact c_x21

lemma c_lt_22 : ∀ x < 22 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_21 x h
  · exact c_x22

lemma c_lt_23 : ∀ x < 23 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_22 x h
  · exact c_x23

lemma c_lt_24 : ∀ x < 24 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_23 x h
  · exact c_x24

lemma c_lt_25 : ∀ x < 25 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_24 x h
  · exact c_x25

lemma c_lt_26 : ∀ x < 26 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_25 x h
  · exact c_x26

lemma c_lt_27 : ∀ x < 27 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_26 x h
  · exact c_x27

lemma c_lt_28 : ∀ x < 28 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_27 x h
  · exact c_x28

lemma c_lt_29 : ∀ x < 29 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_28 x h
  · exact c_x29

lemma c_lt_30 : ∀ x < 30 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_29 x h
  · exact c_x30

lemma c_lt_31 : ∀ x < 31 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_30 x h
  · exact c_x31

lemma c_lt_32 : ∀ x < 32 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_31 x h
  · exact c_x32

lemma c_lt_33 : ∀ x < 33 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_32 x h
  · exact c_x33

lemma c_lt_34 : ∀ x < 34 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_33 x h
  · exact c_x34

lemma c_lt_35 : ∀ x < 35 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_34 x h
  · exact c_x35

lemma c_lt_36 : ∀ x < 36 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_35 x h
  · exact c_x36

lemma c_lt_37 : ∀ x < 37 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_36 x h
  · exact c_x37

lemma c_lt_38 : ∀ x < 38 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_37 x h
  · exact c_x38

lemma c_lt_39 : ∀ x < 39 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_38 x h
  · exact c_x39

lemma c_lt_40 : ∀ x < 40 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_39 x h
  · exact c_x40

lemma c_lt_41 : ∀ x < 41 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_40 x h
  · exact c_x41

lemma c_lt_42 : ∀ x < 42 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_41 x h
  · exact c_x42

lemma c_lt_43 : ∀ x < 43 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_42 x h
  · exact c_x43

lemma c_lt_44 : ∀ x < 44 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_43 x h
  · exact c_x44

lemma c_lt_45 : ∀ x < 45 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_44 x h
  · exact c_x45

lemma c_lt_46 : ∀ x < 46 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_45 x h
  · exact c_x46

lemma c_lt_47 : ∀ x < 47 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_46 x h
  · exact c_x47

lemma c_lt_48 : ∀ x < 48 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_47 x h
  · exact c_x48

lemma c_lt_49 : ∀ x < 49 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_48 x h
  · exact c_x49

lemma c_lt_50 : ∀ x < 50 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_49 x h
  · exact c_x50

lemma c_lt_51 : ∀ x < 51 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_50 x h
  · exact c_x51

lemma c_lt_52 : ∀ x < 52 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_51 x h
  · exact c_x52

lemma c_lt_53 : ∀ x < 53 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_52 x h
  · exact c_x53

lemma c_lt_54 : ∀ x < 54 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_53 x h
  · exact c_x54

lemma c_lt_55 : ∀ x < 55 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_54 x h
  · exact c_x55

lemma c_lt_56 : ∀ x < 56 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_55 x h
  · exact c_x56

lemma c_lt_57 : ∀ x < 57 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_56 x h
  · exact c_x57

lemma c_lt_58 : ∀ x < 58 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_57 x h
  · exact c_x58

lemma c_lt_59 : ∀ x < 59 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_58 x h
  · exact c_x59

lemma c_lt_60 : ∀ x < 60 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_59 x h
  · exact c_x60

lemma c_lt_61 : ∀ x < 61 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_60 x h
  · exact c_x61

lemma c_lt_62 : ∀ x < 62 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_61 x h
  · exact c_x62

lemma c_lt_63 : ∀ x < 63 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_62 x h
  · exact c_x63

lemma c_lt_64 : ∀ x < 64 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_63 x h
  · exact c_x64

lemma c_lt_65 : ∀ x < 65 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_64 x h
  · exact c_x65

lemma c_lt_66 : ∀ x < 66 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_65 x h
  · exact c_x66

lemma c_lt_67 : ∀ x < 67 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_66 x h
  · exact c_x67

lemma c_lt_68 : ∀ x < 68 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_67 x h
  · exact c_x68

lemma c_lt_69 : ∀ x < 69 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_68 x h
  · exact c_x69

lemma c_lt_70 : ∀ x < 70 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_69 x h
  · exact c_x70

lemma c_lt_71 : ∀ x < 71 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_70 x h
  · exact c_x71

lemma c_lt_72 : ∀ x < 72 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_71 x h
  · exact c_x72

lemma c_lt_73 : ∀ x < 73 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_72 x h
  · exact c_x73

lemma c_lt_74 : ∀ x < 74 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_73 x h
  · exact c_x74

lemma c_lt_75 : ∀ x < 75 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_74 x h
  · exact c_x75

lemma c_lt_76 : ∀ x < 76 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_75 x h
  · exact c_x76

lemma c_lt_77 : ∀ x < 77 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_76 x h
  · exact c_x77

lemma c_lt_78 : ∀ x < 78 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_77 x h
  · exact c_x78

lemma c_lt_79 : ∀ x < 79 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_78 x h
  · exact c_x79

lemma c_lt_80 : ∀ x < 80 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_79 x h
  · exact c_x80

lemma c_lt_81 : ∀ x < 81 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_80 x h
  · exact c_x81

lemma c_lt_82 : ∀ x < 82 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_81 x h
  · exact c_x82

lemma c_lt_83 : ∀ x < 83 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_82 x h
  · exact c_x83

lemma c_lt_84 : ∀ x < 84 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_83 x h
  · exact c_x84

lemma c_lt_85 : ∀ x < 85 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_84 x h
  · exact c_x85

lemma c_lt_86 : ∀ x < 86 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_85 x h
  · exact c_x86

lemma c_lt_87 : ∀ x < 87 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_86 x h
  · exact c_x87

lemma c_lt_88 : ∀ x < 88 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_87 x h
  · exact c_x88

lemma c_lt_89 : ∀ x < 89 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_88 x h
  · exact c_x89

lemma c_lt_90 : ∀ x < 90 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_89 x h
  · exact c_x90

lemma c_lt_91 : ∀ x < 91 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_90 x h
  · exact c_x91

lemma c_lt_92 : ∀ x < 92 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_91 x h
  · exact c_x92

lemma c_lt_93 : ∀ x < 93 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_92 x h
  · exact c_x93

lemma c_lt_94 : ∀ x < 94 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_93 x h
  · exact c_x94

lemma c_lt_95 : ∀ x < 95 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_94 x h
  · exact c_x95

lemma c_lt_96 : ∀ x < 96 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_95 x h
  · exact c_x96

lemma c_lt_97 : ∀ x < 97 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_96 x h
  · exact c_x97

lemma c_lt_98 : ∀ x < 98 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_97 x h
  · exact c_x98

lemma c_lt_99 : ∀ x < 99 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_98 x h
  · exact c_x99

lemma c_lt_100 : ∀ x < 100 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_99 x h
  · exact c_x100

lemma c_lt_101 : ∀ x < 101 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_100 x h
  · exact c_x101

lemma c_lt_102 : ∀ x < 102 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_101 x h
  · exact c_x102

lemma c_lt_103 : ∀ x < 103 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_102 x h
  · exact c_x103

lemma c_lt_104 : ∀ x < 104 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_103 x h
  · exact c_x104

lemma c_lt_105 : ∀ x < 105 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_104 x h
  · exact c_x105

lemma c_lt_106 : ∀ x < 106 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_105 x h
  · exact c_x106

lemma c_lt_107 : ∀ x < 107 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_106 x h
  · exact c_x107

lemma c_lt_108 : ∀ x < 108 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_107 x h
  · exact c_x108

lemma c_lt_109 : ∀ x < 109 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_108 x h
  · exact c_x109

lemma c_lt_110 : ∀ x < 110 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_109 x h
  · exact c_x110

lemma c_lt_111 : ∀ x < 111 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_110 x h
  · exact c_x111

lemma c_lt_112 : ∀ x < 112 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_111 x h
  · exact c_x112

lemma c_lt_113 : ∀ x < 113 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_112 x h
  · exact c_x113

lemma c_lt_114 : ∀ x < 114 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_113 x h
  · exact c_x114

lemma c_lt_115 : ∀ x < 115 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_114 x h
  · exact c_x115

lemma c_lt_116 : ∀ x < 116 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_115 x h
  · exact c_x116

lemma c_lt_117 : ∀ x < 117 + 1, chk x = true := by
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
  · exact c_lt_116 x h
  · exact c_x117

lemma chk_all : ∀ x < 118, chk x = true := c_lt_117

lemma blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

lemma lt_blt {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

lemma notSq_sound (k m : ℕ) (h : notSqB k m = true) : ¬ IsSquare ((m : ℕ) : ℤ) := by
  unfold notSqB at h
  rw [Bool.and_eq_true] at h
  have h1 := blt_lt h.1
  have h2 := blt_lt h.2
  rintro ⟨r, hr⟩
  obtain ⟨u, hu | hu⟩ := Int.eq_nat_or_neg r
  all_goals
    have hm : m = u * u := by
      have : ((m : ℕ) : ℤ) = ((u * u : ℕ) : ℤ) := by rw [hr, hu]; push_cast; ring
      exact_mod_cast this
    rw [hm] at h1 h2
    have a1 : k < u := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
      omega
    have a2 : u < k + 1 := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
      omega
    omega

lemma sqmod (a : ℕ) : ∃ t, a * a = 4 * t + a % 2 := by
  obtain ⟨q, hq | hq⟩ : ∃ q, a = 2 * q ∨ a = 2 * q + 1 := ⟨a / 2, by omega⟩
  · exact ⟨q * q, by subst hq; have : 2 * q % 2 = 0 := by omega
                     rw [this]; ring⟩
  · exact ⟨q * q + q, by subst hq; have : (2 * q + 1) % 2 = 1 := by omega
                         rw [this]; ring⟩

lemma chk_sound (x y z : ℕ) (hx : x < 118) (hy : y < 118) (hz : z ≤ x)
    (hpy : x % 2 = y % 2) (hpz : x % 2 = z % 2) :
    f1 x y z (x * x + y * y + z * z) = true := by
  have h := chk_all x hx
  unfold chk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h2 := h (z / 2) (by omega) (y / 2) (by omega)
  have ey : x % 2 + 2 * (y / 2) = y := by omega
  have ez : x % 2 + 2 * (z / 2) = z := by omega
  rw [ey, ez] at h2
  exact h2

lemma core (x y z v : ℕ) (hv : 1 ≤ v) (hzx : z ≤ x)
    (hsum : x * x + y * y + z * z + v * v = 13884) :
    ¬ IsSquare (((3 * x * x * y + z * z * v : ℕ)) : ℤ) ∧
      ((3 * x * x * y < z * z * v ∨ ¬ IsSquare (((3 * x * x * y - z * z * v : ℕ)) : ℤ)) ∨
        ((x = 41 ∧ y = 51) ∧ z = 41) ∧ v = 89) := by
  have hx : x < 118 := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  have hy : y < 118 := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  have hvv : 1 * 1 ≤ v * v := Nat.mul_le_mul hv hv
  have hs : x * x + y * y + z * z < 13884 := by omega
  have hr : 13884 - (x * x + y * y + z * z) = v * v := by omega
  have hpar : x % 2 = y % 2 ∧ x % 2 = z % 2 := by
    obtain ⟨t1, e1⟩ := sqmod x
    obtain ⟨t2, e2⟩ := sqmod y
    obtain ⟨t3, e3⟩ := sqmod z
    obtain ⟨t4, e4⟩ := sqmod v
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2 <;>
    rw [hx2] at e1 <;> rw [hy2] at e2 <;> rw [hz2] at e3 <;> rw [hv2] at e4 <;>
    rw [hx2, hy2, hz2] <;> omega
  have hf := chk_sound x y z hx hy hzx hpar.1 hpar.2
  unfold f1 at hf
  rw [lt_blt hs, cond_true, hr] at hf
  unfold f2 at hf
  rw [Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exfalso
    exact notSq_sound _ (v * v) hf ⟨(v : ℤ), by push_cast; ring⟩
  · rw [Bool.and_eq_true] at hf
    obtain ⟨hb, hg⟩ := hf
    have hbv : bs7 (v * v) = v := Nat.mul_self_inj.1 (Nat.eq_of_beq_eq_true hb)
    rw [hbv] at hg
    unfold g2 at hg
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hg
    obtain ⟨hg1, hg2⟩ := hg
    refine ⟨notSq_sound _ _ hg1, ?_⟩
    rcases hg2 with (h1 | h1) | h1
    · exact Or.inl (Or.inl (blt_lt h1))
    · exact Or.inl (Or.inr (notSq_sound _ _ h1))
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1
      exact Or.inr ⟨⟨⟨Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2⟩,
        Nat.eq_of_beq_eq_true e3⟩, Nat.eq_of_beq_eq_true e4⟩

lemma only (x y z : ℕ) (w : ℤ) (h : P 13884 x y z w) :
    x = 41 ∧ y = 51 ∧ z = 41 ∧ w = -89 := by
  obtain ⟨hw, hzx, hsq, hsum⟩ := h
  have h' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + w ^ 2 = 13884 := by exact_mod_cast hsum
  obtain ⟨v, hwv | hwv⟩ := Int.eq_nat_or_neg w
  · subst hwv
    exfalso
    have hv : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; exact absurd rfl hw
      · exact h0
    have hsumN : x * x + y * y + z * z + v * v = 13884 := by
      have : ((x * x + y * y + z * z + v * v : ℕ) : ℤ) = ((13884 : ℕ) : ℤ) := by
        push_cast; linear_combination h'
      exact_mod_cast this
    obtain ⟨hf1, -⟩ := core x y z v hv hzx hsumN
    apply hf1
    have e : (((3 * x * x * y + z * z * v : ℕ)) : ℤ) =
        3 * (x : ℤ) ^ 2 * (y : ℤ) + (z : ℤ) ^ 2 * (v : ℤ) := by push_cast; ring
    rw [e]; exact hsq
  · subst hwv
    have hv : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; exact absurd (by simp) hw
      · exact h0
    have hsumN : x * x + y * y + z * z + v * v = 13884 := by
      have : ((x * x + y * y + z * z + v * v : ℕ) : ℤ) = ((13884 : ℕ) : ℤ) := by
        push_cast; linear_combination h'
      exact_mod_cast this
    obtain ⟨-, hf2⟩ := core x y z v hv hzx hsumN
    have hval : 3 * (x : ℤ) ^ 2 * (y : ℤ) + (z : ℤ) ^ 2 * (-(v : ℤ)) =
        ((3 * x * x * y : ℕ) : ℤ) - ((z * z * v : ℕ) : ℤ) := by push_cast; ring
    have hnn : (0 : ℤ) ≤ ((3 * x * x * y : ℕ) : ℤ) - ((z * z * v : ℕ) : ℤ) := by
      rw [← hval]; exact hsq.nonneg
    have hle : z * z * v ≤ 3 * x * x * y := by
      have : ((z * z * v : ℕ) : ℤ) ≤ ((3 * x * x * y : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    have hsq' : IsSquare (((3 * x * x * y - z * z * v : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hle, ← hval]; exact hsq
    rcases hf2 with (h1 | h1) | h1
    · omega
    · exact absurd hsq' h1
    · obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1
      refine ⟨e1, e2, e3, ?_⟩
      rw [e4]; rfl

lemma a_eq : a 13884 = 1 := by
  have hset : {t : ℕ × ℕ × ℕ × ℤ | P 13884 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {((41 : ℕ), (51 : ℕ), (41 : ℕ), (-89 : ℤ))} := by
    ext ⟨x, y, z, w⟩
    constructor
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ := only x y z w h
      subst e1; subst e2; subst e3; subst e4
      rfl
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ : x = 41 ∧ y = 51 ∧ z = 41 ∧ w = -89 := by
        simpa [Prod.ext_iff] using h
      subst e1; subst e2; subst e3; subst e4
      exact ⟨by norm_num, le_rfl, ⟨328, by norm_num⟩, by norm_num⟩
  unfold a
  rw [hset, Set.ncard_singleton]

end A272977

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272977.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 13884 (by norm_num)
  rcases h2 A272977.a_eq with h3 | ⟨k, m, hm, hk⟩
  · exact absurd h3 (by decide)
  · have hk4 : k < 4 := by
      by_contra hge
      have h16 : 16 ^ 4 ≤ 16 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp at hm
        · exact h0
      nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    interval_cases k <;> rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

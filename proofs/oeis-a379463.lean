import OMAStatements.S_oeis_a379463

namespace OMA.P379463

open OMA.S_oeis_a379463

lemma L1 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B) :
    (Nat.choose A' B' : ℚ) * ((A' : ℚ) - (B' : ℚ)) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  by_cases h : B ≤ A + 1
  · have h1 := Nat.choose_mul_succ_eq A B
    have q : (Nat.choose A B : ℚ) * ((A : ℚ) + 1)
        = (Nat.choose (A + 1) B : ℚ) * (((A + 1 - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination -q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L2 (A B A' B' : ℕ) (hA : A' = A) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (Nat.choose A B : ℚ) * ((A : ℚ) - (B : ℚ)) := by
  rw [hA, hB]
  by_cases h : B ≤ A
  · have h1 := Nat.choose_succ_right_eq A B
    have q : (Nat.choose A (B + 1) : ℚ) * ((B : ℚ) + 1)
        = (Nat.choose A B : ℚ) * (((A - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L3 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  have h1 := Nat.add_one_mul_choose_eq A B
  have q : ((A : ℚ) + 1) * (Nat.choose A B : ℚ)
      = (Nat.choose (A + 1) (B + 1) : ℚ) * ((B : ℚ) + 1) := by exact_mod_cast h1
  push_cast at q ⊢
  linear_combination -q

/-- Polynomial expressions in two variables with integer coefficients. -/
inductive PE where
  | c : ℤ → PE
  | x : PE
  | y : PE
  | add : PE → PE → PE
  | mul : PE → PE → PE

/-- Evaluation of a polynomial expression. -/
def PE.ev (X Y : ℚ) : PE → ℚ
  | .c n => (n : ℚ)
  | .x => X
  | .y => Y
  | .add p q => PE.ev X Y p + PE.ev X Y q
  | .mul p q => PE.ev X Y p * PE.ev X Y q

/-- Substitution of `y + 1` for `y`. -/
def PE.shift : PE → PE
  | .c n => .c n
  | .x => .x
  | .y => .add .y (.c 1)
  | .add p q => .add (PE.shift p) (PE.shift q)
  | .mul p q => .mul (PE.shift p) (PE.shift q)

theorem PE.ev_shift (X Y : ℚ) (p : PE) : PE.ev X (Y + 1) p = PE.ev X Y (PE.shift p) := by
  induction p with
  | c n => simp [PE.ev, PE.shift]
  | x => simp [PE.ev, PE.shift]
  | y => simp [PE.ev, PE.shift]
  | add p q hp hq => simp only [PE.ev, PE.shift, hp, hq]
  | mul p q hp hq => simp only [PE.ev, PE.shift, hp, hq]

theorem PE.ev_y_mul (X : ℚ) (p : PE) : PE.ev X 0 (PE.mul PE.y p) = 0 := by
  simp [PE.ev]

/-- Value of a coefficient list in one variable. -/
def ev1 (X : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: p => (a : ℚ) + X * ev1 X p

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

def smul1 (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: q => (a * b) :: smul1 a q

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

theorem ev1_add1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (add1 p q) = ev1 X p + ev1 X q
  | [], q => by simp [add1, ev1]
  | a :: p, [] => by simp [add1, ev1]
  | a :: p, b :: q => by
      simp only [add1, ev1, ev1_add1 X p q]
      push_cast
      ring

theorem ev1_smul1 (X : ℚ) (a : ℤ) : ∀ q : List ℤ, ev1 X (smul1 a q) = (a : ℚ) * ev1 X q
  | [] => by simp [smul1, ev1]
  | b :: q => by
      simp only [smul1, ev1, ev1_smul1 X a q]
      push_cast
      ring

theorem ev1_mul1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (mul1 p q) = ev1 X p * ev1 X q
  | [], q => by simp [mul1, ev1]
  | a :: p, q => by
      simp only [mul1, ev1_add1, ev1_smul1, ev1, ev1_mul1 X p q]
      push_cast
      ring

/-- Value of a coefficient table in two variables. -/
def ev2 (X Y : ℚ) : List (List ℤ) → ℚ
  | [] => 0
  | a :: p => ev1 X a + Y * ev2 X Y p

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q

def smul2 (a : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | b :: q => mul1 a b :: smul2 a q

def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: p, q => add2 (smul2 a q) ([] :: mul2 p q)

theorem ev2_add2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (add2 p q) = ev2 X Y p + ev2 X Y q
  | [], q => by simp [add2, ev2]
  | a :: p, [] => by simp [add2, ev2]
  | a :: p, b :: q => by
      simp only [add2, ev2, ev1_add1, ev2_add2 X Y p q]
      ring

theorem ev2_smul2 (X Y : ℚ) (a : List ℤ) :
    ∀ q : List (List ℤ), ev2 X Y (smul2 a q) = ev1 X a * ev2 X Y q
  | [] => by simp [smul2, ev2]
  | b :: q => by
      simp only [smul2, ev2, ev1_mul1, ev2_smul2 X Y a q]
      ring

theorem ev2_mul2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (mul2 p q) = ev2 X Y p * ev2 X Y q
  | [], q => by simp [mul2, ev2]
  | a :: p, q => by
      simp only [mul2, ev2_add2, ev2_smul2, ev2, ev1, ev2_mul2 X Y p q]
      ring

/-- Strict copy of a coefficient list (continuation passing, forces every entry). -/
def frK {α : Type} : List ℤ → (List ℤ → α) → α
  | [], K => K []
  | a :: p, K => frK p (fun r =>
      match a with
      | Int.ofNat 0 => K ((0 : ℤ) :: r)
      | Int.ofNat (n + 1) => K (Int.ofNat (n + 1) :: r)
      | Int.negSucc 0 => K (Int.negSucc 0 :: r)
      | Int.negSucc (n + 1) => K (Int.negSucc (n + 1) :: r))

theorem frK_eq {α : Type} (l : List ℤ) : ∀ K : List ℤ → α, frK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [frK, ih]
    split <;> rfl

/-- Strict copy of a coefficient table. -/
def ftK {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], K => K []
  | a :: p, K => ftK p (fun r => frK a (fun b => K (b :: r)))

theorem ftK_eq {α : Type} (l : List (List ℤ)) : ∀ K : List (List ℤ) → α, ftK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [ftK, ih, frK_eq]

/-- Strict copy of a coefficient table. -/
def sT (t : List (List ℤ)) : List (List ℤ) := ftK t (fun r => r)

theorem sT_eq (t : List (List ℤ)) : sT t = t := by
  unfold sT
  rw [ftK_eq]

/-- Coefficient table of a polynomial expression. -/
def PE.nf : PE → List (List ℤ)
  | .c n => [[n]]
  | .x => [[0, 1]]
  | .y => [[], [1]]
  | .add p q => sT (add2 (PE.nf p) (PE.nf q))
  | .mul p q => sT (mul2 (PE.nf p) (PE.nf q))

theorem PE.ev_nf (X Y : ℚ) (p : PE) : ev2 X Y (PE.nf p) = PE.ev X Y p := by
  induction p with
  | c n => simp [PE.nf, PE.ev, ev2, ev1]
  | x => simp [PE.nf, PE.ev, ev2, ev1]
  | y => simp [PE.nf, PE.ev, ev2, ev1]
  | add p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_add2, hp, hq]
  | mul p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_mul2, hp, hq]

def z1 : List ℤ → Bool
  | [] => true
  | a :: p => (a == 0) && z1 p

def z2 : List (List ℤ) → Bool
  | [] => true
  | a :: p => z1 a && z2 p

theorem ev1_z1 (X : ℚ) : ∀ p : List ℤ, z1 p = true → ev1 X p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z1, Bool.and_eq_true, beq_iff_eq] at h
      simp [ev1, h.1, ev1_z1 X p h.2]

theorem ev2_z2 (X Y : ℚ) : ∀ p : List (List ℤ), z2 p = true → ev2 X Y p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z2, Bool.and_eq_true] at h
      simp [ev2, ev1_z1 X a h.1, ev2_z2 X Y p h.2]

theorem PE.zero_of (p : PE) (h : z2 (PE.nf p) = true) (X Y : ℚ) : PE.ev X Y p = 0 := by
  rw [← PE.ev_nf]
  exact ev2_z2 X Y _ h

theorem PE.eq_of (p q : PE) (h : z2 (PE.nf (PE.add p (PE.mul (PE.c (-1)) q))) = true)
    (X Y : ℚ) : PE.ev X Y p = PE.ev X Y q := by
  have h0 := PE.zero_of _ h X Y
  simp only [PE.ev] at h0
  push_cast at h0
  linarith

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * (Nat.choose (N) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)

def tDen : PE := PE.add (PE.c 5) (PE.x)

def tNum : PE := PE.mul (PE.c (-1536)) (PE.mul (PE.y) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 3))) (PE.add (PE.c (-3)) (PE.mul PE.y (PE.c 4)))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tK1 : PE := PE.add (PE.c 5) (PE.x)

def tK2 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.add (PE.c 4) (PE.x)

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK7 : PE := PE.mul tK5 tK3

def tK8 : PE := PE.mul tK6 tK4

def tK9 : PE := PE.add (PE.c 3) (PE.x)

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.add (PE.c 2) (PE.x)

def tK14 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.c 1) (PE.x)

def tK18 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK19 : PE := PE.mul tK17 tK15

def tK20 : PE := PE.mul tK18 tK16

def tK21 : PE := PE.add (PE.c 1) (PE.mul PE.y (PE.c 4))

def tK22 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK23 : PE := PE.mul tK21 tOne

def tK24 : PE := PE.mul tK22 tOne

def tK25 : PE := PE.mul (PE.c 2) (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2)))

def tK26 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK27 : PE := PE.mul tK25 tK23

def tK28 : PE := PE.mul tK26 tK24

def tK29 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK30 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK31 : PE := PE.mul tK29 tK27

def tK32 : PE := PE.mul tK30 tK28

def tK33 : PE := PE.mul (PE.c 4) (PE.add (PE.c 1) (PE.y))

def tK34 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK35 : PE := PE.mul tK33 tK31

def tK36 : PE := PE.mul tK34 tK32

def tK37 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK38 : PE := PE.mul (PE.c 2) (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2)))

def tK39 : PE := PE.mul tK37 tOne

def tK40 : PE := PE.mul tK38 tOne

def tK41 : PE := PE.mul (PE.c 3) (PE.add (PE.c 1) (PE.y))

def tK42 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK43 : PE := PE.mul tK41 tK39

def tK44 : PE := PE.mul tK42 tK40

def tK45 : PE := PE.add (PE.c 4) (PE.mul PE.y (PE.c 3))

def tK46 : PE := PE.mul (PE.c 4) (PE.add (PE.c 1) (PE.y))

def tK47 : PE := PE.mul tK45 tK43

def tK48 : PE := PE.mul tK46 tK44

def tK49 : PE := PE.add (PE.c 1) (PE.y)

def tK50 : PE := PE.add (PE.c 5) (PE.mul PE.y (PE.c 4))

def tK51 : PE := PE.mul tK49 tK47

def tK52 : PE := PE.mul tK50 tK48

def tK53 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK54 : PE := PE.c 2

def tK55 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK56 : PE := PE.c 2

def tK57 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK58 : PE := PE.c 2

def tK59 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK60 : PE := PE.c 2

def tK61 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK62 : PE := PE.c 2

def tK63 : PE := PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))

def tK64 : PE := PE.c 2

def tK65 : PE := PE.mul (tK53) (PE.mul (tK19) (tOne))

def tK66 : PE := PE.mul (tK54) (PE.mul (tK20) (tOne))

def tK67 : PE := PE.mul (tK55) (PE.mul (tK15) (tOne))

def tK68 : PE := PE.mul (tK56) (PE.mul (tK16) (tOne))

def tK69 : PE := PE.mul (tK57) (PE.mul (tK11) (tOne))

def tK70 : PE := PE.mul (tK58) (PE.mul (tK12) (tOne))

def tK71 : PE := PE.mul (tK59) (PE.mul (tK7) (tOne))

def tK72 : PE := PE.mul (tK60) (PE.mul (tK8) (tOne))

def tK73 : PE := PE.mul (tK61) (PE.mul (tK3) (tOne))

def tK74 : PE := PE.mul (tK62) (PE.mul (tK4) (tOne))

def tK75 : PE := PE.mul (tK63) (PE.mul (tOne) (tOne))

def tK76 : PE := PE.mul (tK64) (PE.mul (tOne) (tOne))

def tK77 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK78 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK79 : PE := PE.mul ((PE.shift tDen)) (PE.mul (tK35) (tK51))

def tK80 : PE := PE.mul ((PE.shift tKn)) (PE.mul (tK36) (tK52))

def tK81 : PE := PE.mul (PE.c 24) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.c 4) (PE.mul PE.y (PE.c 3))) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.add (PE.c 1) (PE.y))))))))

def tK82 : PE := PE.mul (PE.add (PE.c 5) (PE.x)) (PE.add (PE.c 2) (PE.mul PE.y (PE.c 3)))

def tK83 : PE := PE.mul (PE.c (-512)) (PE.mul (PE.add (PE.c 5) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))))))

def tK84 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.add (PE.c 2) (PE.mul PE.y (PE.c 3)))))))

def tK85 : PE := PE.c 1

def tK86 : PE := PE.mul (PE.c 229) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 4) (PE.x)))))

def tK87 : PE := PE.add (PE.c 1) (PE.x)

def tK88 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 1104) (PE.mul PE.x (PE.c 121))))))

def tK89 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.add (PE.c 2) (PE.x))

def tK90 : PE := PE.mul (PE.c (-3)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 1175) (PE.mul PE.x (PE.add (PE.c 666) (PE.mul PE.x (PE.c 90)))))))

def tK91 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 3) (PE.x)))

def tK92 : PE := PE.mul (PE.c 9) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 1935) (PE.mul PE.x (PE.add (PE.c 1523) (PE.mul PE.x (PE.add (PE.c 378) (PE.mul PE.x (PE.c 30))))))))

def tK93 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 4) (PE.x))))

def tK94 : PE := PE.mul (PE.c (-3)) (PE.add (PE.c 16730) (PE.mul PE.x (PE.add (PE.c 16557) (PE.mul PE.x (PE.add (PE.c 5748) (PE.mul PE.x (PE.add (PE.c 846) (PE.mul PE.x (PE.c 45)))))))))

def tK95 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 5) (PE.x)))))

def tK96 : PE := PE.mul (PE.c 3) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 19) (PE.mul PE.x (PE.c 3))) (PE.add (PE.c 23) (PE.mul PE.x (PE.c 3))))))

def tK97 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))))))

def tK98 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 4) (PE.x))))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))

lemma ne1 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne2 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne3 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne4 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne5 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne6 (k : ℕ) : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne7 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  push_cast
  positivity

lemma ne8 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  simp only [tDen, PE.shift, PE.ev]
  push_cast
  positivity

lemma ne9 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK81 ≠ 0 := by
  simp only [tK81, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))))))
  all_goals push_cast
  all_goals positivity

lemma ne10 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK84 ≠ 0 := by
  simp only [tK84, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ))) * T (m) k + ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1104 : ℚ) + ((121 : ℚ) * (m : ℚ)))) * T (m + 1) k + ((-3 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1175 : ℚ) + ((90 : ℚ) * (m : ℚ) ^ 2) + ((666 : ℚ) * (m : ℚ)))) * T (m + 2) k + ((9 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1935 : ℚ) + ((30 : ℚ) * (m : ℚ) ^ 3) + ((378 : ℚ) * (m : ℚ) ^ 2) + ((1523 : ℚ) * (m : ℚ)))) * T (m + 3) k + ((-3 : ℚ) * ((16730 : ℚ) + ((45 : ℚ) * (m : ℚ) ^ 4) + ((846 : ℚ) * (m : ℚ) ^ 3) + ((5748 : ℚ) * (m : ℚ) ^ 2) + ((16557 : ℚ) * (m : ℚ)))) * T (m + 4) k + ((3 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((19 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((23 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * T (m + 5) k
      = G m (k + 1) - G m k := by
  have fb0 : (Nat.choose (m + 5) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 5) (4 * k) : ℚ) := mul_comm _ _
  have hf1 := L1 (m + 4) (4 * k) (m + 5) (4 * k) (by ring) (by ring)
  push_cast at hf1
  have qf1 : (Nat.choose (m + 4) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf1
  have f1 : (Nat.choose (m + 4) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf1 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf2 := L1 (m + 3) (4 * k) (m + 4) (4 * k) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose (m + 3) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose (m + 4) (4 * k) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose (m + 3) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f1
  have hf3 := L1 (m + 2) (4 * k) (m + 3) (4 * k) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose (m + 2) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose (m + 3) (4 * k) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose (m + 2) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f2
  have hf4 := L1 (m + 1) (4 * k) (m + 2) (4 * k) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose (m + 1) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose (m + 2) (4 * k) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose (m + 1) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f3
  have hf5 := L1 (m) (4 * k) (m + 1) (4 * k) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose (m) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose (m + 1) (4 * k) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose (m) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK15) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK18) * f4
  have hf6 := L2 (m + 5) (4 * k) (m + 5) (4 * k + 1) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose (m + 5) (4 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf6
  have f6 : (Nat.choose (m + 5) (4 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK22) * fb0
  have hf7 := L2 (m + 5) (4 * k + 1) (m + 5) (4 * k + 2) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (m + 5) (4 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (m + 5) (4 * k + 1) : ℚ) := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf7
  have f7 : (Nat.choose (m + 5) (4 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK23) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK26) * f6
  have hf8 := L2 (m + 5) (4 * k + 2) (m + 5) (4 * k + 3) (by ring) (by ring)
  push_cast at hf8
  have qf8 : (Nat.choose (m + 5) (4 * k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose (m + 5) (4 * k + 2) : ℚ) := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf8
  have f8 : (Nat.choose (m + 5) (4 * k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK31, tK32, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK27) * qf8 + (PE.ev (m : ℚ) (k : ℚ) tK30) * f7
  have hf9 := L2 (m + 5) (4 * k + 3) (m + 5) (4 * (k + 1)) (by ring) (by ring)
  push_cast at hf9
  have qf9 : (Nat.choose (m + 5) (4 * (k + 1)) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * (Nat.choose (m + 5) (4 * k + 3) : ℚ) := by
    simp only [tK33, tK34, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf9
  have f9 : (Nat.choose (m + 5) (4 * (k + 1)) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK35, tK36, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK31) * qf9 + (PE.ev (m : ℚ) (k : ℚ) tK34) * f8
  have fb1 : (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (4 * k + 1) (k) : ℚ) := mul_comm _ _
  have hf10 := L1 (4 * k + 1) (k) (4 * k + 2) (k) (by ring) (by ring)
  push_cast at hf10
  have qf10 : (Nat.choose (4 * k + 2) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 * (Nat.choose (4 * k + 1) (k) : ℚ) := by
    simp only [tK37, tK38, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf10
  have f10 : (Nat.choose (4 * k + 2) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * (Nat.choose (4 * k + 1) (k) : ℚ) := by
    simp only [tK39, tK40, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf10 + (PE.ev (m : ℚ) (k : ℚ) tK38) * fb1
  have hf11 := L1 (4 * k + 2) (k) (4 * k + 3) (k) (by ring) (by ring)
  push_cast at hf11
  have qf11 : (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 * (Nat.choose (4 * k + 2) (k) : ℚ) := by
    simp only [tK41, tK42, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf11
  have f11 : (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 * (Nat.choose (4 * k + 1) (k) : ℚ) := by
    simp only [tK43, tK44, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK39) * qf11 + (PE.ev (m : ℚ) (k : ℚ) tK42) * f10
  have hf12 := L1 (4 * k + 3) (k) (4 * k + 4) (k) (by ring) (by ring)
  push_cast at hf12
  have qf12 : (Nat.choose (4 * k + 4) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK45, tK46, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf12
  have f12 : (Nat.choose (4 * k + 4) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 * (Nat.choose (4 * k + 1) (k) : ℚ) := by
    simp only [tK47, tK48, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK43) * qf12 + (PE.ev (m : ℚ) (k : ℚ) tK46) * f11
  have hf13 := L3 (4 * k + 4) (k) (4 * (k + 1) + 1) (k + 1) (by ring) (by ring)
  push_cast at hf13
  have qf13 : (Nat.choose (4 * (k + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 * (Nat.choose (4 * k + 4) (k) : ℚ) := by
    simp only [tK49, tK50, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf13
  have f13 : (Nat.choose (4 * (k + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * (Nat.choose (4 * k + 1) (k) : ℚ) := by
    simp only [tK51, tK52, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK47) * qf13 + (PE.ev (m : ℚ) (k : ℚ) tK50) * f12
  have hdhF0 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne1 k
  have hrhF0 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF0).mp rfl
  have hphF0 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK53 = PE.ev (m : ℚ) (k : ℚ) tK54 := by
    simp only [tK53, tK54, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF0
  have hdhF1 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne2 k
  have hrhF1 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF1).mp rfl
  have hphF1 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK55 = PE.ev (m : ℚ) (k : ℚ) tK56 := by
    simp only [tK55, tK56, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF1
  have hdhF2 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne3 k
  have hrhF2 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF2).mp rfl
  have hphF2 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK57 = PE.ev (m : ℚ) (k : ℚ) tK58 := by
    simp only [tK57, tK58, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF2
  have hdhF3 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne4 k
  have hrhF3 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF3).mp rfl
  have hphF3 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK59 = PE.ev (m : ℚ) (k : ℚ) tK60 := by
    simp only [tK59, tK60, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF3
  have hdhF4 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne5 k
  have hrhF4 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF4).mp rfl
  have hphF4 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK61 = PE.ev (m : ℚ) (k : ℚ) tK62 := by
    simp only [tK61, tK62, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF4
  have hdhF5 : ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) ≠ 0 := ne6 k
  have hrhF5 : (1 : ℚ) / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) * ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF5).mp rfl
  have hphF5 : (1 : ℚ) * ((2 : ℚ) * (1 / ((2 : ℚ) + ((3 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK63 = PE.ev (m : ℚ) (k : ℚ) tK64 := by
    simp only [tK63, tK64, PE.ev]
    push_cast
    linear_combination ((2 : ℚ)) * hrhF5
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne7 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne8 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK65 = PE.ev (m : ℚ) (k : ℚ) tK66 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK65, tK66, PE.ev]
    linear_combination ((Nat.choose (m) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK54 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f5 + (PE.ev (m : ℚ) (k : ℚ) tK54 * PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF0 := hF0u
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK67 = PE.ev (m : ℚ) (k : ℚ) tK68 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK67, tK68, PE.ev]
    linear_combination ((Nat.choose (m + 1) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK56 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK56 * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF1 := hF1u
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK69 = PE.ev (m : ℚ) (k : ℚ) tK70 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK69, tK70, PE.ev]
    linear_combination ((Nat.choose (m + 2) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK58 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK58 * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF2 := hF2u
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK71 = PE.ev (m : ℚ) (k : ℚ) tK72 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK71, tK72, PE.ev]
    linear_combination ((Nat.choose (m + 3) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK60 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK60 * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF3 := hF3u
  have hF4u : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK73 = PE.ev (m : ℚ) (k : ℚ) tK74 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK73, tK74, PE.ev]
    linear_combination ((Nat.choose (m + 4) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF4 + (PE.ev (m : ℚ) (k : ℚ) tK62 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK62 * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF4 := hF4u
  have hF5u : T (m + 5) k * PE.ev (m : ℚ) (k : ℚ) tK75 = PE.ev (m : ℚ) (k : ℚ) tK76 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [T, tK75, tK76, PE.ev]
    linear_combination ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF5 + (PE.ev (m : ℚ) (k : ℚ) tK64 * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tK64 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hF5 := hF5u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK77 = PE.ev (m : ℚ) (k : ℚ) tK78 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [G, tK77, tK78, PE.ev]
    linear_combination ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (Nat.choose (4 * k + 1) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 5) (4 * k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK79 = PE.ev (m : ℚ) (k : ℚ) tK80 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    simp only [G, tK79, tK80, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination ((Nat.choose (m + 5) (4 * (k + 1)) : ℚ) * (Nat.choose (4 * (k + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 * PE.ev (m : ℚ) (k : ℚ) tK51) * hphG1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (Nat.choose (4 * (k + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51) * f9 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.choose (m + 5) (4 * k) : ℚ)) * f13
  have e1hG1 := PE.eq_of tK79 (PE.mul tK82 tK81) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK80 (PE.mul tK83 tK81) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK81 ≠ 0 := ne9 m k
  have hG1 : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK82 = PE.ev (m : ℚ) (k : ℚ) tK83 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G m (k + 1)) * e1hG1 + ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK84 ≠ 0 := ne10 m k
  have EhF0 := PE.eq_of (PE.mul tK65 tK85) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK86 = ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ))) := by
    simp only [tK86, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK67 tK87) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK88 = ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1104 : ℚ) + ((121 : ℚ) * (m : ℚ)))) := by
    simp only [tK88, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK69 tK89) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK90 = ((-3 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1175 : ℚ) + ((90 : ℚ) * (m : ℚ) ^ 2) + ((666 : ℚ) * (m : ℚ)))) := by
    simp only [tK90, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK71 tK91) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK92 = ((9 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1935 : ℚ) + ((30 : ℚ) * (m : ℚ) ^ 3) + ((378 : ℚ) * (m : ℚ) ^ 2) + ((1523 : ℚ) * (m : ℚ)))) := by
    simp only [tK92, PE.ev]
    push_cast
    ring
  have EhF4 := PE.eq_of (PE.mul tK73 tK93) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF4
  have hchF4 : PE.ev (m : ℚ) (k : ℚ) tK94 = ((-3 : ℚ) * ((16730 : ℚ) + ((45 : ℚ) * (m : ℚ) ^ 4) + ((846 : ℚ) * (m : ℚ) ^ 3) + ((5748 : ℚ) * (m : ℚ) ^ 2) + ((16557 : ℚ) * (m : ℚ)))) := by
    simp only [tK94, PE.ev]
    push_cast
    ring
  have EhF5 := PE.eq_of (PE.mul tK75 tK95) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF5
  have hchF5 : PE.ev (m : ℚ) (k : ℚ) tK96 = ((3 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((19 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((23 : ℚ) + ((3 : ℚ) * (m : ℚ)))) := by
    simp only [tK96, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK77 tK97) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK82 tK98) tK84 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK86 (PE.mul tK85 tK66)) (PE.add (PE.mul tK88 (PE.mul tK87 tK68)) (PE.add (PE.mul tK90 (PE.mul tK89 tK70)) (PE.add (PE.mul tK92 (PE.mul tK91 tK72)) (PE.add (PE.mul tK94 (PE.mul tK93 tK74)) (PE.add (PE.mul tK96 (PE.mul tK95 tK76)) (PE.add (PE.mul tK97 tK78) (PE.mul (PE.c (-1)) (PE.mul tK98 tK83))))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK85) * hF0 - (((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK85 * PE.ev (m : ℚ) (k : ℚ) tK66 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF0 + (((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1104 : ℚ) + ((121 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK87) * hF1 - (((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1104 : ℚ) + ((121 : ℚ) * (m : ℚ)))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK87 * PE.ev (m : ℚ) (k : ℚ) tK68 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF1 + (((-3 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1175 : ℚ) + ((90 : ℚ) * (m : ℚ) ^ 2) + ((666 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK89) * hF2 - (((-3 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1175 : ℚ) + ((90 : ℚ) * (m : ℚ) ^ 2) + ((666 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK89 * PE.ev (m : ℚ) (k : ℚ) tK70 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF2 + (((9 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1935 : ℚ) + ((30 : ℚ) * (m : ℚ) ^ 3) + ((378 : ℚ) * (m : ℚ) ^ 2) + ((1523 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK91) * hF3 - (((9 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1935 : ℚ) + ((30 : ℚ) * (m : ℚ) ^ 3) + ((378 : ℚ) * (m : ℚ) ^ 2) + ((1523 : ℚ) * (m : ℚ)))) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK91 * PE.ev (m : ℚ) (k : ℚ) tK72 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF3 + (((-3 : ℚ) * ((16730 : ℚ) + ((45 : ℚ) * (m : ℚ) ^ 4) + ((846 : ℚ) * (m : ℚ) ^ 3) + ((5748 : ℚ) * (m : ℚ) ^ 2) + ((16557 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK93) * hF4 - (((-3 : ℚ) * ((16730 : ℚ) + ((45 : ℚ) * (m : ℚ) ^ 4) + ((846 : ℚ) * (m : ℚ) ^ 3) + ((5748 : ℚ) * (m : ℚ) ^ 2) + ((16557 : ℚ) * (m : ℚ)))) * T (m + 4) k) * EhF4 - (PE.ev (m : ℚ) (k : ℚ) tK93 * PE.ev (m : ℚ) (k : ℚ) tK74 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF4 + (((3 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((19 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((23 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK95) * hF5 - (((3 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((19 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((23 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * T (m + 5) k) * EhF5 - (PE.ev (m : ℚ) (k : ℚ) tK95 * PE.ev (m : ℚ) (k : ℚ) tK76 * ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ))) * hchF5 + (PE.ev (m : ℚ) (k : ℚ) tK97) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK98) * hG1 + (G m (k + 1)) * EhG1 + ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 1) (k) : ℚ)) * hI

lemma aq (N : ℕ) : a (N) = ∑ k ∈ Finset.range (N + 1), T N k := by
  have tz : ∀ x, N < 4 * x → T N x = 0 := by
    intro x hx
    have z : Nat.choose (N) (4 * x) = 0 := Nat.choose_eq_zero_of_lt hx
    unfold T
    rw [z]
    simp
  have hsub : Finset.range (N / 4 + 1) ⊆ Finset.range (N + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub (fun x _ hx => tz x (by rw [Finset.mem_range] at hx; omega))]
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [T]
  ring

lemma Tz (N k : ℕ) (h : N < k) : T N k = 0 := by
  have z : Nat.choose (N) (4 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aqe (N M : ℕ) (h : N + 1 ≤ M) : a (N) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp only [G, tKn, Nat.cast_zero, PE.ev_y_mul, zero_div, zero_mul]

lemma Gtop (m : ℕ) : G m (m + 5 + 1) = 0 := by
  have z : Nat.choose (m + 5) (4 * (m + 5 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp only [Nat.cast_zero, zero_mul, mul_zero]

lemma recQ (m : ℕ) :
    ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ))) * a (m) + ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1104 : ℚ) + ((121 : ℚ) * (m : ℚ)))) * a (m + 1) + ((-3 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) * ((1175 : ℚ) + ((90 : ℚ) * (m : ℚ) ^ 2) + ((666 : ℚ) * (m : ℚ)))) * a (m + 2) + ((9 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1935 : ℚ) + ((30 : ℚ) * (m : ℚ) ^ 3) + ((378 : ℚ) * (m : ℚ) ^ 2) + ((1523 : ℚ) * (m : ℚ)))) * a (m + 3) + ((-3 : ℚ) * ((16730 : ℚ) + ((45 : ℚ) * (m : ℚ) ^ 4) + ((846 : ℚ) * (m : ℚ) ^ 3) + ((5748 : ℚ) * (m : ℚ) ^ 2) + ((16557 : ℚ) * (m : ℚ)))) * a (m + 4) + ((3 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((19 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((23 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * a (m + 5) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 5 + 1) = Finset.range (m + 5 + 1))
    (fun k _ => pt m k)
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 5 + 1) (by omega), aqe (m + 1) (m + 5 + 1) (by omega), aqe (m + 2) (m + 5 + 1) (by omega), aqe (m + 3) (m + 5 + 1) (by omega), aqe (m + 4) (m + 5 + 1) (by omega), aqe (m + 5) (m + 5 + 1) (by omega)]
  linear_combination h

end R1

end OMA.P379463

open OMA.S_oeis_a379463 OMA.P379463 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379463.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have e1 : m + 5 - 1 = m + 4 := by omega
  have e2 : m + 5 - 2 = m + 3 := by omega
  have e3 : m + 5 - 3 = m + 2 := by omega
  have e4 : m + 5 - 4 = m + 1 := by omega
  have e5 : m + 5 - 5 = m := by omega
  rw [e1, e2, e3, e4, e5]
  have r := R1.recQ m
  push_cast
  linear_combination r

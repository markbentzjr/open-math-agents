import OMAStatements.S_oeis_a288670

open OMA.S_oeis_a288670

private inductive Block
  | A | B | C

private def readBlock : Block → List Bool
  | .A => [false,false]
  | .B => [false,true,true,false]
  | .C => [false,true,false,false,false]

private def stepBlock : Block → List Block
  | .A => [.B]
  | .B => [.C]
  | .C => [.A,.A,.B]

private def expand (bs : List Block) : List Bool := bs.flatMap readBlock

private def subst (bs : List Block) : List Block := bs.flatMap stepBlock

private theorem rewrite_block (b : Block) (w : List Bool) :
    rewrite (readBlock b ++ w) = expand (stepBlock b) ++ rewrite w := by
  cases b <;> simp [readBlock,stepBlock,expand,rewrite]

private theorem rewrite_expand (bs : List Block) :
    rewrite (expand bs) = expand (subst bs) := by
  induction bs with
  | nil => simp [expand,subst,rewrite]
  | cons b bs ih =>
    change rewrite (readBlock b ++ expand bs) = expand (stepBlock b ++ subst bs)
    rw [rewrite_block, ih]
    simp [expand, List.flatMap_append]

private theorem subst_append (a b : List Block) :
    subst (a ++ b) = subst a ++ subst b := by
  simp [subst, List.flatMap_append]

private theorem expand_length_append (a b : List Block) :
    (expand (a ++ b)).length = (expand a).length + (expand b).length := by
  simp [expand, List.flatMap_append]

private theorem block_lengths (bs : List Block) :
    (expand (subst (subst (subst bs)))).length =
      (expand (subst bs)).length + 2*(expand bs).length := by
  induction bs with
  | nil => simp [subst,expand]
  | cons b bs ih =>
    have single : (expand (subst (subst (subst [b])))).length =
        (expand (subst [b])).length + 2*(expand [b]).length := by
      cases b <;> decide +kernel
    change (expand (subst (subst (subst ([b]++bs))))).length =
      (expand (subst ([b]++bs))).length + 2*(expand ([b]++bs)).length
    simp only [subst_append, expand_length_append]
    omega

private def codes : ℕ → List Block
  | 0 => [.A]
  | n+1 => subst (codes n)

private theorem word_eq (n : ℕ) : word n = expand (codes n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,codes,ih,rewrite_expand]

private theorem word_rec (n : ℕ) :
    (word (n+3)).length = (word (n+1)).length + 2*(word n).length := by
  rw [word_eq,word_eq,word_eq]
  exact block_lengths (codes n)

theorem OMA.solution : type_of% @OMA.S_oeis_a288670.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | k+3 =>
      rw [word_rec,reference,ih (k+1) (by omega),ih k (by omega)]
import OMAStatements.S_oeis_a183978

-- Original n=1 counting argument: @ceejcake. Normalize the unrestricted subtype's
-- cardinality directly, then use integer floor and ceiling for the rational half.
-- For n=1 there is only one subblock, so every binary array is valid.
open OMA.S_oeis_a183978 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a183978.main) := by
  intro h
  have h1 := h 1 le_rfl
  norm_num [a, isValid, Nat.card_fun, Nat.card_subtype_true,
    ← Int.ceil_toNat, ← Int.floor_toNat] at h1

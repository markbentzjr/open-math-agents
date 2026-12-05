import OMAStatements.S_oeis_a182381

theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  intro C hC h17 h29
  have h1 := hC.1
  let : NeZero C := ⟨by omega⟩
  -- A unit modulo a divisor of C lifts to a unit modulo C.
  have fermat {p : ℕ} (hp : p ∣ C) (g : ℕ) (hg : g.Coprime p) :
      (g : ZMod p) ^ (C - 1) = 1 := by
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hp (ZMod.unitOfCoprime g hg)
    have hpow : (u : ZMod C) ^ (C - 1) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ C).2
        (hC.2.2 _ (ZMod.val_coe_unit_coprime u))
    have hmap : ZMod.castHom hp (ZMod p) (u : ZMod C) = (g : ZMod p) := by
      change (ZMod.unitsMap hp u : ZMod p) = (g : ZMod p)
      rw [hu, ZMod.coe_unitOfCoprime]
    simpa only [map_pow, map_one, hmap] using congrArg (ZMod.castHom hp (ZMod p)) hpow
  have e17 := orderOf_dvd_of_pow_eq_one (show (3 : ZMod 17) ^ (C - 1) = 1 by
    simpa using fermat h17 3 (by decide))
  have e29 := orderOf_dvd_of_pow_eq_one (show (2 : ZMod 29) ^ (C - 1) = 1 by
    simpa using fermat h29 2 (by decide))
  rw [(orderOf_eq_iff (x := (3 : ZMod 17)) (n := 16) (by norm_num)).2 (by decide +kernel)] at e17
  rw [(orderOf_eq_iff (x := (2 : ZMod 29)) (n := 28) (by norm_num)).2 (by decide +kernel)] at e29
  exact ⟨C / 952, by omega⟩

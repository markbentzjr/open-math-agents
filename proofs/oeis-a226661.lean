import OMAStatements.S_oeis_a226661

open OMA.S_oeis_a226661 Function

private theorem power_even {i : ℕ} (hi : 0 < i) : Even ((2:ℕ)^i) := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i=j+1 := ⟨i-1,by omega⟩
  exact ⟨2^j,by rw [pow_succ]; omega⟩

private theorem cycle_parameters (n : ℕ) (hn : 0 < n) :
    ∃ x k t : ℕ, 0 < x ∧ 0 < k ∧ Odd k ∧ 0 < t ∧ x.Coprime k ∧
      x+k=2^n*(2^t-1) ∧ 2^t*x+k=3^n*(2^t-1) := by
  have h2 : (2:ℕ)^n < 3^n := Nat.pow_lt_pow_left (by decide) (by omega)
  let x := 3^n-2^n
  have hx : x+2^n=3^n := by dsimp [x]; omega
  have hx0 : 0 < x := by dsimp [x]; omega
  have ho : Odd x := by
    obtain ⟨u,hu⟩ := power_even hn
    have ho : Odd ((3:ℕ)^n) := (show Odd (3:ℕ) by decide).pow
    obtain ⟨v,hv⟩ := ho
    rw [Nat.odd_iff]
    omega
  have co : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.odd_iff] at ho
    omega)
  let t := n*x.totient+1
  have ht0 : 0 < t := by dsimp [t]; omega
  have ht : n ≤ t := by
    have ht1 : 1 ≤ x.totient := Nat.totient_pos.mpr hx0
    have ht2 := Nat.mul_le_mul_left n ht1
    dsimp [t]
    omega
  have hk0 : (3:ℕ)^n < 2^(n+t) := by
    calc
      _ < 4^n := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2^(n+n) := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, two_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let k := 2^(n+t)-3^n
  have hk : k+3^n=2^(n+t) := by dsimp [k]; omega
  have hkOdd : Odd k := by
    obtain ⟨u,hu⟩ := power_even (show 0 < n+t by omega)
    have ho : Odd ((3:ℕ)^n) := (show Odd (3:ℕ) by decide).pow
    obtain ⟨v,hv⟩ := ho
    rw [Nat.odd_iff]
    omega
  have htmod : (2:ℕ)^t ≡ 2 [MOD x] := by
    have h := ((Nat.ModEq.pow_totient co).pow n).mul (Nat.ModEq.refl (2:ℕ))
    simpa [t,pow_succ,pow_mul,mul_comm n x.totient] using h
  have h3 : (3:ℕ)^n ≡ 2^n [MOD x] := by
    rw [←hx]
    have hzero : x ≡ 0 [MOD x] := by simp [Nat.ModEq]
    simpa using hzero.add (Nat.ModEq.refl (2^n))
  have hKmod : k ≡ 2^n [MOD x] := by
    apply Nat.ModEq.add_right_cancel h3
    rw [hk, pow_add, ←mul_two]
    exact (Nat.ModEq.refl (2^n)).mul htmod
  have hcop : x.Coprime k := by
    apply Nat.Coprime.symm
    change Nat.gcd k x=1
    rw [hKmod.gcd_eq]
    exact (co.pow_left n).gcd_eq_one
  have hv : (2:ℕ)^t = (2^t-1)+1 := by
    have : 0 < (2:ℕ)^t := by positivity
    omega
  have hv' := congrArg (fun u : ℕ => 2^n*u) hv
  have hX := congrArg (fun u : ℕ => 2^t*u) hx
  rw [pow_add] at hk
  refine ⟨x,k,t,hx0,by dsimp [k]; omega,hkOdd,ht0,hcop,?_,?_⟩
  · nlinarith only [hk,hx,hv']
  · have hv'' := congrArg (fun u : ℕ => 3^n*u) hv
    nlinarith only [hk,hX,hv'']

private theorem odd_mul_eq (k y : ℕ) (hk : Odd k) (hy : Odd y) :
    (T k y)*2=3*y+k := by
  have hd : 2∣3*y+k := by
    rw [Nat.odd_iff] at hk hy
    omega
  have hne : ¬ Even y := by
    rw [Nat.odd_iff] at hy
    rw [Nat.even_iff]
    omega
  rw [T, if_neg hne]
  exact Nat.div_mul_cancel hd

private theorem orbit_odd_phase (n t k x : ℕ) (hx : 0 < x) (hk : Odd k)
    (hs : x+k=2^n*(2^t-1)) :
    ∀ i ≤ n, (T k)^[i] x+k=3^i*2^(n-i)*(2^t-1) ∧ (i=0 ∨ x < (T k)^[i] x) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by simpa using hs, Or.inl rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨hp, hlt⟩ := ih (by omega)
    let y := (T k)^[i] x
    change y+k=3^i*2^(n-i)*(2^t-1) at hp
    change i=0 ∨ x < y at hlt
    have ev := power_even (show 0 < n-i by omega)
    obtain ⟨e,he⟩ := ev
    rw [he] at hp
    have hY : Odd y := by
      rw [Nat.odd_iff] at hk ⊢
      have hE : 2 ∣ 3^i * (e+e) * (2^t-1) := ⟨3^i*e*(2^t-1),by ring⟩
      omega
    have eq := odd_mul_eq k y hk hY
    rw [Function.iterate_succ_apply']
    change T k y+k=3^(i+1)*2^(n-(i+1))*(2^t-1) ∧ (i+1=0 ∨ x < T k y)
    constructor
    · have hshift : n-i=(n-(i+1))+1 := by omega
      rw [←he,hshift,pow_succ] at hp
      rw [pow_succ]
      nlinarith only [hp,eq]
    · have hle : x≤y := by
        rcases hlt with e0 | hl
        · simp [y,e0]
        · exact hl.le
      exact Or.inr (by omega)

private theorem odd_at (n t k x i : ℕ) (hi : i < n) (hx : 0 < x) (hk : Odd k)
    (hs : x+k=2^n*(2^t-1)) : Odd ((T k)^[i] x) := by
  have h := (orbit_odd_phase n t k x hx hk hs i hi.le).1
  obtain ⟨e,he⟩ := power_even (show 0 < n-i by omega)
  rw [he] at h
  have hE : 2 ∣ 3^i*(e+e)*(2^t-1) := ⟨3^i*e*(2^t-1),by ring⟩
  rw [Nat.odd_iff] at hk ⊢
  omega

private theorem orbit_even_phase (n t k x : ℕ) (hs : (T k)^[n] x=2^t*x) :
    ∀ j ≤ t, (T k)^[n+j] x=2^(t-j)*x := by
  intro j
  induction j with
  | zero => intro _; simpa using hs
  | succ j ih =>
    intro hj
    have hh := ih (by omega)
    have he : t-j=(t-(j+1))+1 := by omega
    rw [he,pow_succ] at hh
    have hEven : Even ((T k)^[n+j] x) := ⟨2^(t-(j+1))*x,by rw [hh]; ring⟩
    rw [show n+(j+1)=(n+j)+1 by omega,Function.iterate_succ_apply',T,if_pos hEven,hh,
      show 2^(t-(j+1))*2*x=(2^(t-(j+1))*x)*2 by ring,Nat.mul_div_cancel _ (by decide)]

theorem OMA.solution : type_of% @OMA.S_oeis_a226661.main := by
  intro n hn
  obtain ⟨x,k,t,hx,hkPositive,hkOdd,ht,hcop,hstart,hend⟩ := cycle_parameters n (by omega)
  have phase := orbit_odd_phase n t k x hx hkOdd hstart
  have h_endOdd : (T k)^[n] x=2^t*x := by
    have hh := (phase n le_rfl).1
    simp only [Nat.sub_self,pow_zero,mul_one] at hh
    omega
  have halving := orbit_even_phase n t k x h_endOdd
  have hper : IsPeriodicPt (T k) (n+t) x := by
    change (T k)^[n+t] x=x
    simpa using halving t le_rfl
  have hmem : x ∈ periodicPts (T k) := mk_mem_periodicPts (by omega) hper
  have hproper (i : ℕ) (hi : 0 < i) (hi' : i < n+t) : x < (T k)^[i] x := by
    by_cases h : i≤n
    · exact (phase i h).2.resolve_left (by omega)
    · let j := i-n
      have hj : j < t := by dsimp [j]; omega
      have hh := halving j hj.le
      have hi_eq : n+j=i := by dsimp [j]; omega
      rw [hi_eq] at hh
      rw [hh]
      have hpow : 1 < (2:ℕ)^(t-j) := one_lt_pow₀ (by decide) (by omega)
      simpa using Nat.mul_lt_mul_of_pos_right hpow hx
  have hp : minimalPeriod (T k) x=n+t := by
    have hle := hper.minimalPeriod_le (by omega)
    have hpos := minimalPeriod_pos_of_mem_periodicPts hmem
    by_contra h
    have hlt := hproper _ hpos (by omega)
    rw [iterate_minimalPeriod] at hlt
    omega
  refine ⟨k,hkPositive,hkOdd,x,hx,hmem,?_,?_⟩
  · intro d hd
    have hdX : d∣x := by simpa using hd 0
    have hdY : d∣T k x := by simpa using hd 1
    have e := odd_mul_eq k x hkOdd (by simpa using odd_at n t k x 0 (by omega) hx hkOdd hstart)
    have hdk : d∣k := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdX 3)).mpr
      rw [←e]
      exact dvd_mul_of_dvd_left hdY 2
    have h := Nat.dvd_gcd hdX hdk
    simpa [hcop.gcd_eq_one] using h
  · unfold oddCount
    rw [hp]
    have he : ((Finset.range (n+t)).filter (fun i => Odd ((T k)^[i] x))) = Finset.range n := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      constructor
      · rintro ⟨hi,ho⟩
        by_contra hn'
        let j := i-n
        have hj : j < t := by dsimp [j]; omega
        have h := halving j hj.le
        rw [show n+j=i by dsimp [j]; omega] at h
        have ev := power_even (show 0 < t-j by omega)
        obtain ⟨u,hu⟩ := ev
        have : Even ((T k)^[i] x) := ⟨u*x,by rw [h,hu]; ring⟩
        rw [Nat.odd_iff] at ho
        rw [Nat.even_iff] at this
        omega
      · intro hi
        exact ⟨by omega, odd_at n t k x i hi hx hkOdd hstart⟩
    rw [he,Finset.card_range]
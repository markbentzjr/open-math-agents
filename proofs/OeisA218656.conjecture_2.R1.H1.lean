import OMAReductions.R_OeisA218656_conjecture_2_R1

/-! Finite check of OeisA218656.conjecture_2.R1.H1: for each `1 ≤ n ≤ 1000` an explicit `x ≤ n`
(always `x ≤ 30`) with `x^2 + (2n+1-x)^2` prime. The witnesses are packed five bits each into one
numeral; the kernel extracts `x` and runs the trial-division primality test, and `pr_sound` turns
the Boolean certificate into `Nat.Prime`. -/

/-- The witness table: five bits of `W` per `n`, starting at `n = 1`. -/
private def W : ℕ := 36029004975842140161916020281704241966999700869989717742700281108749411381637705919522039705440869059007660324597185963587738652526316356657556494170162111652876273578116215545429922318210125905902540132273931990262865444696786867421863200682758343553385965585689059813454898132548231759618202967974850462141490673049070591949912001458096736895511426112197650344939272941385669731771003864815505458930135696980461817656309397945842675632044429324485623986754891887944679243198316474332342541754392143767832103630524646422809328940558979504846901578578642316743615998970580352790886779884884315782832411206375015030071623738469008777623811731849033841777624546629316425033252713775481267822831507578345958685181898382275786536206984040055258379495795611787772000890044662980342291881158299217000806980057105465293307882512915632441162109747742012045428649526528697783239925796991578469032736280986427552682270201552718713086959985929765766926052671346520126918224334031069824014456824707690671479454594707887347245219424285666011075491049684873222877792001261634846831506118794431768025196640148363779432506724597515553860483597040519120853904548914932643701309335767995462488314407962584202501984367858251275490968771288490252440133213676405262653909456939828675260895728663000271448706361159179202066761909161942578809627258772301458822644781616827428049843296036072225815652741408924230475613797710099014341610737632270363038197833292329296124592636074789666500453949247006204241765058874727303698514977

private def w (n : ℕ) : ℕ := W >>> (5 * (n - 1)) &&& 31

private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (fun m hm hlt => by omega)

set_option maxHeartbeats 4000000 in
private theorem charac (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1000) :
    1 ≤ w n ∧ w n ≤ n ∧ pr (w n ^ 2 + (2 * n + 1 - w n) ^ 2) = true := by
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1.H1 := by
  intro n h1 h2
  obtain ⟨hx1, hx2, hp⟩ := charac n h1 h2
  exact ⟨w n, hx1, hx2, pr_sound hp⟩

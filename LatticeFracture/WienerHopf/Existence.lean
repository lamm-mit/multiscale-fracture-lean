/-
# Existence of the steady lattice crack

For every crack speed between half the sound speed and the sound speed
(`k/4 ≤ m w² < k`), every substrate stiffness `k_p > 0` and every snapping stretch `r`,
the Newtonian chain has a steady crack solution `u_n(t) = U(n - w t)`: it solves the lattice
equation of motion with the substrate springs acting exactly ahead of the tip, decays
exponentially ahead of the tip, approaches a wake `ε η + c₀ + A cos(ξ₁ η + φ)` exponentially
behind it, and has tip displacement `-r`.  This removes the existence hypothesis from the
resistance theorem: the solution set that `lattice_crack_resistance` talks about is not empty.

What is *not* proved here: that the bonds ahead of the tip stay below the snapping stretch
and the bonds behind stay beyond it (admissibility of the steady state).  For weak pinning
the first part is proved in `WienerHopf/WeakAdmissible`.
-/
import LatticeFracture.WienerHopf.WakeEstimate
import LatticeFracture.WienerHopf.Roots

namespace LatticeFracture

open Complex Set Filter Topology

/-! ### Real parts -/

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

theorem cexp_line_eq (t η : ℝ) :
    cexp (-(I * (t : ℂ) * (η : ℂ))) = (Real.cos (t * η) : ℂ) - (Real.sin (t * η) : ℂ) * I := by
  have : -(I * (t : ℂ) * (η : ℂ)) = ((-(t * η) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast; ring

/-- The real part of the complex wake is a wake in amplitude–phase form. -/
theorem real_wake (ε ξ₁ : ℝ) (α₁ β₁ β₂ : ℂ) : ∃ c₀ A φ : ℝ, ∀ η : ℝ,
    ((ε : ℂ) * η + α₁ * I + β₁ * (I * cexp (-(I * ξ₁ * η)))
        + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))).re = wakeU ε c₀ A ξ₁ φ η ∧
    ((ε : ℂ) + β₁ * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - β₂ * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))).re = wakeU1 ε A ξ₁ φ η := by
  set P : ℝ := -(β₁.im + β₂.im) with hP
  set Q : ℝ := β₁.re - β₂.re with hQ
  set z : ℂ := ⟨P, -Q⟩ with hz
  have hcos : ‖z‖ * Real.cos (arg z) = P := Complex.norm_mul_cos_arg z
  have hsin : ‖z‖ * Real.sin (arg z) = -Q := Complex.norm_mul_sin_arg z
  refine ⟨-α₁.im, ‖z‖, arg z, fun η => ⟨?_, ?_⟩⟩
  · rw [cexp_line_eq ξ₁ η, cexp_line_eq (-ξ₁) η]
    unfold wakeU
    rw [Real.cos_add, neg_mul, Real.cos_neg, Real.sin_neg]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, mul_im,
      ofReal_neg, neg_re, neg_im]
    rw [hP] at hcos
    rw [hQ] at hsin
    linear_combination (-Real.cos (ξ₁ * η)) * hcos + Real.sin (ξ₁ * η) * hsin
  · rw [cexp_line_eq ξ₁ η, cexp_line_eq (-ξ₁) η]
    unfold wakeU1
    rw [Real.sin_add, neg_mul, Real.cos_neg, Real.sin_neg]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, mul_im,
      ofReal_neg, neg_re, neg_im]
    rw [hP] at hcos
    rw [hQ] at hsin
    linear_combination (ξ₁ * Real.sin (ξ₁ * η)) * hcos + (ξ₁ * Real.cos (ξ₁ * η)) * hsin

/-! ### Scaling -/

theorem wakeU_smul (lam ε c₀ A ξ φ s : ℝ) :
    wakeU (lam * ε) (lam * c₀) (lam * A) ξ φ s = lam * wakeU ε c₀ A ξ φ s := by
  unfold wakeU; ring

theorem wakeU1_smul (lam ε A ξ φ s : ℝ) :
    wakeU1 (lam * ε) (lam * A) ξ φ s = lam * wakeU1 ε A ξ φ s := by
  unfold wakeU1; ring

/-- The crack problem is linear: a multiple of a solution is a solution. -/
theorem LatticeCrackSolution.smul {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (lam : ℝ) :
    LatticeCrackSolution k m kp w (lam * r) (lam * ε) (lam * c₀) (lam * A) ξ₁ φ (|lam| * C) δ
      (fun η => lam * U η) (fun η => lam * U1 η) (fun η => lam * U2 η) where
  crack :=
    { deriv := fun η => (h.crack.deriv η).const_mul lam
      deriv2 := fun η hη => (h.crack.deriv2 η hη).const_mul lam
      cont1 := continuous_const.mul h.crack.cont1
      free := fun η hη => by
        have := h.crack.free η hη
        linear_combination lam * this
      bonded := fun η hη => by
        have := h.crack.bonded η hη
        linear_combination lam * this }
  δ_pos := h.δ_pos
  ahead := fun η hη => by
    obtain ⟨h1, h2⟩ := h.ahead η hη
    rw [abs_mul, abs_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h1 (abs_nonneg _), mul_le_mul_of_nonneg_left h2 (abs_nonneg _)⟩
  behind := fun η hη => by
    obtain ⟨h1, h2⟩ := h.behind η hη
    rw [wakeU_smul, wakeU1_smul, ← mul_sub, ← mul_sub, abs_mul, abs_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h1 (abs_nonneg _), mul_le_mul_of_nonneg_left h2 (abs_nonneg _)⟩
  disp := h.disp
  ξ₁_ne := h.ξ₁_ne
  tip := by
    show lam * U 0 = -(lam * r)
    rw [h.tip]; ring

/-! ### The kernel data for speeds between `c/2` and `c` -/

section

variable {k m kp w : ℝ}

/-- For `k/4 ≤ m w² < k` the two wavenumbers have all the sign and transversality properties
needed by the Wiener–Hopf construction. -/
theorem kernelData_of_speed (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp) :
    KernelData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set α : ℝ := Real.sqrt (m * w ^ 2 / k) with hα
  have hq0 : 0 ≤ m * w ^ 2 / k := div_nonneg (by linarith) hk.le
  have hα2 : α ^ 2 = m * w ^ 2 / k := Real.sq_sqrt hq0
  have hkα : k * α ^ 2 = m * w ^ 2 := by rw [hα2]; field_simp
  have hα1 : 1 / 2 ≤ α := by
    rw [hα]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hk]; linarith
  have hαlt : α < 1 := by
    rw [hα, Real.sqrt_lt' one_pos, one_pow, div_lt_one hk]
    exact hhi
  have hα0 : 0 < α := by linarith
  have hπα : 1 / Real.pi < α := by
    have : 1 / Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ hπ (by norm_num)]; linarith
    linarith
  obtain ⟨ξ, hξ, hξ0, hcos, hξ2π, hpos, hneg⟩ := free_root_structure hπα hαlt
  obtain ⟨ζ, hξζ, hζ0, hζuniq, hBpos, hBneg, hsinζ⟩ :=
    bonded_root_structure' hk hkp hα1 hξ hξ0 hcos hpos hneg
  have hfree : ∀ x, 2 * k * (1 - Real.cos x) - m * w ^ 2 * x ^ 2
      = k * (uu α x * (uu α x + 2 * (α * x))) := by
    intro x
    have := Bc_eq_uu k 0 α x
    unfold Bc at this
    rw [hkα] at this
    linarith
  have hbond : ∀ x, kp + (2 * k * (1 - Real.cos x) - m * w ^ 2 * x ^ 2) = Bc k kp α x := by
    intro x; unfold Bc; rw [hkα]; ring
  have hv : ∀ x, 0 < x → 0 < uu α x + 2 * (α * x) := by
    intro x hx
    unfold uu
    rcases le_or_gt x (2 * Real.pi) with hle | hgt
    · have : 0 ≤ Real.sin (x / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have : 0 < α * x := mul_pos hα0 hx
      linarith
    · have := Real.neg_one_le_sin (x / 2)
      have : 2 < α * x := by nlinarith
      linarith
  obtain ⟨s0, s1, s2, s3, suniq⟩ := wavenumbers_spec hk hlo hhi hkp
  have e1 : freeWavenumber k m w = ξ := by
    symm
    apply suniq ξ hξ
    have := hfree ξ
    rw [hξ0] at this
    linarith
  have e2 : bondedWavenumber k m kp w = ζ := by
    apply hζuniq _ (s0.trans s1)
    rw [← hbond]; linarith
  rw [e1, e2]
  have hfd : 2 * k * Real.sin ξ - 2 * (m * w ^ 2) * ξ < 0 := by
    have e : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
      have := Real.sin_two_mul (ξ / 2)
      rwa [show 2 * (ξ / 2) = ξ by ring] at this
    have hu : 2 * Real.sin (ξ / 2) = α * ξ := by unfold uu at hξ0; linarith
    rw [← hkα, e, hu]
    have h1 : 0 < k * α * ξ := by positivity
    nlinarith [mul_pos h1 (sub_pos.mpr hcos)]
  have hbd : 2 * k * Real.sin ζ - 2 * (m * w ^ 2) * ζ < 0 := by
    rw [← hkα]
    nlinarith [mul_pos hk (sub_pos.mpr hsinζ)]
  exact
    { hk := hk
      hb := by linarith
      hbk := hhi
      hkp := hkp
      hξ := hξ
      hζ := hξ.trans hξζ
      free_pos := fun x hx hxξ => by
        rw [hfree]; exact mul_pos hk (mul_pos (hpos x hx hxξ) (hv x hx))
      free_neg := fun x hxξ => by
        rw [hfree]
        exact mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos (hneg x hxξ) (hv x (hξ.trans hxξ)))
      free_root := by rw [hfree, hξ0]; ring
      free_deriv := hfd
      bond_pos := fun x hx hxζ => by rw [hbond]; exact hBpos x hx hxζ
      bond_neg := fun x hxζ => by rw [hbond]; exact hBneg x hxζ
      bond_root := by rw [hbond]; exact hζ0
      bond_deriv := hbd }

/-! ### The real solution -/

set_option maxHeartbeats 1000000 in
/-- The real part of the constructed profile is a steady lattice crack (with tip
displacement not yet normalised). -/
theorem WHData.exists_solution {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) :
    ∃ (c₀ A φ C : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w (-U 0) (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C (σ / 4)
        U U1 U2 := by
  obtain ⟨α₁, β₁, β₂, Cw, hw⟩ := W.wake
  obtain ⟨Cd, hd⟩ := W.decay
  obtain ⟨c₀, A, φ, hrw⟩ := real_wake (-(kp / (k - m * w ^ 2))) ξ₁ α₁ β₁ β₂
  have hb0 : m * w ^ 2 ≠ 0 := W.kd.hb.ne'
  have hcancel : ∀ X : ℝ, m * w ^ 2 * (X / (m * w ^ 2)) = X := fun X => by
    rw [mul_comm, div_mul_cancel₀ X hb0]
  refine ⟨c₀, A, φ, max Cd Cw, fun η => (UcF k (m * w ^ 2) kp σ Lp η).re,
    fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re,
    fun η => (((k : ℂ) * (UcF k (m * w ^ 2) kp σ Lp (η + 1) - 2 * UcF k (m * w ^ 2) kp σ Lp η
        + UcF k (m * w ^ 2) kp σ Lp (η + -1))
      - (kp : ℂ) * (if 0 < η then UcF k (m * w ^ 2) kp σ Lp η else 0))
        / ((m * w ^ 2 : ℝ) : ℂ)).re, ?_⟩
  exact
    { crack :=
        { deriv := fun η => hasDerivAt_re (W.UcF_hasDerivAt η)
          deriv2 := fun η hη => hasDerivAt_re (W.U1cF_hasDerivAt hη)
          cont1 := Complex.continuous_re.comp W.U1cF_continuous
          free := fun η hη => by
            beta_reduce
            rw [if_neg (not_lt.mpr hη.le), Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp
          bonded := fun η hη => by
            beta_reduce
            rw [if_pos hη, Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp }
      δ_pos := by linarith [W.hσ]
      ahead := fun η _ => by
        obtain ⟨h1, h2⟩ := hd η
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))⟩
      behind := fun η hη => by
        obtain ⟨h1, h2⟩ := hw η hη
        obtain ⟨r1, r2⟩ := hrw η
        rw [← r1, ← r2, ← Complex.sub_re, ← Complex.sub_re]
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))⟩
      disp := by have := W.kd.free_root; linarith
      ξ₁_ne := W.kd.hξ.ne'
      tip := by simp }

/-- **Existence of the steady lattice crack.**  For every crack speed between half the sound
speed and the sound speed, every substrate stiffness `k_p > 0` and every tip stretch `r`,
the lattice has a steady crack solution with exponential decay ahead of the tip and a
one-wave wake behind it. -/
theorem steady_crack_exists (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp) (r : ℝ) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 := by
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨σ, B, Lp, Lm, W⟩ := kd.exists_WHData
  obtain ⟨c₀, A, φ, C, U, U1, U2, sol⟩ := W.exists_solution
  have hres := sol.resistance (ζ₁ := bondedWavenumber k m kp w) hkp.ne'
    (by have := kd.bond_root; linarith)
  have hkb : 0 < k - m * w ^ 2 := by linarith
  have hU0 : U 0 ≠ 0 := by
    intro h0
    rw [h0] at hres
    have hq : 0 < kp / (k - m * w ^ 2) := div_pos hkp hkb
    have hε : 0 < (-(kp / (k - m * w ^ 2))) ^ 2 := by rw [neg_sq]; exact pow_pos hq 2
    have hl : 0 < (k - m * w ^ 2) * (-(kp / (k - m * w ^ 2))) ^ 2 * freeWavenumber k m w ^ 2 :=
      mul_pos (mul_pos hkb hε) (pow_pos kd.hξ 2)
    have hz : kp * (-(0 : ℝ)) ^ 2 * bondedWavenumber k m kp w ^ 2 = 0 := by simp
    linarith
  have hs := sol.smul (-r / U 0)
  have e : -r / U 0 * -U 0 = r := by field_simp
  rw [e] at hs
  exact ⟨_, _, _, _, _, _, _, _, _, hs⟩

/-- **Existence together with the exact resistance.**  The steady crack exists, and its
energy release per bond is the explicit lattice resistance `R(v)`. -/
theorem steady_crack_exists_resistance (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hkp : 0 < kp) (r : ℝ) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        (k - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k m kp w r := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol⟩ := steady_crack_exists hk hlo hhi hkp r
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, lattice_resistance_explicit hk hlo hhi hkp sol⟩

end

end LatticeFracture

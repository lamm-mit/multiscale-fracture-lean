/-
# Existence of the steady crack in the harmonic lattice with bond viscosity

For every speed below the sound speed (`0 < m w² < k`), every bond viscosity `ν` with
`ν w > 0`, every substrate stiffness `0 < k_p < 36 m w²` and every tip stretch `r`, the
harmonic lattice with viscous bonds has a steady crack `u_n(t) = U(n - w t)`:

* it solves the equation of motion with the substrate springs acting exactly ahead of the tip,
* it decays exponentially ahead of the tip,
* behind the tip it approaches a *uniformly strained* wake `ε η + c₀` exponentially fast
  (no wave is left behind: the viscosity removes it),
* its tip displacement is `-r`,
* and the energy released per bond is at least the snapping energy:
  `k_p r²/2 ≤ (k - m w²) ε²/2`.

The tip displacement of the Wiener–Hopf profile is shown to be non-zero from the behaviour of
its transform high up in the upper half-plane (`ViscWH.UcV_zero_ne`), which is what allows
any `r` to be prescribed.

Not proved here: admissibility (bonds ahead below `r`), and the limit `ν → 0`.
-/
import LatticeFracture.WienerHopf.ViscProfileTransform
import LatticeFracture.WienerHopf.ViscWake
import LatticeFracture.WienerHopf.Existence
import LatticeFracture.Fracture.ViscousLattice

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

/-- The transform of the profile ahead of the tip is `Up` in the upper half-plane. -/
theorem ViscWH.lap_UcV_upper {ξ : ℂ} (hξ : -(σ / 4) < ξ.im) :
    lap (UcV k b kp c σ Lp) ξ = Up Lp ξ := by
  have hσ := W.hσ
  obtain ⟨Cd, hd⟩ := W.decay
  have eb : ExpBdd (UcV k b kp c σ Lp) Cd (-(σ / 4)) := fun s _ => (hd s).1
  have hSo : IsOpen {z : ℂ | -(σ / 4) < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected {z : ℂ | -(σ / 4) < z.im} :=
    (convex_halfSpace_im_gt _).isPreconnected
  have hf : AnalyticOnNhd ℂ (lap (UcV k b kp c σ Lp)) {z : ℂ | -(σ / 4) < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (lap_differentiableAt W.UcV_continuous eb hz).differentiableWithinAt) hSo
  have hg : AnalyticOnNhd ℂ (Up Lp) {z : ℂ | -(σ / 4) < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have hz' : -(σ / 4) < z.im := hz
      exact (W.Up_differentiableAt (by linarith)).differentiableWithinAt) hSo
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = ((0 : ℝ) : ℂ) + ((-(σ / 8) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hz₀im : z₀.im = -(σ / 8) := by rw [hz₀]; exact line_im _ _
  have hz₀S : z₀ ∈ {z : ℂ | -(σ / 4) < z.im} := by
    show -(σ / 4) < z₀.im
    rw [hz₀im]; linarith
  have hloc : ∀ᶠ z in 𝓝 z₀, lap (UcV k b kp c σ Lp) z = Up Lp z := by
    have hO : IsOpen {z : ℂ | -(σ / 4) < z.im ∧ z.im < 0} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hm : z₀ ∈ {z : ℂ | -(σ / 4) < z.im ∧ z.im < 0} := by
      show -(σ / 4) < z₀.im ∧ z₀.im < 0
      rw [hz₀im]; constructor <;> linarith
    filter_upwards [hO.mem_nhds hm] with z hz
    have h := W.lap_UcV_line hz.1 hz.2 z.re
    have e : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I = z := Complex.re_add_im z
    rwa [e] at h
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hSc hz₀S hloc hξ

/-- **The tip displacement of the Wiener–Hopf profile is not zero.** -/
theorem ViscWH.UcV_zero_ne : UcV k b kp c σ Lp 0 ≠ 0 := by
  intro h0
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨Cd, hd⟩ := W.decay
  have hCd0 : 0 ≤ Cd := by
    have := (norm_nonneg _).trans (hd 0).1
    simpa using this
  have eb : ExpBdd (UcV k b kp c σ Lp) Cd (-(σ / 4)) := fun s _ => (hd s).1
  have eb' : ExpBdd (U1cV k b kp c σ Lp) Cd (-(σ / 4)) := fun s _ => (hd s).2
  have hcN : 0 < ‖cN Lp‖ := norm_pos_iff.mpr W.cN_ne_zero
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + 2 * Cd * Real.exp B / ‖cN Lp‖ := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs]
    have : 0 ≤ 2 * Cd * Real.exp B / ‖cN Lp‖ := by positivity
    linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ = ((0 : ℝ) : ℂ) + (s : ℂ) * I := ⟨_, rfl⟩
  have hξim : ξ.im = s := by rw [hξ]; exact line_im _ _
  have hξre : ξ.re = 0 := by rw [hξ]; exact line_re _ _
  have hξn : ‖ξ‖ = s := by
    rw [hξ, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hξI : ‖ξ + I‖ = s + 1 := by
    have : ξ + I = (((s + 1 : ℝ)) : ℂ) * I := by rw [hξ]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hld := lap_deriv (fun t => W.UcV_hasDerivAt t) W.U1cV_continuous eb eb' (ξ := ξ)
    (by rw [hξim]; linarith)
  rw [h0, neg_zero, zero_sub, W.lap_UcV_upper (by rw [hξim]; linarith)] at hld
  have hl := lap_norm_le eb' (ξ := ξ) (by rw [hξim]; linarith)
  have hl' : ‖lap (U1cV k b kp c σ Lp) ξ‖ ≤ Cd / s := by
    refine hl.trans ?_
    rw [hξim]
    exact div_le_div_of_nonneg_left hCd0 (by linarith) (by linarith)
  have hn : ‖I * ξ * Up Lp ξ‖ = s * ‖Up Lp ξ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hξn]
  have hup : ‖cN Lp‖ / ((s + 1) * Real.exp B) ≤ ‖Up Lp ξ‖ := by
    unfold Up
    rw [norm_div, norm_mul, hξI]
    have hb := (norm_cexp_bounds (W.Lp_bdd ξ (by rw [hξim]; linarith))).1
    have hpos : 0 < ‖cexp (Lp ξ)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    exact div_le_div_of_nonneg_left hcN.le (by positivity)
      (mul_le_mul_of_nonneg_left hb (by linarith))
  have h1 : s * ‖Up Lp ξ‖ ≤ Cd / s := by
    rw [← hn, hld, norm_neg]; exact hl'
  have h2 : s * (‖cN Lp‖ / ((s + 1) * Real.exp B)) ≤ Cd / s :=
    (mul_le_mul_of_nonneg_left hup (by linarith)).trans h1
  have hE : 0 < Real.exp B := Real.exp_pos B
  have hs0 : 0 < s := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs0] at h2
  -- s² ‖cN‖ ≤ Cd (s+1) e^B
  have hkey : s * ‖cN Lp‖ = ‖cN Lp‖ + 2 * Cd * Real.exp B := by
    rw [hs]; field_simp
  have hCE : 0 ≤ Cd * Real.exp B := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs1 hCE, mul_pos hs0 hcN]

end

/-- Real part of a complex multiple of the right-hand side of the viscous lattice equation. -/
theorem visc_re_eq (lam A Bz Cz A1 B1 C1 E : ℂ) (k c kp b : ℝ) (hb : b ≠ 0) :
    b * (lam * (((k : ℂ) * (A - 2 * Bz + Cz) - (c : ℂ) * (A1 - 2 * B1 + C1) - (kp : ℂ) * E)
        / (b : ℂ))).re
      = k * ((lam * A).re - (lam * Bz).re) - c * ((lam * A1).re - (lam * B1).re)
        - (k * ((lam * Bz).re - (lam * Cz).re) - c * ((lam * B1).re - (lam * C1).re))
        - kp * (lam * E).re := by
  rw [← mul_div_assoc, Complex.div_ofReal_re, mul_div_cancel₀ _ hb]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem tendsto_zero_of_exp_atTop {f : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ η, |f η| ≤ C * Real.exp (-δ * η)) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ => C * Real.exp (-δ * η)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -δ < 0))).const_mul C
  rw [mul_zero] at h1
  exact squeeze_zero_norm (fun η => by rw [Real.norm_eq_abs]; exact h η) h1

theorem tendsto_zero_of_exp_atBot {f : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ η, η ≤ 0 → |f η| ≤ C * Real.exp (δ * η)) : Tendsto f atBot (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ => C * Real.exp (δ * η)) atBot (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
  rw [Real.norm_eq_abs]; exact h η hη

section

variable {k m kp w ν : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Existence of the steady crack with bond viscosity** (harmonic bonds).  For every speed
below the sound speed, every bond viscosity, and every tip stretch `r` there is a steady
crack: exponential decay ahead, a uniformly strained wake behind (no wave), tip displacement
`-r`, and energy release at least the snapping energy. -/
theorem viscous_harmonic_crack_exists (hk : 0 < k) (hb : 0 < m * w ^ 2) (hbk : m * w ^ 2 < k)
    (hkp : 0 < kp) (hkpb : kp < 36 * (m * w ^ 2)) (hν : 0 < ν * w) (r : ℝ) :
    ∃ (ε c₀ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      SteadyViscousCrack (harmonic k) m kp w ν U U1 U2 ∧ 0 < δ ∧ U 0 = -r ∧
      (∀ η, |U η| ≤ C * Real.exp (-δ * η) ∧ |U1 η| ≤ C * Real.exp (-δ * η)) ∧
      (∀ η, η ≤ 0 → |U η - (ε * η + c₀)| ≤ C * Real.exp (δ * η) ∧
        |U1 η - ε| ≤ C * Real.exp (δ * η)) ∧
      kp / 2 * r ^ 2 ≤ (k - m * w ^ 2) / 2 * ε ^ 2 := by
  have vd : ViscData k (m * w ^ 2) kp (ν * w) := ⟨hk, hb, hbk, hkp, hkpb, hν⟩
  obtain ⟨σ, B, Lp, Lm, W⟩ := vd.exists_ViscWH
  have hσ := W.hσ
  obtain ⟨α₁, Cw, hw⟩ := W.wake
  obtain ⟨Cd, hd⟩ := W.decay
  have hU0 := W.UcV_zero_ne
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = (-r : ℂ) / UcV k (m * w ^ 2) kp (ν * w) σ Lp 0 :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(kp / (k - m * w ^ 2)) := ⟨_, rfl⟩
  rw [← ha] at hw
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, Uc = UcV k (m * w ^ 2) kp (ν * w) σ Lp := ⟨_, rfl⟩
  obtain ⟨U1c, hU1c⟩ : ∃ U1c : ℝ → ℂ, U1c = U1cV k (m * w ^ 2) kp (ν * w) σ Lp := ⟨_, rfl⟩
  rw [← hUc] at hU0 hlam
  rw [← hUc, ← hU1c] at hw hd
  have hder1 : ∀ η, HasDerivAt Uc (U1c η) η := by
    intro η; rw [hUc, hU1c]; exact W.UcV_hasDerivAt η
  have hder2 : ∀ η : ℝ, η ≠ 0 → HasDerivAt U1c
      ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)) / ((m * w ^ 2 : ℝ) : ℂ)) η := by
    intro η hη; rw [hUc, hU1c]; exact W.U1cV_hasDerivAt hη
  have hcont : Continuous U1c := by rw [hU1c]; exact W.U1cV_continuous
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖lam‖ * max Cd Cw := ⟨_, rfl⟩
  have hre : ∀ (z : ℂ) (D E : ℝ), ‖z‖ ≤ D * E → 0 ≤ E → D ≤ max Cd Cw →
      |(lam * z).re| ≤ C * E := by
    intro z D E hz hE hD
    calc |(lam * z).re| ≤ ‖lam * z‖ := Complex.abs_re_le_norm _
      _ = ‖lam‖ * ‖z‖ := norm_mul _ _
      _ ≤ ‖lam‖ * (max Cd Cw * E) :=
          mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right hD hE)) (norm_nonneg _)
      _ = C * E := by rw [hC]; ring
  have hcrack : SteadyViscousCrack (harmonic k) m kp w ν (fun η => (lam * Uc η).re)
      (fun η => (lam * U1c η).re)
      (fun η => (lam * ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)) / ((m * w ^ 2 : ℝ) : ℂ))).re) :=
    { deriv := fun η => hasDerivAt_re ((hder1 η).const_mul lam)
      deriv2 := fun η hη => hasDerivAt_re ((hder2 η hη).const_mul lam)
      cont1 := Complex.continuous_re.comp (continuous_const.mul hcont)
      free := fun η hη => by
        beta_reduce
        rw [if_neg (not_lt.mpr hη.le), visc_re_eq _ _ _ _ _ _ _ _ _ _ _ _ hb.ne']
        simp only [viscTension, harmonic, sub_add_cancel, ← sub_eq_add_neg, mul_zero,
          Complex.zero_re]
        ring
      bonded := fun η hη => by
        beta_reduce
        rw [if_pos hη, visc_re_eq _ _ _ _ _ _ _ _ _ _ _ _ hb.ne']
        simp only [viscTension, harmonic, sub_add_cancel, ← sub_eq_add_neg] }
  have htip : (lam * Uc 0).re = -r := by
    rw [hlam, div_mul_cancel₀ _ hU0]
    simp
  have hahead : ∀ η, |(lam * Uc η).re| ≤ C * Real.exp (-(σ / 4) * η) ∧
      |(lam * U1c η).re| ≤ C * Real.exp (-(σ / 4) * η) := fun η =>
    ⟨hre _ _ _ (hd η).1 (Real.exp_nonneg _) (le_max_left _ _),
      hre _ _ _ (hd η).2 (Real.exp_nonneg _) (le_max_left _ _)⟩
  have hbehind : ∀ η, η ≤ 0 →
      |(lam * Uc η).re - (lam.re * a * η + (lam * (α₁ * I)).re)| ≤ C * Real.exp (σ / 4 * η) ∧
      |(lam * U1c η).re - lam.re * a| ≤ C * Real.exp (σ / 4 * η) := by
    intro η hη
    obtain ⟨h1, h2⟩ := hw η hη
    have e1 : (lam * Uc η).re - (lam.re * a * η + (lam * (α₁ * I)).re)
        = (lam * (Uc η - ((a : ℂ) * η + α₁ * I))).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have e2 : (lam * U1c η).re - lam.re * a = (lam * (U1c η - (a : ℂ))).re := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [e1, e2]
    exact ⟨hre _ _ _ h1 (Real.exp_nonneg _) (le_max_right _ _),
      hre _ _ _ h2 (Real.exp_nonneg _) (le_max_right _ _)⟩
  have hδ : 0 < σ / 4 := by linarith
  have hbal := hcrack.uniform_wake_le (r := r) (ε := lam.re * a) (c₀ := (lam * (α₁ * I)).re)
    hν.le (by show Continuous fun d : ℝ => k * d; fun_prop)
    (tendsto_zero_of_exp_atTop hδ fun η => (hahead η).1)
    (tendsto_zero_of_exp_atTop hδ fun η => (hahead η).2) htip
    (tendsto_zero_of_exp_atBot hδ fun η hη => (hbehind η hη).1)
    (tendsto_zero_of_exp_atBot hδ fun η hη => (hbehind η hη).2)
  refine ⟨lam.re * a, (lam * (α₁ * I)).re, C, σ / 4, _, _, _, hcrack, hδ, htip, hahead,
    hbehind, ?_⟩
  have e : (harmonic k).force (lam.re * a) * (lam.re * a) - (harmonic k).energy (lam.re * a)
      - m * w ^ 2 / 2 * (lam.re * a) ^ 2 = (k - m * w ^ 2) / 2 * (lam.re * a) ^ 2 := by
    show k * (lam.re * a) * (lam.re * a) - harmonicEnergy k (lam.re * a)
      - m * w ^ 2 / 2 * (lam.re * a) ^ 2 = _
    unfold harmonicEnergy
    ring
  rw [e] at hbal
  exact hbal

end

end LatticeFracture

/-
# The harmonic crack ahead of the tip against its continued wave form: one cell

The two pointwise bounds needed by `SupKData.cut_ends`, on a cell `xa ≤ x ≤ xb` ahead of the tip:
`SupKData.dev_cell_lo` (`-εL p ≤ H x - cutWv x`) and `SupKData.dev_cell_up`
(`H x - cutWv x ≤ εU p`).  The profile is `g (β e^{-β x} ∓ err)` up to the sharp kernel bounds
(`SupKData.ahead_exp_sharp`, `0.9767 ≤ g ≤ 1.0239`); the wave form is evaluated at the left end
of the cell in product form, and the change over the cell is bounded through the difference of
the two slopes (no derivative is used: `sin a - sin b`, `1 - βδ ≤ e^{-βδ} ≤ 1 - βδ + (βδ)²`).
-/
import LatticeFracture.Analytic.CutWave
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.WienerHopf.AheadSharp
import LatticeFracture.Analytic.TipExact

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem exp_neg_le_quad {v : ℝ} (hv : 0 ≤ v) : exp (-v) ≤ 1 - v + v ^ 2 := by
  have h1 : v + 1 ≤ exp v := add_one_le_exp v
  have hpos := exp_pos v
  have h2 : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (-v) := exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_nonneg hv (mul_nonneg hv hv),
    mul_nonneg (mul_nonneg hv hv) hv]

theorem mul_div_le_self_of_le {p pu X : ℝ} (hpu : 0 < pu) (hp : p ≤ pu) (hX : 0 ≤ X) :
    p * (X / pu) ≤ X := by
  rw [← mul_div_assoc, div_le_iff₀ hpu]
  nlinarith [mul_le_mul_of_nonneg_right hp hX]

theorem le_mul_div_of_le {p pl Y : ℝ} (hpl : 0 < pl) (hp : pl ≤ p) (hY : 0 ≤ Y) :
    Y ≤ p * (Y / pl) := by
  rw [← mul_div_assoc, le_div_iff₀ hpl]
  nlinarith [mul_le_mul_of_nonneg_right hp hY]

theorem kernel_factor_range {P : ℝ} (hP : |P| ≤ 0.0233) :
    0.9767 ≤ exp P ∧ exp P ≤ 1.0239 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hP
  constructor
  · have := add_one_le_exp P
    linarith
  · have a1 : exp P ≤ exp 0.0233 := exp_le_exp.mpr h2
    have a2 := add_one_le_exp (-(0.0233 : ℝ))
    have hpos := exp_pos (0.0233 : ℝ)
    have a3 : exp (-(0.0233 : ℝ)) * exp 0.0233 = 1 := by rw [← exp_add]; simp
    have a4 := mul_le_mul_of_nonneg_right a2 hpos.le
    rw [a3] at a4
    linarith

/-- The wave form on a cell, split at the left end of the cell. -/
theorem cutWv_split {σ : ℝ} (hs : sin (ξ₁ / 2) ≠ 0) (x xa : ℝ) :
    cutWv k b kp ξ₁ ζ₁ β σ x
      = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re - kp / (k - b) * xa - kp / (k - b) * (x - xa)
        + kp / (k - b) * (waveRho k b kp ξ₁ ζ₁ β
          * (cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * xa / 2) * sin (ξ₁ * xa / 2) / sin (ξ₁ / 2)))
        + kp / (k - b) * (waveRho k b kp ξ₁ ζ₁ β
          * (cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (x + xa) / 2) * sin (ξ₁ * (x - xa) / 2)
            / sin (ξ₁ / 2))) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = waveChi k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  have i1 : sin (χ - ξ₁ * xa) - sin χ = -(2 * (cos (χ - ξ₁ * xa / 2) * sin (ξ₁ * xa / 2))) := by
    rw [sin_sub_sin, show (χ - ξ₁ * xa - χ) / 2 = -(ξ₁ * xa / 2) by ring,
      show (χ - ξ₁ * xa + χ) / 2 = χ - ξ₁ * xa / 2 by ring, sin_neg]
    ring
  have i2 : sin (χ - ξ₁ * x) - sin (χ - ξ₁ * xa)
      = -(2 * (cos (χ - ξ₁ * (x + xa) / 2) * sin (ξ₁ * (x - xa) / 2))) := by
    rw [sin_sub_sin, show (χ - ξ₁ * x - (χ - ξ₁ * xa)) / 2 = -(ξ₁ * (x - xa) / 2) by ring,
      show (χ - ξ₁ * x + (χ - ξ₁ * xa)) / 2 = χ - ξ₁ * (x + xa) / 2 by ring, sin_neg]
    ring
  have i3 : sin (χ - ξ₁ * x) - sin χ
      = -(2 * (cos (χ - ξ₁ * xa / 2) * sin (ξ₁ * xa / 2)))
        - 2 * (cos (χ - ξ₁ * (x + xa) / 2) * sin (ξ₁ * (x - xa) / 2)) := by linarith
  unfold cutWv
  rw [← hχ, i3]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **Lower bound of the profile against the wave form on a cell ahead of the tip.** -/
theorem SupKData.dev_cell_lo (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    {x xa xb xl xu χl χu ρu βl βu pl pu cM sM dm ea eaU A cU m fa εL : ℝ}
    (hx1 : xa ≤ x) (hx2 : x ≤ xb) (hxa : 0 ≤ xa) (hxb : xu * xb ≤ 3)
    (hξ1 : xl ≤ ξ₁) (hξ2 : ξ₁ ≤ xu) (hxl : 0 ≤ xl)
    (hχ1 : χl ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χu)
    (hχu : χu ≤ 157 / 100)
    (hρ2 : waveRho k b kp ξ₁ ζ₁ β ≤ ρu)
    (hβ1 : βl ≤ β) (hβ2 : β ≤ βu) (hβl : 0 ≤ βl)
    (hp1 : pl ≤ kp / (k - b)) (hp2 : kp / (k - b) ≤ pu) (hpl : 0 < pl)
    (hq0 : 0 ≤ χl - xu * xa / 2) (hq1 : xu * xa / 2 ≤ 157 / 100)
    (hcM : cosU (χl - xu * xa / 2) ≤ cM) (hsM : sinU (xu * xa / 2) ≤ sM)
    (hdm : dm ≤ sinL (xl / 2)) (hdm0 : 0 < dm) (hxu2 : xu / 2 ≤ 157 / 100)
    (hea : ea ≤ exp (-(βu * xa))) (hea0 : 0 ≤ ea) (heaU : exp (-(βl * xa)) ≤ eaU)
    (hfa : fa ≤ -(1.0239 * βu * (1 - ea) / pl) - 1.0239 * (0.1003 + 0.02385 * βu) / pl
      + (xa - ρu * (cM * sM / dm)))
    (hA0 : 0 ≤ A) (hA : A = 0 ∨ A ≤ χl - xu * (xa + xb) / 2 ∨ A ≤ xl * xa - χu)
    (hcU : cosU A ≤ cU) (hcU0 : 0 ≤ cU)
    (hm : 1.0239 * βu ^ 2 * eaU / pl + ρu * (xu / (2 * dm)) * cU - 1 ≤ m) (hm0 : 0 ≤ m)
    (hε : -εL + m * (xb - xa) ≤ fa) :
    -εL * (kp / (k - b))
      ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x := by
  have hξ := S.kd.hξ
  have hβ := S.hβ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hρ0 := S.waveRho_nonneg hπ
  have hpi := pi_gt_three
  have hsin : 0 < sin (ξ₁ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hx0 : 0 ≤ x := hxa.trans hx1
  have hxb0 : 0 ≤ xb := hx0.trans hx2
  have hxu0 : 0 ≤ xu := hxl.trans (hξ1.trans hξ2)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x - xa := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ xb - xa := by rw [hδ]; linarith
  -- the profile
  have key := (abs_le.mp (S.ahead_exp_sharp W hx0)).1
  obtain ⟨g1, g2⟩ := kernel_factor_range S.ahead_P_sharp
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  rw [← hg] at key g1 g2
  have hg0 : 0 ≤ g := by linarith
  obtain ⟨Ea, hEa⟩ : ∃ Ea : ℝ, Ea = exp (-(β * xa)) := ⟨_, rfl⟩
  have hEa1 : ea ≤ Ea :=
    hea.trans (by rw [hEa]; exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ2 hxa]))
  have hEa2 : Ea ≤ eaU :=
    le_trans (by rw [hEa]; exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ1 hxa]))
      heaU
  have hEa0 : 0 ≤ Ea := hea0.trans hEa1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = exp (-(β * δ)) := ⟨_, rfl⟩
  have hD1 : 1 - β * δ ≤ D := by
    rw [hD]; have := add_one_le_exp (-(β * δ)); linarith
  have hexp : exp (-β * x) = Ea * D := by
    rw [hEa, hD, ← exp_add]; congr 1; rw [hδ]; ring
  rw [hexp] at key
  have hEa3 : Ea ≤ 1 := by
    rw [hEa]; exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ.le hxa])
  have hT := S.tip_exact W
  rw [← hg] at hT
  have t1 : β * g * (1 - Ea) ≤ 1.0239 * βu * (1 - ea) := by
    have a := mul_le_mul g2 hβ2 hβ.le (by norm_num)
    have c := mul_le_mul a (show 1 - Ea ≤ 1 - ea by linarith) (by linarith)
      (mul_nonneg (by norm_num) (hβ.le.trans hβ2))
    linarith [show g * β * (1 - Ea) = β * g * (1 - Ea) by ring]
  have t2 : β ^ 2 * g * Ea ≤ 1.0239 * βu ^ 2 * eaU := by
    have a : β ^ 2 ≤ βu ^ 2 := pow_le_pow_left₀ hβ.le hβ2 2
    have c := mul_le_mul g2 a (sq_nonneg β) (by norm_num)
    have e := mul_le_mul c hEa2 hEa0 (by positivity)
    linarith [show g * β ^ 2 * Ea = β ^ 2 * g * Ea by ring]
  have t3 : g * (0.1003 + 0.02385 * β) ≤ 1.0239 * (0.1003 + 0.02385 * βu) :=
    mul_le_mul g2 (by linarith) (by positivity) (by norm_num)
  have m1 := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ β * g * Ea by positivity)
  have t2δ := mul_le_mul_of_nonneg_right t2 hδ0
  have hHlow : -(1.0239 * βu * (1 - ea)) - 1.0239 * βu ^ 2 * eaU * δ
      - 1.0239 * (0.1003 + 0.02385 * βu)
      ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := by
    have e1 : β * g * Ea * (1 - β * δ) = β * g * Ea - β ^ 2 * g * Ea * δ := by ring
    have e2 : β * g * (Ea * D) = β * g * Ea * D := by ring
    have e3 : β * g * (1 - Ea) = β * g - β * g * Ea := by ring
    linarith
  -- the wave form
  have hw := cutWv_split (k := k) (b := b) (kp := kp) (ζ₁ := ζ₁) (β := β) (σ := σ) hsin.ne' x xa
  rw [← hδ] at hw
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = waveChi k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := ⟨_, rfl⟩
  rw [← hχ, ← hρ, ← hpd, ← hH0] at hw
  rw [← hχ] at hχ1 hχ2
  rw [← hρ] at hρ2 hρ0
  rw [← hpd] at hp hp1 hp2 ⊢
  rw [← hH0] at hHlow
  have mξa1 : ξ₁ * xa ≤ xu * xa := mul_le_mul_of_nonneg_right hξ2 hxa
  have mξa0 : 0 ≤ ξ₁ * xa := mul_nonneg hξ.le hxa
  obtain ⟨-, c2, -, -⟩ := trig_encl (x := χ - ξ₁ * xa / 2) (A := χl - xu * xa / 2) (B := χu)
    hq0 (by linarith) (by linarith) hχu
  have c0 : 0 ≤ cos (χ - ξ₁ * xa / 2) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [pi_gt_d2])
  obtain ⟨-, -, -, s2⟩ := trig_encl (x := ξ₁ * xa / 2) (A := 0) (B := xu * xa / 2)
    le_rfl (by linarith) (by linarith) hq1
  have s0 : 0 ≤ sin (ξ₁ * xa / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  obtain ⟨-, -, d1, -⟩ := trig_encl (x := ξ₁ / 2) (A := xl / 2) (B := xu / 2)
    (by linarith) (by linarith) (by linarith) hxu2
  have hsn : dm ≤ sin (ξ₁ / 2) := hdm.trans d1
  obtain ⟨Qa, hQa⟩ : ∃ Q : ℝ, Q = cos (χ - ξ₁ * xa / 2) * sin (ξ₁ * xa / 2) / sin (ξ₁ / 2) :=
    ⟨_, rfl⟩
  have hQa0 : 0 ≤ Qa := by rw [hQa]; exact div_nonneg (mul_nonneg c0 s0) hsin.le
  have hQaU : Qa ≤ cM * sM / dm := by
    rw [hQa]
    exact (prod_quot_encl (cm := 0) (sm := 0) (dM := sin (ξ₁ / 2)) c0 (c2.trans hcM) s0
      (s2.trans hsM) hsn le_rfl le_rfl le_rfl hdm0).2
  -- the change over the cell
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = χ - ξ₁ * (x + xa) / 2 := ⟨_, rfl⟩
  have mx1 : ξ₁ * (x + xa) / 2 ≤ xu * (xa + xb) / 2 := by
    have : ξ₁ * (x + xa) ≤ xu * (xa + xb) := mul_le_mul hξ2 (by linarith) (by linarith) hxu0
    linarith
  have mx2 : xl * xa ≤ ξ₁ * (x + xa) / 2 := by
    have : xl * xa ≤ ξ₁ * xa := mul_le_mul_of_nonneg_right hξ1 hxa
    have : ξ₁ * xa ≤ ξ₁ * ((x + xa) / 2) := mul_le_mul_of_nonneg_left (by linarith) hξ.le
    linarith
  have mx3 : ξ₁ * (x + xa) / 2 ≤ 3 := by
    have : ξ₁ * (x + xa) ≤ xu * (xb + xb) := mul_le_mul hξ2 (by linarith) (by linarith) hxu0
    linarith
  have hθabs : |θ| ≤ π := by
    rw [abs_le, hθ]; constructor <;> linarith [mul_nonneg hξ.le (show 0 ≤ (x + xa) / 2 by linarith)]
  have hAθ : A ≤ |θ| := by
    rcases hA with h | h | h
    · rw [h]; exact abs_nonneg _
    · exact le_trans (by rw [hθ]; linarith) (le_abs_self θ)
    · exact le_trans (by rw [hθ]; linarith) (neg_le_abs θ)
  have hcθ : cos θ ≤ cU := by
    rw [← cos_abs θ]
    exact ((cos_le_cos_of_nonneg_of_le_pi hA0 hθabs hAθ).trans (cos_le_cosU hA0)).trans hcU
  have mδ0 : 0 ≤ ξ₁ * δ / 2 := by positivity
  have mδ1 : ξ₁ * δ / 2 ≤ 3 := by
    have : ξ₁ * δ ≤ xu * xb := mul_le_mul hξ2 (by linarith) hδ0 hxu0
    linarith
  have sδ0 : 0 ≤ sin (ξ₁ * δ / 2) := sin_nonneg_of_nonneg_of_le_pi mδ0 (by linarith)
  have sδ1 : sin (ξ₁ * δ / 2) ≤ ξ₁ * δ / 2 := sin_le mδ0
  obtain ⟨Qd, hQd⟩ : ∃ Q : ℝ, Q = cos θ * sin (ξ₁ * δ / 2) / sin (ξ₁ / 2) := ⟨_, rfl⟩
  have hQdU : Qd ≤ xu / (2 * dm) * cU * δ := by
    have n1 : cos θ * sin (ξ₁ * δ / 2) ≤ cU * (xu * δ / 2) := by
      have a := mul_le_mul_of_nonneg_right hcθ sδ0
      have c := mul_le_mul_of_nonneg_left sδ1 hcU0
      have e : ξ₁ * δ / 2 ≤ xu * δ / 2 := by
        have := mul_le_mul_of_nonneg_right hξ2 hδ0; linarith
      have f := mul_le_mul_of_nonneg_left e hcU0
      linarith
    have n0 : 0 ≤ cU * (xu * δ / 2) := by positivity
    rw [hQd, show xu / (2 * dm) * cU * δ = cU * (xu * δ / 2) / dm by field_simp,
      div_le_div_iff₀ hsin hdm0]
    have a := mul_le_mul_of_nonneg_right n1 hdm0.le
    have c := mul_le_mul_of_nonneg_left hsn n0
    linarith
  have hρu0 : 0 ≤ ρu := hρ0.trans hρ2
  have hQdU0 : 0 ≤ xu / (2 * dm) * cU * δ := by positivity
  have r1 : ρ * Qa ≤ ρu * (cM * sM / dm) := mul_le_mul hρ2 hQaU hQa0 hρu0
  have r2 : ρ * Qd ≤ ρu * (xu / (2 * dm) * cU * δ) :=
    (mul_le_mul_of_nonneg_left hQdU hρ0).trans (mul_le_mul_of_nonneg_right hρ2 hQdU0)
  rw [← hθ, ← hQa, ← hQd] at hw
  have hwU : cutWv k b kp ξ₁ ζ₁ β σ x ≤ H0 - p * xa - p * δ + p * (ρu * (cM * sM / dm))
      + p * (ρu * (xu / (2 * dm) * cU * δ)) := by
    rw [hw]
    have := mul_le_mul_of_nonneg_left r1 hp.le
    have := mul_le_mul_of_nonneg_left r2 hp.le
    linarith
  -- assembly
  have hβu0 : 0 ≤ βu := hβl.trans (hβ1.trans hβ2)
  have a1 := le_mul_div_of_le (p := p) (Y := 1.0239 * βu * (1 - ea)) hpl hp1
    (mul_nonneg (by positivity) (by linarith))
  have a2 := le_mul_div_of_le (p := p) (Y := 1.0239 * (0.1003 + 0.02385 * βu)) hpl hp1
    (by positivity)
  have heaU0 : 0 ≤ eaU := hEa0.trans hEa2
  have a3 := le_mul_div_of_le (p := p) (Y := 1.0239 * βu ^ 2 * eaU) hpl hp1 (by positivity)
  have a3δ := mul_le_mul_of_nonneg_right a3 hδ0
  have pf := mul_le_mul_of_nonneg_left hfa hp.le
  have pm := mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le hδ0)
  have pm2 := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hp.le hm0)
  have pe := mul_le_mul_of_nonneg_left hε hp.le
  have e1 : p * (-(1.0239 * βu * (1 - ea) / pl) - 1.0239 * (0.1003 + 0.02385 * βu) / pl
        + (xa - ρu * (cM * sM / dm)))
      = -(p * (1.0239 * βu * (1 - ea) / pl)) - p * (1.0239 * (0.1003 + 0.02385 * βu) / pl)
        + p * xa - p * (ρu * (cM * sM / dm)) := by ring
  have e2 : p * δ * (1.0239 * βu ^ 2 * eaU / pl + ρu * (xu / (2 * dm)) * cU - 1)
      = p * (1.0239 * βu ^ 2 * eaU / pl) * δ + p * (ρu * (xu / (2 * dm) * cU * δ)) - p * δ := by
    ring
  have e3 : p * (-εL + m * (xb - xa)) = -εL * p + p * m * (xb - xa) := by ring
  have e4 : p * δ * m = p * m * δ := by ring
  linarith

set_option maxHeartbeats 1600000 in
/-- **Upper bound of the profile against the wave form on a cell ahead of the tip.** -/
theorem SupKData.dev_cell_up (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    {x xa xb xl xu χl χu ρl βl βu pl pu cm sm dM ea eaU Bq cLo m fa εU : ℝ}
    (hx1 : xa ≤ x) (hx2 : x ≤ xb) (hxa : 0 ≤ xa) (hxb : xu * xb ≤ 3)
    (hξ1 : xl ≤ ξ₁) (hξ2 : ξ₁ ≤ xu) (hxl : 0 ≤ xl)
    (hχ1 : χl ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χu)
    (hρ1 : ρl ≤ waveRho k b kp ξ₁ ζ₁ β) (hρl : 0 ≤ ρl)
    (hβ1 : βl ≤ β) (hβ2 : β ≤ βu) (hβl : 0 ≤ βl)
    (hp1 : pl ≤ kp / (k - b)) (hp2 : kp / (k - b) ≤ pu) (hpl : 0 < pl)
    (hq0 : 0 ≤ χl - xu * xa / 2) (hq1 : xu * xa / 2 ≤ 157 / 100)
    (hqB : χu - xl * xa / 2 ≤ 157 / 100)
    (hcm : cm ≤ cosL (χu - xl * xa / 2)) (hcm0 : 0 ≤ cm)
    (hsm : sm ≤ sinL (xl * xa / 2)) (hsm0 : 0 ≤ sm)
    (hdM : sinU (xu / 2) ≤ dM) (hxu2 : xu / 2 ≤ 157 / 100)
    (hea : ea ≤ exp (-(βu * xa))) (hea0 : 0 ≤ ea) (heaU : exp (-(βl * xa)) ≤ eaU)
    (heaU1 : eaU ≤ 1)
    (hfa : 1.0239 * (0.1003 + 0.02385 * βu) / pl - 0.9767 * βl * (1 - eaU) / pu
      + (xa - ρl * (cm * sm / dM)) ≤ fa)
    (hB1 : χu - xl * xa ≤ Bq) (hB2 : xu * (xa + xb) / 2 - χl ≤ Bq) (hB0 : 0 ≤ Bq) (hB3 : Bq ≤ 3)
    (hcLo : cLo ≤ cosL Bq) (hcLo0 : 0 ≤ cLo)
    (hu0 : xu * (xb - xa) / 2 ≤ 1) (hβh : βu * (xb - xa) ≤ 1)
    (hm : 1 - ρl * cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)
      - 0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)) / pu ≤ m) (hm0 : 0 ≤ m)
    (hε : fa + m * (xb - xa) ≤ εU) :
    (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x
      ≤ εU * (kp / (k - b)) := by
  have hξ := S.kd.hξ
  have hβ := S.hβ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hpi := pi_gt_three
  have hsin : 0 < sin (ξ₁ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hx0 : 0 ≤ x := hxa.trans hx1
  have hxb0 : 0 ≤ xb := hx0.trans hx2
  have hxu0 : 0 ≤ xu := hxl.trans (hξ1.trans hξ2)
  have hβu0 : 0 ≤ βu := hβl.trans (hβ1.trans hβ2)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x - xa := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ xb - xa := by rw [hδ]; linarith
  have hh0 : 0 ≤ xb - xa := hδ0.trans hδ1
  -- the profile
  have key := (abs_le.mp (S.ahead_exp_sharp W hx0)).2
  obtain ⟨g1, g2⟩ := kernel_factor_range S.ahead_P_sharp
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  rw [← hg] at key g1 g2
  have hg0 : 0 ≤ g := by linarith
  obtain ⟨Ea, hEa⟩ : ∃ Ea : ℝ, Ea = exp (-(β * xa)) := ⟨_, rfl⟩
  have hEa1 : ea ≤ Ea :=
    hea.trans (by rw [hEa]; exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ2 hxa]))
  have hEa2 : Ea ≤ eaU :=
    le_trans (by rw [hEa]; exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ1 hxa]))
      heaU
  have hEa0 : 0 ≤ Ea := hea0.trans hEa1
  have heaU0 : 0 ≤ eaU := hEa0.trans hEa2
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = exp (-(β * δ)) := ⟨_, rfl⟩
  have hβδ0 : 0 ≤ β * δ := mul_nonneg hβ.le hδ0
  have hD1 : D ≤ 1 - β * δ + (β * δ) ^ 2 := by rw [hD]; exact exp_neg_le_quad hβδ0
  have hexp : exp (-β * x) = Ea * D := by
    rw [hEa, hD, ← exp_add]; congr 1; rw [hδ]; ring
  rw [hexp] at key
  have hT := S.tip_exact W
  rw [← hg] at hT
  have t1 : 0.9767 * βl * (1 - eaU) ≤ β * g * (1 - Ea) := by
    have a := mul_le_mul g1 hβ1 hβl hg0
    have c := mul_le_mul a (show 1 - eaU ≤ 1 - Ea by linarith) (by linarith)
      (mul_nonneg hg0 hβ.le)
    linarith [show g * β * (1 - Ea) = β * g * (1 - Ea) by ring]
  have t2 : 0.9767 * βl ^ 2 * ea ≤ β ^ 2 * g * Ea := by
    have a : βl ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβl hβ1 2
    have c := mul_le_mul g1 a (sq_nonneg βl) hg0
    have e := mul_le_mul c hEa1 hea0 (by positivity)
    linarith [show g * β ^ 2 * Ea = β ^ 2 * g * Ea by ring]
  have t3 : g * (0.1003 + 0.02385 * β) ≤ 1.0239 * (0.1003 + 0.02385 * βu) :=
    mul_le_mul g2 (by linarith) (by positivity) (by norm_num)
  have hβδ1 : β * δ ≤ βu * (xb - xa) := mul_le_mul hβ2 hδ1 hδ0 hβu0
  have hone : 0 ≤ 1 - βu * (xb - xa) := by linarith
  -- β² g Ea δ (1 - βδ) ≥ 0.9767 βl² ea (1 - βu h) δ
  have t4 : 0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)) * δ
      ≤ β ^ 2 * g * Ea * (1 - β * δ) * δ := by
    have a := mul_le_mul t2 (show 1 - βu * (xb - xa) ≤ 1 - β * δ by linarith) hone
      (by positivity)
    exact mul_le_mul_of_nonneg_right a hδ0
  have m1 := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ β * g * Ea by positivity)
  have hHup : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      ≤ -(0.9767 * βl * (1 - eaU)) - 0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)) * δ
        + 1.0239 * (0.1003 + 0.02385 * βu) := by
    have e3 : β * g * (1 - Ea) = β * g - β * g * Ea := by ring
    have e1 : β * g * Ea * (1 - β * δ + (β * δ) ^ 2)
        = β * g * Ea - β ^ 2 * g * Ea * (1 - β * δ) * δ := by ring
    have e2 : β * g * (Ea * D) = β * g * Ea * D := by ring
    linarith
  -- the wave form
  have hw := cutWv_split (k := k) (b := b) (kp := kp) (ζ₁ := ζ₁) (β := β) (σ := σ) hsin.ne' x xa
  rw [← hδ] at hw
  have hρ0 := S.waveRho_nonneg hπ
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = waveChi k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := ⟨_, rfl⟩
  rw [← hχ, ← hρ, ← hpd, ← hH0] at hw
  rw [← hχ] at hχ1 hχ2
  rw [← hρ] at hρ1 hρ0
  rw [← hpd] at hp hp1 hp2 ⊢
  rw [← hH0] at hHup
  have mξa1 : ξ₁ * xa ≤ xu * xa := mul_le_mul_of_nonneg_right hξ2 hxa
  have mξa2 : xl * xa ≤ ξ₁ * xa := mul_le_mul_of_nonneg_right hξ1 hxa
  have mξa0 : 0 ≤ xl * xa := mul_nonneg hxl hxa
  obtain ⟨c1, -, -, -⟩ := trig_encl (x := χ - ξ₁ * xa / 2) (A := χl - xu * xa / 2)
    (B := χu - xl * xa / 2) hq0 (by linarith) (by linarith) hqB
  obtain ⟨-, -, s1, -⟩ := trig_encl (x := ξ₁ * xa / 2) (A := xl * xa / 2) (B := xu * xa / 2)
    (by linarith) (by linarith) (by linarith) hq1
  obtain ⟨-, -, -, d2⟩ := trig_encl (x := ξ₁ / 2) (A := xl / 2) (B := xu / 2)
    (by linarith) (by linarith) (by linarith) hxu2
  have hsn : sin (ξ₁ / 2) ≤ dM := d2.trans hdM
  have hdM0 : 0 < dM := lt_of_lt_of_le hsin hsn
  obtain ⟨Qa, hQa⟩ : ∃ Q : ℝ, Q = cos (χ - ξ₁ * xa / 2) * sin (ξ₁ * xa / 2) / sin (ξ₁ / 2) :=
    ⟨_, rfl⟩
  have hQaL : cm * sm / dM ≤ Qa := by
    rw [hQa]
    exact (prod_quot_encl (cM := cos (χ - ξ₁ * xa / 2)) (sM := sin (ξ₁ * xa / 2))
      (dm := sin (ξ₁ / 2)) (hcm.trans c1) le_rfl (hsm.trans s1) le_rfl le_rfl hsn hcm0 hsm0
      hsin).1
  have hQaL0 : 0 ≤ cm * sm / dM := div_nonneg (mul_nonneg hcm0 hsm0) hdM0.le
  -- the change over the cell
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = χ - ξ₁ * (x + xa) / 2 := ⟨_, rfl⟩
  have mx1 : ξ₁ * (x + xa) / 2 ≤ xu * (xa + xb) / 2 := by
    have : ξ₁ * (x + xa) ≤ xu * (xa + xb) := mul_le_mul hξ2 (by linarith) (by linarith) hxu0
    linarith
  have mx2 : xl * xa ≤ ξ₁ * (x + xa) / 2 := by
    have : ξ₁ * xa ≤ ξ₁ * ((x + xa) / 2) := mul_le_mul_of_nonneg_left (by linarith) hξ.le
    linarith
  have hθabs : |θ| ≤ Bq := by
    rw [abs_le, hθ]; constructor <;> linarith
  have hcθ : cLo ≤ cos θ := by
    rw [← cos_abs θ]
    exact (hcLo.trans (cosL_le_cos hB0)).trans
      (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hθabs)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ξ₁ * δ / 2 := ⟨_, rfl⟩
  have hu0' : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ xu * (xb - xa) / 2 := by
    have : ξ₁ * δ ≤ xu * (xb - xa) := mul_le_mul hξ2 hδ1 hδ0 hxu0
    rw [hu]; linarith
  have hu2 : xl * δ / 2 ≤ u := by
    have := mul_le_mul_of_nonneg_right hξ1 hδ0
    rw [hu]; linarith
  have su : u * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) ≤ sin u := by
    rcases hu0'.eq_or_lt with h | h
    · rw [← h]; simp
    · have a := (sin_gt_sub_cube h).le
      have c : u ^ 2 ≤ (xu * (xb - xa) / 2) ^ 2 := pow_le_pow_left₀ hu0' hu1 2
      have m := mul_le_mul_of_nonneg_left c hu0'
      have e : u * u ^ 2 = u ^ 3 := by ring
      have h3 : 0 ≤ u ^ 3 := by positivity
      have e2 : u * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)
          = u - u * (xu * (xb - xa) / 2) ^ 2 / 4 := by ring
      rw [e2]
      linarith only [a, m, e, h3]
  have hκ0 : 0 ≤ 1 - (xu * (xb - xa) / 2) ^ 2 / 4 := by
    have h0 : 0 ≤ xu * (xb - xa) / 2 := by positivity
    have := pow_le_one₀ (n := 2) h0 hu0
    linarith
  have su2 : xl * δ / 2 * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) ≤ sin u :=
    (mul_le_mul_of_nonneg_right hu2 hκ0).trans su
  have hxlδ : 0 ≤ xl * δ / 2 * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) := by positivity
  obtain ⟨Qd, hQd⟩ : ∃ Q : ℝ, Q = cos θ * sin (ξ₁ * δ / 2) / sin (ξ₁ / 2) := ⟨_, rfl⟩
  have hQdL : cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ ≤ Qd := by
    have n1 : cLo * (xl * δ / 2 * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)) ≤ cos θ * sin u :=
      mul_le_mul hcθ su2 hxlδ (hcLo0.trans hcθ)
    have n0 : 0 ≤ cLo * (xl * δ / 2 * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)) :=
      mul_nonneg hcLo0 hxlδ
    rw [hQd, ← hu, show cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ
        = cLo * (xl * δ / 2 * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)) / dM by field_simp,
      div_le_div_iff₀ hdM0 hsin]
    have a := mul_le_mul_of_nonneg_right n1 hsin.le
    have e : 0 ≤ cos θ * sin u := n0.trans n1
    have f := mul_le_mul_of_nonneg_left hsn e
    exact a.trans f
  have hQdL0 : 0 ≤ cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ := by
    positivity
  have r1 : ρl * (cm * sm / dM) ≤ ρ * Qa := mul_le_mul hρ1 hQaL hQaL0 hρ0
  have r2 : ρl * (cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ) ≤ ρ * Qd :=
    mul_le_mul hρ1 hQdL hQdL0 hρ0
  rw [← hθ, ← hQa, ← hQd] at hw
  have hwL : H0 - p * xa - p * δ + p * (ρl * (cm * sm / dM))
      + p * (ρl * (cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ))
      ≤ cutWv k b kp ξ₁ ζ₁ β σ x := by
    rw [hw]
    have := mul_le_mul_of_nonneg_left r1 hp.le
    have := mul_le_mul_of_nonneg_left r2 hp.le
    linarith
  -- assembly
  have a1 := le_mul_div_of_le (p := p)
    (Y := 1.0239 * (0.1003 + 0.02385 * βu)) hpl hp1 (by positivity)
  have a1b := mul_div_le_self_of_le (p := p) (X := 0.9767 * βl * (1 - eaU))
    (lt_of_lt_of_le hp hp2) hp2 (mul_nonneg (by positivity) (by linarith))
  have a2 := mul_div_le_self_of_le (p := p) (X := 0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)))
    (lt_of_lt_of_le hp hp2) hp2 (by positivity)
  have a2δ := mul_le_mul_of_nonneg_right a2 hδ0
  have pf := mul_le_mul_of_nonneg_left hfa hp.le
  have pm := mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le hδ0)
  have pm2 := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hp.le hm0)
  have pe := mul_le_mul_of_nonneg_left hε hp.le
  have e1 : p * (1.0239 * (0.1003 + 0.02385 * βu) / pl - 0.9767 * βl * (1 - eaU) / pu
        + (xa - ρl * (cm * sm / dM)))
      = p * (1.0239 * (0.1003 + 0.02385 * βu) / pl) - p * (0.9767 * βl * (1 - eaU) / pu)
        + p * xa - p * (ρl * (cm * sm / dM)) := by ring
  have e2 : p * δ * (1 - ρl * cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4)
        - 0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)) / pu)
      = p * δ - p * (ρl * (cLo * (xl / (2 * dM)) * (1 - (xu * (xb - xa) / 2) ^ 2 / 4) * δ))
        - p * (0.9767 * βl ^ 2 * ea * (1 - βu * (xb - xa)) / pu) * δ := by ring
  have e3 : p * (fa + m * (xb - xa)) = p * fa + p * m * (xb - xa) := by ring
  have e4 : p * δ * m = p * m * δ := by ring
  have e5 : p * εU = εU * p := by ring
  linarith

end LatticeFracture

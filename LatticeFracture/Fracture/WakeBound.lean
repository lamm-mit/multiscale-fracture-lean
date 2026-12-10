/-
# One-sided bounds of the wake strain from the window strain

Behind the switch bond `a` the strain obeys `b e = C + tent G` (`AffSol.strain_tent_m`), where
the bond force `G` is `k₁ e + q` on softened bonds (`s < a`) and is bounded by a number `P` on
the window `(a, a + 1)`.  The tent kernel centred at `η ≤ a` puts at most half of its weight on
the window, so

* `tent_ge_split`, `tent_le_split`: `tent G η` lies between `A ∓ max(±(A - P), 0) / 2` if
  `G ≥ A` (`≤ A`) left of `a` and `G ≥ P` (`≤ P`) on the window;
* `wake_upper`, `wake_lower`: the supremum (infimum) of the wake strain is at most (at least)
  the larger (smaller) of `(C + q) / (b - k₁)` and `(C + q/2 + P/2) / (b - k₁/2)`: a
  contraction with factor `k₁ / b < 1` for a crack faster than the soft sound speed;
* `AffSol.wake_strain_le`, `AffSol.wake_strain_ge`: the same for the constructed solution.
-/
import LatticeFracture.Fracture.StrainTent

namespace LatticeFracture

open Set MeasureTheory Filter Topology

theorem tent_neg (G : ℝ → ℝ) (η : ℝ) : tent (fun s => -G s) η = -tent G η := by
  simp [tent, intervalIntegral.integral_neg]

/-- Lower bound of a tent average centred left of `a`: at most half of the weight is right
of `a`. -/
theorem tent_ge_split {G : ℝ → ℝ} {a A P η : ℝ}
    (hG : ∀ u v : ℝ, IntervalIntegrable G volume u v) (hη : η ≤ a)
    (h1 : ∀ s, s < a → A ≤ G s) (h2 : ∀ s, a < s → s < a + 1 → P ≤ G s) :
    A - max (A - P) 0 / 2 ≤ tent G η := by
  set c : ℝ := max (A - P) 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcA : A - P ≤ c := le_max_left _ _
  have hcell : ∀ x ∈ Icc η (η + 1), A - c * (x - η) ≤ ∫ s in (x - 1)..x, G s := by
    intro x hx
    have hxη : 0 ≤ c * (x - η) := mul_nonneg hc0 (by linarith [hx.1])
    by_cases hxa : x ≤ a
    · have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := x - 1) (b := x)
        (f := fun _ => A) (g := G) (by linarith) (intervalIntegrable_const) (hG _ _)
        (fun s hs => h1 s (by linarith [hs.2]))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have hxa' : a < x := not_le.mp hxa
      have i1 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := x - 1) (b := a)
        (f := fun _ => A) (g := G) (by linarith [hx.2]) (intervalIntegrable_const) (hG _ _)
        (fun s hs => h1 s hs.2)
      have i2 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := a) (b := x)
        (f := fun _ => P) (g := G) hxa'.le (intervalIntegrable_const) (hG _ _)
        (fun s hs => h2 s hs.1 (by linarith [hs.2, hx.2]))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
      have e := intervalIntegral.integral_add_adjacent_intervals (hG (x - 1) a) (hG a x)
      have hxa0 : 0 ≤ x - a := by linarith
      have : (A - P) * (x - a) ≤ c * (x - η) :=
        (mul_le_mul_of_nonneg_right hcA hxa0).trans
          (mul_le_mul_of_nonneg_left (by linarith) hc0)
      nlinarith
  have hcont : Continuous fun x : ℝ => ∫ s in (x - 1)..x, G s := by
    have hF : Continuous fun x : ℝ => ∫ s in (0 : ℝ)..x, G s :=
      intervalIntegral.continuous_primitive hG 0
    have e : (fun x : ℝ => ∫ s in (x - 1)..x, G s)
        = fun x : ℝ => (∫ s in (0 : ℝ)..x, G s) - ∫ s in (0 : ℝ)..(x - 1), G s := by
      funext x
      rw [intervalIntegral.integral_interval_sub_left (hG 0 x) (hG 0 (x - 1))]
    rw [e]
    exact hF.sub (hF.comp (continuous_id.sub continuous_const))
  have hlow : Continuous fun x : ℝ => A - c * (x - η) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) (a := η) (b := η + 1)
    (by linarith) (hlow.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hcell
  have hprim : ∀ x ∈ uIcc η (η + 1),
      HasDerivAt (fun x : ℝ => A * x - c * ((x - η) ^ 2 / 2)) (A - c * (x - η)) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_mul A).sub
      (((((hasDerivAt_id x).sub_const η).pow 2).div_const 2).const_mul c)
    convert h using 1
    · funext y; simp
    · simp only [id]; norm_num
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hlow.intervalIntegrable (μ := volume) η (η + 1))
  rw [hval] at hm
  unfold tent
  nlinarith

/-- Upper bound of a tent average centred left of `a`. -/
theorem tent_le_split {G : ℝ → ℝ} {a A P η : ℝ}
    (hG : ∀ u v : ℝ, IntervalIntegrable G volume u v) (hη : η ≤ a)
    (h1 : ∀ s, s < a → G s ≤ A) (h2 : ∀ s, a < s → s < a + 1 → G s ≤ P) :
    tent G η ≤ A + max (P - A) 0 / 2 := by
  have := tent_ge_split (G := fun s => -G s) (A := -A) (P := -P) (fun u v => (hG u v).neg) hη
    (fun s hs => neg_le_neg (h1 s hs)) (fun s hs hs' => neg_le_neg (h2 s hs hs'))
  rw [tent_neg] at this
  have e : -A - -P = P - A := by ring
  rw [e] at this
  linarith

/-- **Upper bound of the wake strain** from an upper bound `P` of the force on the window. -/
theorem wake_upper {g G : ℝ → ℝ} {a b k₁ q C P B : ℝ} (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hG : ∀ u v : ℝ, IntervalIntegrable G volume u v)
    (heq : ∀ η, η ≤ a → b * g η = C + tent G η) (hB : ∀ η, η ≤ a → g η ≤ B)
    (hsoft : ∀ s, s < a → G s ≤ k₁ * g s + q) (hwin : ∀ s, a < s → s < a + 1 → G s ≤ P) :
    ∀ η, η ≤ a → g η ≤ max ((C + q) / (b - k₁)) ((C + q / 2 + P / 2) / (b - k₁ / 2)) := by
  set S : Set ℝ := g '' Iic a with hS
  set D : ℝ := sSup S with hD
  have hbdd : BddAbove S := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  have le_D : ∀ η, η ≤ a → g η ≤ D := fun η hη => le_csSup hbdd (mem_image_of_mem _ hη)
  have hne : S.Nonempty := ⟨g a, mem_image_of_mem _ (mem_Iic.mpr le_rfl)⟩
  have hb0 : 0 < b := lt_of_le_of_lt hk hb
  have step : ∀ η, η ≤ a → b * g η ≤ C + (k₁ * D + q + max (P - (k₁ * D + q)) 0 / 2) := by
    intro η hη
    have := tent_le_split (A := k₁ * D + q) (P := P) hG hη
      (fun s hs => (hsoft s hs).trans (by
        have := mul_le_mul_of_nonneg_left (le_D s hs.le) hk
        linarith)) hwin
    rw [heq η hη]; linarith
  have hDle : b * D ≤ C + (k₁ * D + q + max (P - (k₁ * D + q)) 0 / 2) := by
    have : D ≤ (C + (k₁ * D + q + max (P - (k₁ * D + q)) 0 / 2)) / b := by
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀ hb0]
      linarith [step x hx]
    rw [le_div_iff₀ hb0] at this
    linarith
  intro η hη
  refine (le_D η hη).trans ?_
  have hb1 : 0 < b - k₁ := by linarith
  have hb2 : 0 < b - k₁ / 2 := by linarith
  rcases le_total (P - (k₁ * D + q)) 0 with hc | hc
  · rw [max_eq_right hc] at hDle
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ hb1]; nlinarith
  · rw [max_eq_left hc] at hDle
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hb2]; nlinarith

/-- **Lower bound of the wake strain** from a lower bound `P` of the force on the window. -/
theorem wake_lower {g G : ℝ → ℝ} {a b k₁ q C P B : ℝ} (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hG : ∀ u v : ℝ, IntervalIntegrable G volume u v)
    (heq : ∀ η, η ≤ a → b * g η = C + tent G η) (hB : ∀ η, η ≤ a → B ≤ g η)
    (hsoft : ∀ s, s < a → k₁ * g s + q ≤ G s) (hwin : ∀ s, a < s → s < a + 1 → P ≤ G s) :
    ∀ η, η ≤ a → min ((C + q) / (b - k₁)) ((C + q / 2 + P / 2) / (b - k₁ / 2)) ≤ g η := by
  intro η hη
  have := wake_upper (g := fun s => -g s) (G := fun s => -G s) (q := -q) (C := -C) (P := -P)
    (B := -B) hk hb (fun u v => (hG u v).neg)
    (fun x hx => by rw [tent_neg]; linarith [heq x hx]) (fun x hx => neg_le_neg (hB x hx))
    (fun s hs => by linarith [hsoft s hs]) (fun s hs hs' => neg_le_neg (hwin s hs hs')) η hη
  have e1 : (-C + -q) / (b - k₁) = -((C + q) / (b - k₁)) := by ring
  have e2 : (-C + -q / 2 + -P / 2) / (b - k₁ / 2) = -((C + q / 2 + P / 2) / (b - k₁ / 2)) := by
    ring
  rw [e1, e2, max_neg_neg] at this
  linarith

/-- A continuous function with a limit at `-∞` is bounded on a left half-line. -/
theorem bounded_Iic_of_tendsto {f : ℝ → ℝ} {l : ℝ} (hf : Continuous f)
    (hl : Tendsto f atBot (𝓝 l)) (a : ℝ) : ∃ B : ℝ, ∀ η, η ≤ a → |f η| ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hl) 1 one_pos)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (min N a) a)
    hf.continuousOn
  refine ⟨max B₁ (|l| + 1), fun η hη => ?_⟩
  by_cases h : η ≤ N
  · have := hN η h
    rw [Real.dist_eq] at this
    have h2 : |f η| ≤ |l| + 1 := by
      have := abs_sub_abs_le_abs_sub (f η) l
      linarith
    exact h2.trans (le_max_right _ _)
  · have := hB₁ η ⟨by linarith [min_le_left N a, not_le.mp h], hη⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem AffSol.strain_bounded (h : AffSol k k₁ kp b ηs d ε E U U1) (a : ℝ) :
    ∃ B : ℝ, ∀ η, η ≤ a → |U (η + 1) - U η| ≤ B := by
  have hc := h.cont
  exact bounded_Iic_of_tendsto (f := fun η => U (η + 1) - U η) (by fun_prop) h.bote a

/-- **Upper bound of the wake strain of the constructed solution**: `P` bounds the force
`k e` of the bonds on the window `(ηs, ηs + 1)` from above, `m = ∫₀^∞ U`. -/
theorem AffSol.wake_strain_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hηs : ηs ≤ -1) {m P : ℝ}
    (hm : Tendsto (fun x => ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 m))
    (hwin : ∀ s, ηs < s → s < ηs + 1 → k * (U (s + 1) - U s) ≤ P) {η : ℝ} (hη : η ≤ ηs) :
    U (η + 1) - U η ≤ max ((kp * m + (k - k₁) * d) / (b - k₁))
      ((kp * m + (k - k₁) * d / 2 + P / 2) / (b - k₁ / 2)) := by
  obtain ⟨B, hB⟩ := h.strain_bounded ηs
  have hb0 : b ≠ 0 := by linarith
  refine wake_upper (g := fun η => U (η + 1) - U η) (G := affBond k k₁ ηs d U) (B := B) hk hb
    h.affBond_integrable (fun x hx => ?_) (fun x hx => (le_abs_self _).trans (hB x hx))
    (fun s hs => ?_) (fun s hs hs' => ?_) η hη
  · have := h.strain_tent_m hb0 hm (η := x) (by linarith)
    linarith
  · unfold affBond
    rw [if_neg (by simp only [mem_Ici, not_le]; exact hs)]
    linarith
  · unfold affBond
    rw [if_pos (by simp only [mem_Ici]; exact hs.le)]
    have := hwin s hs hs'
    linarith

/-- **Lower bound of the wake strain of the constructed solution.** -/
theorem AffSol.wake_strain_ge (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hηs : ηs ≤ -1) {m P : ℝ}
    (hm : Tendsto (fun x => ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 m))
    (hwin : ∀ s, ηs < s → s < ηs + 1 → P ≤ k * (U (s + 1) - U s)) {η : ℝ} (hη : η ≤ ηs) :
    min ((kp * m + (k - k₁) * d) / (b - k₁))
      ((kp * m + (k - k₁) * d / 2 + P / 2) / (b - k₁ / 2)) ≤ U (η + 1) - U η := by
  obtain ⟨B, hB⟩ := h.strain_bounded ηs
  have hb0 : b ≠ 0 := by linarith
  refine wake_lower (g := fun η => U (η + 1) - U η) (G := affBond k k₁ ηs d U) (B := -B) hk hb
    h.affBond_integrable (fun x hx => ?_) (fun x hx => (neg_le_of_abs_le (hB x hx)))
    (fun s hs => ?_) (fun s hs hs' => ?_) η hη
  · have := h.strain_tent_m hb0 hm (η := x) (by linarith)
    linarith
  · unfold affBond
    rw [if_neg (by simp only [mem_Ici, not_le]; exact hs)]
    linarith
  · unfold affBond
    rw [if_pos (by simp only [mem_Ici]; exact hs.le)]
    have := hwin s hs hs'
    linarith

end LatticeFracture

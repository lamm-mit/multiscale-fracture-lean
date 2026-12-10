/-
# The strain of the switch bond and the tip multiple, with a weighted rest

The exact relations `AffSol.crossing_strain_cubic` and `AffSol.window_single_cubic` turned into
two-sided bounds: the wake strain one spacing behind the window lies in `[d + glo, d + ghi]`,
and the difference `D = U - c H` right of the window is bounded by a weight `wt`
(`|D(s)| ≤ wt(s)` for `s ≥ ηs + 1`; in the application `wt` is a decaying exponential plus a
constant).  All coefficients are integrals of explicit functions over the window and over the
support of the cubic test function.
-/
import LatticeFracture.Fracture.BoundSystem

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Weighted size of the remainder right of the window for a cubic test function. -/
noncomputable def greenW (k kp b p q : ℝ) (ψ ψ2 wt : ℝ → ℝ) : ℝ :=
  (k - b) * (∫ s in p..q, |ψ2 s| * wt s) + k * (∫ s in p..(p + 1), |ψ (s - 1)| * wt s)
    + k * (∫ s in (q - 1)..q, |ψ (s + 1)| * wt s)
    + k * (∫ s in q..(q + 1), |ψ (s - 1)| * wt s) + kp * ∫ s in p..q, |ψ s| * wt s

theorem AffSol.greenRem_le_greenW {k k₁ kp b ηs d ε L α β c : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hkb : b ≤ k) (hkp : 0 ≤ kp)
    (hL : 1 ≤ L) {H : ℝ → ℝ} (hcH : Continuous H) {wt : ℝ → ℝ} (hwt : Continuous wt)
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s) :
    |greenRem k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β (ηs + 1)) (cubT2 L α β (ηs + 1))
        (fun y => U y - c * H y)|
      ≤ greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β (ηs + 1)) (cubT2 L α β (ηs + 1)) wt := by
  have hcU := h.cont
  have := greenRem_cubic_abs_le (k := k) (kp := kp) (b := b) (p := ηs + 1) (q := ηs + 1 + L)
    (δ := 1) (ψ := cubT L α β (ηs + 1)) (ψ2 := cubT2 L α β (ηs + 1))
    (D := fun y => U y - c * H y) (wt := wt) cubT_continuous cubT2_continuous (by fun_prop) hwt
    (cubT_second_diff (by linarith)) hk hkb hkp (by linarith)
    (fun s hs _ => by simpa using hD s hs)
  unfold greenW
  linarith

theorem AffSol.crossing_bounds {k k₁ kp b ηs d ε ω L α β : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b ≤ k)
    (hkp : 0 ≤ kp) (hω0 : 0 < ω) (hωπ : ω ≤ π) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {wt : ℝ → ℝ} (hwt : Continuous wt) {glo ghi : ℝ}
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → glo ≤ U t - U (t - 1) - d ∧ U t - U (t - 1) - d ≤ ghi)
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hvpos : ∀ t, ηs ≤ t → t ≤ ηs + 1 → 0 ≤ compV k b ω ηs (cubT L α β (ηs + 1))
      (cubT1 L α β (ηs + 1)) (cubT2 L α β (ηs + 1)) (cubT3 L β) t)
    (hN : 0 ≤ b * α - k * compV k b ω ηs (cubT L α β (ηs + 1))
      (cubT1 L α β (ηs + 1)) (cubT2 L α β (ηs + 1)) (cubT3 L β) (ηs + 1)) :
    let ψ := cubT L α β (ηs + 1)
    let ψ1 := cubT1 L α β (ηs + 1)
    let ψ2 := cubT2 L α β (ηs + 1)
    let v := compV k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let v1 := compV1 k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let N := b * α - k * v (ηs + 1)
    let Γ := b * N * ω * (1 - cos ω) - b * (k * v1 (ηs + 1) - b * (β - 2 * α / L)) * sin ω
    let Jv := ∫ t in ηs..(ηs + 1), v t * (H t - H (t - 1))
    let Mv := ∫ t in ηs..(ηs + 1), v t
    let Wv := ∫ t in ηs..(ηs + 1), v t * wt (t + 1)
    let Js := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * (H t - H (t - 1))
    let Ms := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs))
    let Ws := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * wt (t + 1)
    let GR := greenW k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 wt
    b * N * ω * (c * (H (ηs + 1) - H ηs) - d) - |Γ| * wt (ηs + 1)
        - k * sin ω * (k * c * Jv - k * d * Mv - k₁ * glo * Mv + k * Wv) - b * sin ω * GR
        - N * (k * c * Js - k * d * Ms - k₁ * glo * Ms + k * Ws)
      ≤ b * N * ω * (U (ηs + 1) - U ηs - d)
    ∧ b * N * ω * (U (ηs + 1) - U ηs - d)
      ≤ b * N * ω * (c * (H (ηs + 1) - H ηs) - d) + |Γ| * wt (ηs + 1)
        - k * sin ω * (k * c * Jv - k * d * Mv - k₁ * ghi * Mv - k * Wv) + b * sin ω * GR
        - N * (k * c * Js - k * d * Ms - k₁ * ghi * Ms - k * Ws) := by
  intro ψ ψ1 ψ2 v v1 N Γ Jv Mv Wv Js Ms Ws GR
  have hcU := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  have hb : 0 < b := by
    have : 0 < ω ^ 2 * b := by rw [hω]; exact hk
    by_contra hneg
    have h1 : b ≤ 0 := not_lt.mp hneg
    nlinarith [sq_nonneg ω]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (compV_hasDerivAt hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt t).continuousAt
  have hsinω : 0 ≤ sin ω := sin_nonneg_of_nonneg_of_le_pi hω0.le hωπ
  have hsc : Continuous fun t : ℝ => sin (ω * (t - ηs)) := by fun_prop
  have hspos : ∀ t, ηs ≤ t → t ≤ ηs + 1 → 0 ≤ sin (ω * (t - ηs)) := fun t h1 h2 =>
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω0.le (by linarith))
      ((mul_le_of_le_one_right hω0.le (by linarith)).trans hωπ)
  have hwt' : Continuous fun t => wt (t + 1) := by fun_prop
  have hahead : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U (t + 1) - c * H (t + 1)| ≤ 1 * wt (t + 1) :=
    fun t h1 _ => by simpa using hD (t + 1) (by linarith)
  have key : b * N * ω * (U (ηs + 1) - U ηs - d)
      = b * N * ω * (c * (H (ηs + 1) - H ηs) - d)
        + (U (ηs + 1) - c * H (ηs + 1)) * Γ
        - k * sin ω * (∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t)
        + b * sin ω * greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 (fun y => U y - c * H y)
        - N * ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * winDrive k k₁ d c U H t :=
    h.crossing_strain_cubic (L := L) (α := α) (β := β) hk.ne' hω0.ne' hω hηs (by linarith)
      (c := c) hH hH1 hEH hH2
  have Bv := winDrive_integral_bounds (k := k) (k₁ := k₁) (d := d) (c := c) hcU hcH hk.le hk₁
    (s₀ := ηs) (p := ηs + 1) (by linarith) hvc hwt' hvpos hwake (δ := 1) hahead
  have Bs := winDrive_integral_bounds (k := k) (k₁ := k₁) (d := d) (c := c) hcU hcH hk.le hk₁
    (s₀ := ηs) (p := ηs + 1) (by linarith) hsc hwt' hspos hwake (δ := 1) hahead
  have hG := h.greenRem_le_greenW (L := L) (α := α) (β := β) (c := c) hk.le hkb hkp hL hcH hwt hD
  have hA := hD (ηs + 1) le_rfl
  have hAΓ : |(U (ηs + 1) - c * H (ηs + 1)) * Γ| ≤ |Γ| * wt (ηs + 1) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  obtain ⟨Iv, hIv⟩ : ∃ Iv : ℝ, Iv = ∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t := ⟨_, rfl⟩
  obtain ⟨Is, hIs⟩ : ∃ Is : ℝ,
      Is = ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * winDrive k k₁ d c U H t := ⟨_, rfl⟩
  obtain ⟨gR, hgR⟩ : ∃ gR : ℝ, gR = greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2
      (fun y => U y - c * H y) := ⟨_, rfl⟩
  rw [← hIv] at Bv key
  rw [← hIs] at Bs key
  rw [← hgR] at key
  have hG' : |gR| ≤ GR := by rw [hgR]; exact hG
  rw [abs_le] at hAΓ hG'
  have hks : 0 ≤ k * sin ω := mul_nonneg hk.le hsinω
  have hbs : 0 ≤ b * sin ω := mul_nonneg hb.le hsinω
  have v1' := mul_le_mul_of_nonneg_left Bv.1 hks
  have v2' := mul_le_mul_of_nonneg_left Bv.2 hks
  have s1' := mul_le_mul_of_nonneg_left Bs.1 hN
  have s2' := mul_le_mul_of_nonneg_left Bs.2 hN
  have g1' := mul_le_mul_of_nonneg_left hG'.1 hbs
  have g2' := mul_le_mul_of_nonneg_left hG'.2 hbs
  simp only [mul_one] at v1' v2' s1' s2'
  constructor <;> linarith [hAΓ.1, hAΓ.2]

/-- **The tip multiple with a weighted rest** (matched cubic test function). -/
theorem AffSol.multiple_bounds_wt {k k₁ kp b ηs d ε ω L α β : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b ≤ k)
    (hkp : 0 ≤ kp) (hω0 : 0 < ω) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {wt : ℝ → ℝ} (hwt : Continuous wt) {glo ghi : ℝ}
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → glo ≤ U t - U (t - 1) - d ∧ U t - U (t - 1) - d ≤ ghi)
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hvpos : ∀ t, ηs ≤ t → t ≤ ηs + 1 → 0 ≤ compV k b ω ηs (cubT L α β (ηs + 1))
      (cubT1 L α β (ηs + 1)) (cubT2 L α β (ηs + 1)) (cubT3 L β) t)
    (hmatch : k * compV k b ω ηs (cubT L α β (ηs + 1)) (cubT1 L α β (ηs + 1))
        (cubT2 L α β (ηs + 1)) (cubT3 L β) (ηs + 1) = b * α) :
    let ψ := cubT L α β (ηs + 1)
    let ψ1 := cubT1 L α β (ηs + 1)
    let ψ2 := cubT2 L α β (ηs + 1)
    let v := compV k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let v1 := compV1 k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let Γ := b * (β - 2 * α / L) - k * v1 (ηs + 1)
    let Jv := ∫ t in ηs..(ηs + 1), v t * (H t - H (t - 1))
    let Mv := ∫ t in ηs..(ηs + 1), v t
    let Wv := ∫ t in ηs..(ηs + 1), v t * wt (t + 1)
    let GR := greenW k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 wt
    k * (k * c * Jv - k * d * Mv - k₁ * ghi * Mv - k * Wv) ≤ b * (|Γ| * wt (ηs + 1)) + b * GR
    ∧ -(b * (|Γ| * wt (ηs + 1)) + b * GR)
      ≤ k * (k * c * Jv - k * d * Mv - k₁ * glo * Mv + k * Wv) := by
  intro ψ ψ1 ψ2 v v1 Γ Jv Mv Wv GR
  have hcU := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  have hb : 0 < b := by
    have : 0 < ω ^ 2 * b := by rw [hω]; exact hk
    by_contra hneg
    have h1 : b ≤ 0 := not_lt.mp hneg
    nlinarith [sq_nonneg ω]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (compV_hasDerivAt hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt t).continuousAt
  have hwt' : Continuous fun t => wt (t + 1) := by fun_prop
  have hahead : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U (t + 1) - c * H (t + 1)| ≤ 1 * wt (t + 1) :=
    fun t h1 _ => by simpa using hD (t + 1) (by linarith)
  have key : k * ∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s
      = b * (U (ηs + 1) - c * H (ηs + 1)) * Γ
        + b * greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 (fun y => U y - c * H y) :=
    h.window_single_cubic (L := L) (α := α) (β := β) hk.ne' hω0.ne' hω hηs (by linarith)
      (c := c) hH hH1 hEH hH2 hmatch
  have Bv := winDrive_integral_bounds (k := k) (k₁ := k₁) (d := d) (c := c) hcU hcH hk.le hk₁
    (s₀ := ηs) (p := ηs + 1) (by linarith) hvc hwt' hvpos hwake (δ := 1) hahead
  have hG := h.greenRem_le_greenW (L := L) (α := α) (β := β) (c := c) hk.le hkb hkp hL hcH hwt hD
  have hA := hD (ηs + 1) le_rfl
  have hAΓ : |(U (ηs + 1) - c * H (ηs + 1)) * Γ| ≤ |Γ| * wt (ηs + 1) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  obtain ⟨Iv, hIv⟩ : ∃ Iv : ℝ, Iv = ∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t := ⟨_, rfl⟩
  obtain ⟨gR, hgR⟩ : ∃ gR : ℝ, gR = greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2
      (fun y => U y - c * H y) := ⟨_, rfl⟩
  rw [← hIv] at Bv key
  rw [← hgR] at key
  have hG' : |gR| ≤ GR := by rw [hgR]; exact hG
  rw [abs_le] at hAΓ hG'
  have v1' := mul_le_mul_of_nonneg_left Bv.1 hk.le
  have v2' := mul_le_mul_of_nonneg_left Bv.2 hk.le
  have a1 := mul_le_mul_of_nonneg_left hAΓ.1 hb.le
  have a2 := mul_le_mul_of_nonneg_left hAΓ.2 hb.le
  have g1' := mul_le_mul_of_nonneg_left hG'.1 hb.le
  have g2' := mul_le_mul_of_nonneg_left hG'.2 hb.le
  simp only [mul_one] at v1' v2'
  have e : b * (U (ηs + 1) - c * H (ηs + 1)) * Γ = b * ((U (ηs + 1) - c * H (ηs + 1)) * Γ) := by
    ring
  rw [e] at key
  constructor <;> linarith

end LatticeFracture

/-
# The wavenumbers of the free and the bonded chain, and `R(v)` as an explicit function

For a crack speed between half the sound speed and the sound speed (`k/4 ≤ m w² < k`):

* the free chain has exactly one positive wavenumber `ξ₁` with phase velocity `w`,
  `m w² ξ² = 2k(1 - cos ξ)`;
* the bonded chain (`k_p > 0`) has exactly one, `ζ₁`, `k_p + 2k(1 - cos ζ) = m w² ζ²`;
* `ξ₁ < ζ₁` (`root_structure`).

So `latticeResistance = (k_p r²/2)(ζ₁/ξ₁)²` is a well-defined function of the atomistic
parameters and the speed, it exceeds the bond energy (`latticeResistance_gt`), and it is the
energy release of every steady crack solution (`lattice_resistance_explicit`).
-/
import LatticeFracture.WienerHopf.Resistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

namespace LatticeFracture

open Real Set

theorem one_sub_cos_eq (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have e : x = 2 * (x / 2) := by ring
  have h1 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    exact cos_two_mul _
  have h2 := sin_sq_add_cos_sq (x / 2)
  rw [h1]; linarith

/-- `u(x) = 2 sin(x/2) - α x`; its positive zero is the wavenumber of the free chain. -/
noncomputable def uu (α x : ℝ) : ℝ := 2 * sin (x / 2) - α * x

theorem uu_hasDerivAt (α x : ℝ) : HasDerivAt (uu α) (cos (x / 2) - α) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 := (h1.sin.const_mul 2).sub ((hasDerivAt_id x).const_mul α)
  exact h2.congr_deriv (by ring)

theorem uu_continuous (α : ℝ) : Continuous (uu α) :=
  continuous_iff_continuousAt.mpr fun x => (uu_hasDerivAt α x).continuousAt

/-- Zero and sign structure of `u` for `1/π < α < 1`. -/
theorem free_root_structure {α : ℝ} (h1 : 1 / π < α) (h2 : α < 1) :
    ∃ ξ, 0 < ξ ∧ uu α ξ = 0 ∧ cos (ξ / 2) < α ∧ ξ ≤ 2 * π ∧
      (∀ x, 0 < x → x < ξ → 0 < uu α x) ∧ (∀ x, ξ < x → uu α x < 0) := by
  have hπ := pi_pos
  have hα0 : 0 < α := lt_trans (by positivity) h1
  have hπα : 1 < π * α := by
    have := (div_lt_iff₀ hπ).mp h1
    linarith
  have ha0 : 0 < arccos α := arccos_pos.mpr h2
  have ha1 : arccos α ≤ π / 2 := arccos_le_pi_div_two.mpr hα0.le
  have hca : cos (arccos α) = α := cos_arccos (by linarith) h2.le
  set θ : ℝ := 2 * arccos α with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθπ : θ ≤ π := by rw [hθ]; linarith
  have hmono : StrictMonoOn (uu α) (Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) (uu_continuous α).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(uu_hasDerivAt α x).deriv]
    have : cos (arccos α) < cos (x / 2) :=
      strictAntiOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨ha0.le, by linarith⟩
        (by rw [hθ] at hx; linarith [hx.2])
    linarith
  have hanti : StrictAntiOn (uu α) (Icc θ (2 * π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ (2 * π)) (uu_continuous α).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(uu_hasDerivAt α x).deriv]
    have : cos (x / 2) < cos (arccos α) :=
      strictAntiOn_cos ⟨ha0.le, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [hθ] at hx; linarith [hx.1])
    linarith
  have hu0 : uu α 0 = 0 := by simp [uu]
  have huθ : 0 < uu α θ := by
    have := hmono ⟨le_rfl, hθ0.le⟩ ⟨hθ0.le, le_rfl⟩ hθ0
    rwa [hu0] at this
  have hu2π : uu α (2 * π) < 0 := by
    have e : uu α (2 * π) = -(2 * (π * α)) := by
      unfold uu
      rw [show 2 * π / 2 = π by ring, sin_pi]; ring
    rw [e]; linarith
  have hθ2 : θ ≤ 2 * π := by linarith
  obtain ⟨ξ, hξmem, hξ0⟩ := intermediate_value_Icc' hθ2 (uu_continuous α).continuousOn
    (show (0 : ℝ) ∈ Icc (uu α (2 * π)) (uu α θ) from ⟨hu2π.le, huθ.le⟩)
  have hθξ : θ < ξ := by
    rcases hξmem.1.eq_or_lt with h | h
    · rw [← h] at hξ0; linarith
    · exact h
  refine ⟨ξ, by linarith, hξ0, ?_, hξmem.2, ?_, ?_⟩
  · have : cos (ξ / 2) < cos (arccos α) :=
      strictAntiOn_cos ⟨ha0.le, by linarith⟩ ⟨by linarith, by linarith [hξmem.2]⟩
        (by rw [hθ] at hθξ; linarith)
    linarith
  · intro x hx0 hxξ
    rcases le_or_gt x θ with hle | hgt
    · have := hmono ⟨le_rfl, hθ0.le⟩ ⟨hx0.le, hle⟩ hx0
      rwa [hu0] at this
    · have := hanti ⟨hgt.le, by linarith [hξmem.2]⟩ hξmem hxξ
      rwa [hξ0] at this
  · intro x hxξ
    rcases le_or_gt x (2 * π) with hle | hgt
    · have := hanti hξmem ⟨by linarith, hle⟩ hxξ
      rwa [hξ0] at this
    · unfold uu
      have hs := sin_le_one (x / 2)
      have : 2 * (π * α) < α * x := by nlinarith
      linarith

/-- The bonded-chain function `k_p + 2k(1 - cos x) - k α² x²`. -/
noncomputable def Bc (k kp α x : ℝ) : ℝ := kp + 2 * k * (1 - cos x) - k * α ^ 2 * x ^ 2

theorem Bc_hasDerivAt (k kp α x : ℝ) :
    HasDerivAt (Bc k kp α) (2 * k * sin x - 2 * k * α ^ 2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - cos y) (sin x) x := by
    have := (hasDerivAt_cos x).const_sub 1
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have := hasDerivAt_pow 2 x
    simpa using this
  have h := ((h1.const_mul (2 * k)).const_add kp).sub (h2.const_mul (k * α ^ 2))
  exact h.congr_deriv (by ring)

theorem Bc_continuous (k kp α : ℝ) : Continuous (Bc k kp α) :=
  continuous_iff_continuousAt.mpr fun x => (Bc_hasDerivAt k kp α x).continuousAt

theorem Bc_eq_uu (k kp α x : ℝ) : Bc k kp α x = kp + k * (uu α x * (uu α x + 2 * (α * x))) := by
  unfold Bc uu
  rw [one_sub_cos_eq]; ring

/-- Zero and sign structure of the bonded-chain function for `1/2 ≤ α < 1`. -/
theorem bonded_root_structure' {k kp α ξ : ℝ} (hk : 0 < k) (hkp : 0 < kp) (h1 : 1 / 2 ≤ α)
    (hξ : 0 < ξ) (hξ0 : uu α ξ = 0) (hcos : cos (ξ / 2) < α)
    (hpos : ∀ x, 0 < x → x < ξ → 0 < uu α x) (hneg : ∀ x, ξ < x → uu α x < 0) :
    ∃ ζ, ξ < ζ ∧ Bc k kp α ζ = 0 ∧ (∀ z, 0 < z → Bc k kp α z = 0 → z = ζ) ∧
      (∀ x, 0 ≤ x → x < ζ → 0 < Bc k kp α x) ∧ (∀ x, ζ < x → Bc k kp α x < 0) ∧
      sin ζ < α ^ 2 * ζ := by
  have hπ := pi_pos
  have hπ3 := Real.pi_gt_three
  have hα0 : 0 < α := by linarith
  have hBξ : Bc k kp α ξ = kp := by rw [Bc_eq_uu, hξ0]; ring
  have hBpos : ∀ x, 0 < x → x ≤ ξ → 0 < Bc k kp α x := by
    intro x hx hxξ
    rcases hxξ.eq_or_lt with rfl | hlt
    · rw [hBξ]; exact hkp
    · have hu := hpos x hx hlt
      rw [Bc_eq_uu]
      have : 0 < α * x := mul_pos hα0 hx
      positivity
  have hsinAll : ∀ x, ξ < x → sin x < α ^ 2 * x := by
    intro x hxξ
    have hx0 : 0 < x := by linarith
    rcases lt_or_ge x π with hlt | hge
    · have e : sin x = 2 * sin (x / 2) * cos (x / 2) := by
        have := sin_two_mul (x / 2)
        rwa [show 2 * (x / 2) = x by ring] at this
      have hu := hneg x hxξ
      unfold uu at hu
      have hc0 : 0 < cos (x / 2) :=
        cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hc1 : cos (x / 2) < α := by
        have : cos (x / 2) < cos (ξ / 2) :=
          strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      have hαx : 0 < α * x := mul_pos hα0 hx0
      rw [e]
      calc 2 * sin (x / 2) * cos (x / 2) < α * x * cos (x / 2) :=
            mul_lt_mul_of_pos_right (by linarith) hc0
        _ < α * x * α := mul_lt_mul_of_pos_left hc1 hαx
        _ = α ^ 2 * x := by ring
    · have hα2 : 1 / 4 ≤ α ^ 2 := by nlinarith
      rcases le_or_gt x (2 * π) with hle | hgt
      · have h0 : 0 ≤ sin (x - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [sin_sub_pi] at h0
        have : 0 < α ^ 2 * x := by positivity
        linarith
      · have := sin_le_one x
        nlinarith
  have hanti : StrictAntiOn (Bc k kp α) (Ici ξ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici ξ) (Bc_continuous k kp α).continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    have hxξ : ξ < x := hx
    have hx0 : 0 < x := by linarith
    rw [(Bc_hasDerivAt k kp α x).deriv]
    have hsin := hsinAll x hxξ
    nlinarith
  -- existence
  set t : ℝ := (kp + 4 * k) / (k * α ^ 2) with ht
  have hkα : 0 < k * α ^ 2 := by positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  set X : ℝ := ξ + t + 1 with hX
  have hXξ : ξ ≤ X := by rw [hX]; linarith
  have hBX : Bc k kp α X < 0 := by
    have hX1 : t + 1 ≤ X := by rw [hX]; linarith
    have hXsq : t < X ^ 2 := by nlinarith
    have h4 : k * α ^ 2 * t = kp + 4 * k := by rw [ht]; field_simp
    have hc := neg_one_le_cos X
    unfold Bc
    nlinarith
  obtain ⟨ζ, hζmem, hζ0⟩ := intermediate_value_Icc' hXξ (Bc_continuous k kp α).continuousOn
    (show (0 : ℝ) ∈ Icc (Bc k kp α X) (Bc k kp α ξ) from ⟨hBX.le, by rw [hBξ]; exact hkp.le⟩)
  have hξζ : ξ < ζ := by
    rcases hζmem.1.eq_or_lt with h | h
    · rw [← h, hBξ] at hζ0; linarith
    · exact h
  refine ⟨ζ, hξζ, hζ0, fun z hz hz0 => ?_, fun x hx0 hxζ => ?_, fun x hxζ => ?_,
    hsinAll ζ hξζ⟩
  · have hzξ : ξ < z := by
      by_contra hcon
      have := hBpos z hz (not_lt.mp hcon)
      linarith
    exact hanti.injOn (mem_Ici.mpr hzξ.le) (mem_Ici.mpr hξζ.le) (by rw [hz0, hζ0])
  · rcases hx0.eq_or_lt with rfl | hx0'
    · unfold Bc; simp; exact hkp
    · rcases le_or_gt x ξ with hle | hgt
      · exact hBpos x hx0' hle
      · have := hanti (mem_Ici.mpr hgt.le) (mem_Ici.mpr hξζ.le) hxζ
        rwa [hζ0] at this
  · have := hanti (mem_Ici.mpr hξζ.le) (mem_Ici.mpr (hξζ.trans hxζ).le) hxζ
    rwa [hζ0] at this

/-- Zero structure of the bonded-chain function for `1/2 ≤ α < 1`. -/
theorem bonded_root_structure {k kp α ξ : ℝ} (hk : 0 < k) (hkp : 0 < kp) (h1 : 1 / 2 ≤ α)
    (hξ : 0 < ξ) (hξ0 : uu α ξ = 0) (hcos : cos (ξ / 2) < α)
    (hpos : ∀ x, 0 < x → x < ξ → 0 < uu α x) (hneg : ∀ x, ξ < x → uu α x < 0) :
    ∃ ζ, ξ < ζ ∧ Bc k kp α ζ = 0 ∧ ∀ z, 0 < z → Bc k kp α z = 0 → z = ζ := by
  obtain ⟨ζ, h2, h3, h4, -⟩ := bonded_root_structure' hk hkp h1 hξ hξ0 hcos hpos hneg
  exact ⟨ζ, h2, h3, h4⟩


section

variable {k m kp w : ℝ}

/-- **Root structure for `k/4 ≤ m w² < k`.** -/
theorem root_structure (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp) :
    ∃ ξ ζ : ℝ, 0 < ξ ∧ ξ < ζ ∧ m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - cos ξ) ∧
      kp + 2 * k * (1 - cos ζ) = m * w ^ 2 * ζ ^ 2 ∧
      (∀ x, 0 < x → m * w ^ 2 * x ^ 2 = 2 * k * (1 - cos x) → x = ξ) ∧
      (∀ z, 0 < z → kp + 2 * k * (1 - cos z) = m * w ^ 2 * z ^ 2 → z = ζ) := by
  have hπ := pi_pos
  have hπ3 := Real.pi_gt_three
  set α : ℝ := sqrt (m * w ^ 2 / k) with hα
  have hq0 : 0 ≤ m * w ^ 2 / k := div_nonneg (by linarith) hk.le
  have hα2 : α ^ 2 = m * w ^ 2 / k := sq_sqrt hq0
  have hkα : k * α ^ 2 = m * w ^ 2 := by rw [hα2]; field_simp
  have hα1 : 1 / 2 ≤ α := by
    rw [hα]
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hk]; linarith
  have hαlt : α < 1 := by
    rw [hα, sqrt_lt' one_pos, one_pow, div_lt_one hk]
    exact hhi
  have hα0 : 0 < α := by linarith
  have hπα : 1 / π < α := by
    have : 1 / π < 1 / 2 := by
      rw [div_lt_div_iff₀ hπ (by norm_num)]; linarith
    linarith
  obtain ⟨ξ, hξ, hξ0, hcos, hξ2π, hpos, hneg⟩ := free_root_structure hπα hαlt
  obtain ⟨ζ, hξζ, hζ0, hζuniq⟩ := bonded_root_structure hk hkp hα1 hξ hξ0 hcos hpos hneg
  -- translate
  have hfree : ∀ x, 2 * k * (1 - cos x) - m * w ^ 2 * x ^ 2
      = k * (uu α x * (uu α x + 2 * (α * x))) := by
    intro x
    have := Bc_eq_uu k 0 α x
    unfold Bc at this
    rw [hkα] at this
    linarith
  have hbond : ∀ x, kp + 2 * k * (1 - cos x) - m * w ^ 2 * x ^ 2 = Bc k kp α x := by
    intro x; unfold Bc; rw [hkα]
  have hv : ∀ x, 0 < x → 0 < uu α x + 2 * (α * x) := by
    intro x hx
    unfold uu
    rcases le_or_gt x (2 * π) with hle | hgt
    · have : 0 ≤ sin (x / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have : 0 < α * x := mul_pos hα0 hx
      linarith
    · have := neg_one_le_sin (x / 2)
      have : 2 < α * x := by nlinarith
      linarith
  refine ⟨ξ, ζ, hξ, hξζ, ?_, ?_, ?_, ?_⟩
  · have := hfree ξ
    rw [hξ0] at this
    linarith
  · have := hbond ζ
    rw [hζ0] at this
    linarith
  · intro x hx hroot
    have h0 : k * (uu α x * (uu α x + 2 * (α * x))) = 0 := by rw [← hfree x]; linarith
    have hu : uu α x = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · linarith [hv x hx]
    rcases lt_trichotomy x ξ with hlt | heq | hgt
    · linarith [hpos x hx hlt]
    · exact heq
    · linarith [hneg x hgt]
  · intro z hz hroot
    exact hζuniq z hz (by rw [← hbond z]; linarith)

/-- The wavenumber of the free chain whose phase velocity is the crack speed. -/
noncomputable def freeWavenumber (k m w : ℝ) : ℝ :=
  Classical.epsilon fun ξ : ℝ => 0 < ξ ∧ m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - cos ξ)

/-- The wavenumber of the bonded chain whose phase velocity is the crack speed. -/
noncomputable def bondedWavenumber (k m kp w : ℝ) : ℝ :=
  Classical.epsilon fun ζ : ℝ => 0 < ζ ∧ kp + 2 * k * (1 - cos ζ) = m * w ^ 2 * ζ ^ 2

/-- **The fracture resistance of the lattice** (energy per bond) as a function of the
atomistic parameters and the crack speed `w` (lattice spacings per unit time). -/
noncomputable def latticeResistance (k m kp w r : ℝ) : ℝ :=
  kp / 2 * r ^ 2 * (bondedWavenumber k m kp w / freeWavenumber k m w) ^ 2

theorem wavenumbers_spec (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp) :
    0 < freeWavenumber k m w ∧ freeWavenumber k m w < bondedWavenumber k m kp w ∧
      m * w ^ 2 * freeWavenumber k m w ^ 2 = 2 * k * (1 - cos (freeWavenumber k m w)) ∧
      kp + 2 * k * (1 - cos (bondedWavenumber k m kp w))
        = m * w ^ 2 * bondedWavenumber k m kp w ^ 2 ∧
      (∀ x, 0 < x → m * w ^ 2 * x ^ 2 = 2 * k * (1 - cos x) → x = freeWavenumber k m w) := by
  obtain ⟨ξ, ζ, hξ, hξζ, hfree, hbond, hfu, hbu⟩ := root_structure hk hlo hhi hkp
  have s1 := Classical.epsilon_spec
    (p := fun ξ : ℝ => 0 < ξ ∧ m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - cos ξ)) ⟨ξ, hξ, hfree⟩
  have s2 := Classical.epsilon_spec
    (p := fun ζ : ℝ => 0 < ζ ∧ kp + 2 * k * (1 - cos ζ) = m * w ^ 2 * ζ ^ 2)
    ⟨ζ, by linarith, hbond⟩
  have e1 : freeWavenumber k m w = ξ := hfu _ s1.1 s1.2
  have e2 : bondedWavenumber k m kp w = ζ := hbu _ s2.1 s2.2
  refine ⟨s1.1, by rw [e1, e2]; exact hξζ, s1.2, s2.2, fun x hx hr => ?_⟩
  rw [e1]; exact hfu x hx hr

/-- **`R(v) > Γ`**: for speeds between `c/2` and `c` the lattice resistance exceeds the
energy of the snapped bond. -/
theorem latticeResistance_gt {r : ℝ} (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hkp : 0 < kp) (hr : r ≠ 0) :
    kp / 2 * r ^ 2 < latticeResistance k m kp w r := by
  obtain ⟨h0, hlt, -, -, -⟩ := wavenumbers_spec hk hlo hhi hkp
  unfold latticeResistance
  have h1 : 1 < bondedWavenumber k m kp w / freeWavenumber k m w := (one_lt_div h0).mpr hlt
  have h2 : 1 < (bondedWavenumber k m kp w / freeWavenumber k m w) ^ 2 := by nlinarith
  have h3 : 0 < kp / 2 * r ^ 2 := by positivity
  nlinarith

/-- **Exact lattice resistance, explicit form.**  For a crack speed between half the sound
speed and the sound speed, every steady crack solution of the lattice has energy release
per bond equal to `latticeResistance`. -/
theorem lattice_resistance_explicit {r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ} (hk : 0 < k)
    (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k) (hkp : 0 < kp)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    (k - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k m kp w r := by
  obtain ⟨h0, hlt, hfree, hbond, huniq⟩ := wavenumbers_spec hk hlo hhi hkp
  have habs : |ξ₁| = freeWavenumber k m w := by
    apply huniq _ (abs_pos.mpr h.ξ₁_ne)
    rw [sq_abs, cos_abs]
    exact h.disp
  have hr := h.resistance_ratio (ζ₁ := bondedWavenumber k m kp w) hkp.ne' (by linarith)
  unfold latticeResistance
  rw [hr, ← habs, div_pow, div_pow, sq_abs]

end

end LatticeFracture

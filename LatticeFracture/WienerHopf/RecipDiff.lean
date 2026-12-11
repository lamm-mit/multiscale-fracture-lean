/-
# Divided differences of `Ψ = 1/Φ` through the node values of `Φ`

`Ψ[s, c, q] = Φ[q,c] Φ[c,s] / (Φ(s) Φ(c) Φ(q)) - Φ[q,c,s] / (Φ(s) Φ(q))`: the second divided
difference of the reciprocal only needs the values of `Φ` at the three nodes (not the minimum of
`Φ` over their hull), which gives much sharper bounds of `T = Ψ[s, ζ₁², -β²]` and of `T'` when the
two fixed nodes are near `0` and `s` is large.
-/
import LatticeFracture.WienerHopf.SoftGen

namespace LatticeFracture

open Set Real

/-- `Φ[x, y]`. -/
noncomputable def PhD1 (k a x y : ℝ) : ℝ := slopeInt 0 (Phi1 k a) x y
/-- `d/dy Φ[x, y]`. -/
noncomputable def PhD1' (k a x y : ℝ) : ℝ := slopeInt 1 (Phi2 k a) x y
/-- `d²/dy² Φ[x, y]`. -/
noncomputable def PhD1'' (k a x y : ℝ) : ℝ := slopeInt 2 (Phi3 k a) x y
/-- `Φ[q, c, s]`. -/
noncomputable def PhD2 (k a q c s : ℝ) : ℝ := slopeInt 0 (PhD1' k a q) c s
/-- `d/ds Φ[q, c, s]`. -/
noncomputable def PhD2' (k a q c s : ℝ) : ℝ := slopeInt 1 (PhD1'' k a q) c s

section basic

variable (k a : ℝ)

theorem PhD1_mul (x y : ℝ) : PhD1 k a x y * (y - x) = Phi0 k a y - Phi0 k a x :=
  slopeInt_zero_mul (Phi0_hasDerivAt k a) (Phi1_continuous k a) x y

theorem PhD1_hasDerivAt (x y : ℝ) : HasDerivAt (PhD1 k a x) (PhD1' k a x y) y :=
  slopeInt_hasDerivAt 0 (Phi1_hasDerivAt k a) (Phi2_continuous k a) x y

theorem PhD1'_hasDerivAt (x y : ℝ) : HasDerivAt (PhD1' k a x) (PhD1'' k a x y) y :=
  slopeInt_hasDerivAt 1 (Phi2_hasDerivAt k a) (Phi3_continuous k a) x y

theorem PhD1'_continuous (x : ℝ) : Continuous (PhD1' k a x) :=
  continuous_iff_continuousAt.mpr fun y => (PhD1'_hasDerivAt k a x y).continuousAt

theorem PhD1''_continuous (x : ℝ) : Continuous (PhD1'' k a x) := by
  have h : PhD1'' k a x = fun y => slopeInt 2 (Phi3 k a) x y := rfl
  rw [h]
  unfold slopeInt
  have hc := Phi3_continuous k a
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

theorem PhD2_mul (q c s : ℝ) : PhD2 k a q c s * (s - c) = PhD1 k a q s - PhD1 k a q c :=
  slopeInt_zero_mul (PhD1_hasDerivAt k a q) (PhD1'_continuous k a q) c s

theorem PhD2_hasDerivAt (q c s : ℝ) : HasDerivAt (PhD2 k a q c) (PhD2' k a q c s) s :=
  slopeInt_hasDerivAt 0 (PhD1'_hasDerivAt k a q) (PhD1''_continuous k a q) c s

theorem PhD2_continuous (q c : ℝ) : Continuous (PhD2 k a q c) :=
  continuous_iff_continuousAt.mpr fun s => (PhD2_hasDerivAt k a q c s).continuousAt

theorem PhD1_continuous (x : ℝ) : Continuous (PhD1 k a x) :=
  continuous_iff_continuousAt.mpr fun y => (PhD1_hasDerivAt k a x y).continuousAt

end basic

section ident

variable {k a q c : ℝ} (hpos : ∀ s, 0 < Phi0 k a s)
include hpos

/-- The node formula away from the nodes. -/
theorem Tf0_node_off (hqc : q ≠ c) {s : ℝ} (hsc : s ≠ c) (hsq : s ≠ q) :
    Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q)
      = PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c := by
  have e1 := Tf0_mul hpos (q := q) (c := c) s
  have e2 := Dt0_mul hpos (q := q) s
  have e3 := Dt0_mul hpos (q := q) c
  have p1 := PhD1_mul k a q s
  have p2 := PhD1_mul k a q c
  have p3 := PhD1_mul k a c s
  have p4 := PhD2_mul k a q c s
  have hs := (hpos s).ne'
  have hc := (hpos c).ne'
  have hq := (hpos q).ne'
  have n1 : s - c ≠ 0 := sub_ne_zero.mpr hsc
  have n2 : s - q ≠ 0 := sub_ne_zero.mpr hsq
  have n3 : c - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqc)
  obtain ⟨Ds, hDs⟩ : ∃ Ds : ℝ, Ds = Dt0 k a q s := ⟨_, rfl⟩
  obtain ⟨Dc', hDc⟩ : ∃ Dc' : ℝ, Dc' = Dt0 k a q c := ⟨_, rfl⟩
  rw [← hDs] at e1 e2
  rw [← hDc] at e1 e3
  unfold Psi0 at e2 e3
  -- `Ds Φ(s) Φ(q) = -Φ[q,s]`, `Dc Φ(c) Φ(q) = -Φ[q,c]`
  have f1 : Ds * (Phi0 k a s * Phi0 k a q) = -PhD1 k a q s := by
    apply mul_right_cancel₀ n2
    have : Ds * (s - q) * (Phi0 k a s * Phi0 k a q) = Phi0 k a q - Phi0 k a s := by
      rw [e2]; field_simp
    linarith
  have f2 : Dc' * (Phi0 k a c * Phi0 k a q) = -PhD1 k a q c := by
    apply mul_right_cancel₀ n3
    have : Dc' * (c - q) * (Phi0 k a c * Phi0 k a q) = Phi0 k a q - Phi0 k a c := by
      rw [e3]; field_simp
    linarith
  apply mul_right_cancel₀ n1
  have g1 : Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q) * (s - c)
      = Ds * (Phi0 k a s * Phi0 k a q) * Phi0 k a c
        - Dc' * (Phi0 k a c * Phi0 k a q) * Phi0 k a s := by
    linear_combination (Phi0 k a s * Phi0 k a c * Phi0 k a q) * e1
  rw [g1, f1, f2]
  linear_combination (Phi0 k a c) * p4 - PhD1 k a q c * p3

/-- **Node formula** for `Ψ[s, c, q]`, every `s`. -/
theorem Tf0_node (hqc : q ≠ c) (s : ℝ) :
    Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q)
      = PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c := by
  have hd : Dense ({c}ᶜ ∩ {q}ᶜ : Set ℝ) :=
    (dense_compl_singleton c).inter_of_isOpen_left (dense_compl_singleton q) isOpen_compl_singleton
  have hf : Continuous fun s => Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q) :=
    (Tf0_continuous hpos).mul (((Phi0_continuous k a).mul continuous_const).mul continuous_const)
  have hg : Continuous fun s => PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c :=
    (continuous_const.mul (PhD1_continuous k a c)).sub
      ((PhD2_continuous k a q c).mul continuous_const)
  have h := Continuous.ext_on hd hf hg fun x hx => Tf0_node_off hpos hqc hx.1 hx.2
  exact congrFun h s

/-- Differentiated node formula. -/
theorem Tf1_node (hqc : q ≠ c) (s : ℝ) :
    Tf1 k a q c s * (Phi0 k a s ^ 2 * Phi0 k a c * Phi0 k a q)
      = (PhD1 k a q c * PhD1' k a c s - PhD2' k a q c s * Phi0 k a c) * Phi0 k a s
        - (PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c) * Phi1 k a s := by
  have hT := Tf0_hasDerivAt hpos (q := q) (c := c) s
  have hΦ := Phi0_hasDerivAt k a s
  have hL : HasDerivAt (fun s => Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q))
      (Tf1 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q)
        + Tf0 k a q c s * (Phi1 k a s * Phi0 k a c * Phi0 k a q)) s :=
    hT.fun_mul ((hΦ.mul_const _).mul_const _)
  have hR : HasDerivAt (fun s => PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c)
      (PhD1 k a q c * PhD1' k a c s - PhD2' k a q c s * Phi0 k a c) s :=
    ((PhD1_hasDerivAt k a c s).const_mul _).fun_sub ((PhD2_hasDerivAt k a q c s).mul_const _)
  have e : (fun s => Tf0 k a q c s * (Phi0 k a s * Phi0 k a c * Phi0 k a q))
      = fun s => PhD1 k a q c * PhD1 k a c s - PhD2 k a q c s * Phi0 k a c :=
    funext (Tf0_node hpos hqc)
  rw [e] at hL
  have hu := hL.unique hR
  have hn := Tf0_node hpos hqc s
  linear_combination Phi0 k a s * hu - Phi1 k a s * hn

end ident

section nodeBounds

variable {k a q c Q : ℝ}

theorem PhD1_abs_le (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) {x y : ℝ} (hx : -Q ≤ x)
    (hy : -Q ≤ y) : |PhD1 k a x y| ≤ exp (Q / 12) * k / 360 := by
  have h := slopeInt_abs_le 0 (Phi1_continuous k a) (p := x) (x := y)
    (M := exp (Q / 12) * k / 360) fun z hz => Phi1_abs_leG hk hQ ha (uIcc_sub_Ici hx hy hz)
  unfold PhD1
  simpa using h

theorem PhD1'_abs_le (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) {x y : ℝ} (hx : -Q ≤ x)
    (hy : -Q ≤ y) : |PhD1' k a x y| ≤ exp (Q / 12) * k / 20160 := by
  have h := slopeInt_abs_le 1 (Phi2_continuous k a) (p := x) (x := y)
    (M := exp (Q / 12) * k / 10080) fun z hz => Phi2_abs_leG hk hQ ha (uIcc_sub_Ici hx hy hz)
  unfold PhD1'
  norm_num at h ⊢
  linarith

theorem PhD1''_abs_le (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) {x y : ℝ} (hx : -Q ≤ x)
    (hy : -Q ≤ y) : |PhD1'' k a x y| ≤ exp (Q / 12) * k / 907200 := by
  have h := slopeInt_abs_le 2 (Phi3_continuous k a) (p := x) (x := y)
    (M := exp (Q / 12) * k / 302400) fun z hz => Phi3_abs_leG hk hQ ha (uIcc_sub_Ici hx hy hz)
  unfold PhD1''
  norm_num at h ⊢
  linarith

theorem PhD2_abs_le (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) (hq : -Q ≤ q) (hc : -Q ≤ c)
    {s : ℝ} (hs : -Q ≤ s) : |PhD2 k a q c s| ≤ exp (Q / 12) * k / 20160 := by
  have h := slopeInt_abs_le 0 (PhD1'_continuous k a q) (p := c) (x := s)
    (M := exp (Q / 12) * k / 20160)
    fun z hz => PhD1'_abs_le hk hQ ha hq (uIcc_sub_Ici hc hs hz)
  unfold PhD2
  simpa using h

theorem PhD2'_abs_le (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) (hq : -Q ≤ q) (hc : -Q ≤ c)
    {s : ℝ} (hs : -Q ≤ s) : |PhD2' k a q c s| ≤ exp (Q / 12) * k / 1814400 := by
  have h := slopeInt_abs_le 1 (PhD1''_continuous k a q) (p := c) (x := s)
    (M := exp (Q / 12) * k / 907200)
    fun z hz => PhD1''_abs_le hk hQ ha hq (uIcc_sub_Ici hc hs hz)
  unfold PhD2'
  norm_num at h ⊢
  linarith

/-- Algebra of the node bound. -/
theorem node_bound0 {T Fs Fc Fq A B P φs φn D1 D2 : ℝ}
    (h : T * (Fs * Fc * Fq) = A * B - P * Fc)
    (hA : |A| ≤ D1) (hB : |B| ≤ D1) (hP : |P| ≤ D2)
    (hφs : 0 < φs) (hφn : 0 < φn) (hs : φs ≤ Fs) (hc : φn ≤ Fc) (hq : φn ≤ Fq) :
    |T| ≤ D1 ^ 2 / (φs * φn ^ 2) + D2 / (φs * φn) := by
  have hFs : 0 < Fs := lt_of_lt_of_le hφs hs
  have hFc : 0 < Fc := lt_of_lt_of_le hφn hc
  have hFq : 0 < Fq := lt_of_lt_of_le hφn hq
  have hD1 : 0 ≤ D1 := le_trans (abs_nonneg _) hA
  have hD2 : 0 ≤ D2 := le_trans (abs_nonneg _) hP
  have h1 : |T| * (Fs * Fc * Fq) ≤ D1 ^ 2 + D2 * Fc := by
    have e : |T| * (Fs * Fc * Fq) = |A * B - P * Fc| := by
      rw [← h, abs_mul, abs_of_pos (by positivity : 0 < Fs * Fc * Fq)]
    rw [e]
    calc |A * B - P * Fc| ≤ |A * B| + |P * Fc| := abs_sub _ _
      _ = |A| * |B| + |P| * Fc := by rw [abs_mul, abs_mul, abs_of_pos hFc]
      _ ≤ D1 * D1 + D2 * Fc := by
          have := mul_le_mul hA hB (abs_nonneg _) hD1
          have := mul_le_mul_of_nonneg_right hP hFc.le
          linarith
      _ = D1 ^ 2 + D2 * Fc := by ring
  have h2 : |T| ≤ D1 ^ 2 / (Fs * Fc * Fq) + D2 / (Fs * Fq) := by
    have e : D1 ^ 2 / (Fs * Fc * Fq) + D2 / (Fs * Fq) = (D1 ^ 2 + D2 * Fc) / (Fs * Fc * Fq) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact h1
  have h3 : D1 ^ 2 / (Fs * Fc * Fq) ≤ D1 ^ 2 / (φs * φn ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : φs * φn ≤ Fs * Fc := mul_le_mul hs hc hφn.le hFs.le
    have := mul_le_mul this hq hφn.le (by positivity)
    nlinarith
  have h4 : D2 / (Fs * Fq) ≤ D2 / (φs * φn) :=
    div_le_div_of_nonneg_left hD2 (by positivity) (mul_le_mul hs hq hφn.le hFs.le)
  linarith

/-- Algebra of the differentiated node bound. -/
theorem node_bound1 {T Fs Fc Fq F1 A B B' P P' φs φn D1 D2 D3 : ℝ}
    (h : T * (Fs ^ 2 * Fc * Fq) = (A * B' - P' * Fc) * Fs - (A * B - P * Fc) * F1)
    (hA : |A| ≤ D1) (hB : |B| ≤ D1) (hF1 : |F1| ≤ D1) (hB' : |B'| ≤ D2) (hP : |P| ≤ D2)
    (hP' : |P'| ≤ D3)
    (hφs : 0 < φs) (hφn : 0 < φn) (hs : φs ≤ Fs) (hc : φn ≤ Fc) (hq : φn ≤ Fq) :
    |T| ≤ D1 * D2 / (φs * φn ^ 2) + D3 / (φs * φn) + D1 ^ 3 / (φs ^ 2 * φn ^ 2)
      + D1 * D2 / (φs ^ 2 * φn) := by
  have hFs : 0 < Fs := lt_of_lt_of_le hφs hs
  have hFc : 0 < Fc := lt_of_lt_of_le hφn hc
  have hFq : 0 < Fq := lt_of_lt_of_le hφn hq
  have hD1 : 0 ≤ D1 := le_trans (abs_nonneg _) hA
  have hD2 : 0 ≤ D2 := le_trans (abs_nonneg _) hP
  have hD3 : 0 ≤ D3 := le_trans (abs_nonneg _) hP'
  have b1 : |A * B' - P' * Fc| ≤ D1 * D2 + D3 * Fc := by
    calc |A * B' - P' * Fc| ≤ |A * B'| + |P' * Fc| := abs_sub _ _
      _ = |A| * |B'| + |P'| * Fc := by rw [abs_mul, abs_mul, abs_of_pos hFc]
      _ ≤ D1 * D2 + D3 * Fc := by
          have := mul_le_mul hA hB' (abs_nonneg _) hD1
          have := mul_le_mul_of_nonneg_right hP' hFc.le
          linarith
  have b2 : |A * B - P * Fc| ≤ D1 * D1 + D2 * Fc := by
    calc |A * B - P * Fc| ≤ |A * B| + |P * Fc| := abs_sub _ _
      _ = |A| * |B| + |P| * Fc := by rw [abs_mul, abs_mul, abs_of_pos hFc]
      _ ≤ D1 * D1 + D2 * Fc := by
          have := mul_le_mul hA hB (abs_nonneg _) hD1
          have := mul_le_mul_of_nonneg_right hP hFc.le
          linarith
  have h1 : |T| * (Fs ^ 2 * Fc * Fq) ≤ (D1 * D2 + D3 * Fc) * Fs + (D1 * D1 + D2 * Fc) * D1 := by
    have e : |T| * (Fs ^ 2 * Fc * Fq)
        = |(A * B' - P' * Fc) * Fs - (A * B - P * Fc) * F1| := by
      rw [← h, abs_mul, abs_of_pos (by positivity : 0 < Fs ^ 2 * Fc * Fq)]
    rw [e]
    calc |(A * B' - P' * Fc) * Fs - (A * B - P * Fc) * F1|
        ≤ |(A * B' - P' * Fc) * Fs| + |(A * B - P * Fc) * F1| := abs_sub _ _
      _ = |A * B' - P' * Fc| * Fs + |A * B - P * Fc| * |F1| := by
          rw [abs_mul, abs_mul, abs_of_pos hFs]
      _ ≤ (D1 * D2 + D3 * Fc) * Fs + (D1 * D1 + D2 * Fc) * D1 := by
          have := mul_le_mul_of_nonneg_right b1 hFs.le
          have := mul_le_mul b2 hF1 (abs_nonneg _) (by positivity)
          linarith
  have h2 : |T| ≤ D1 * D2 / (Fs * Fc * Fq) + D3 / (Fs * Fq) + D1 ^ 3 / (Fs ^ 2 * Fc * Fq)
      + D1 * D2 / (Fs ^ 2 * Fq) := by
    have e : D1 * D2 / (Fs * Fc * Fq) + D3 / (Fs * Fq) + D1 ^ 3 / (Fs ^ 2 * Fc * Fq)
        + D1 * D2 / (Fs ^ 2 * Fq)
        = ((D1 * D2 + D3 * Fc) * Fs + (D1 * D1 + D2 * Fc) * D1) / (Fs ^ 2 * Fc * Fq) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    exact h1
  have m1 : φs * φn ≤ Fs * Fq := mul_le_mul hs hq hφn.le hFs.le
  have m2 : φs * φn ^ 2 ≤ Fs * Fc * Fq := by
    have : φs * φn ≤ Fs * Fc := mul_le_mul hs hc hφn.le hFs.le
    have := mul_le_mul this hq hφn.le (by positivity)
    nlinarith
  have m3 : φs ^ 2 ≤ Fs ^ 2 := pow_le_pow_left₀ hφs.le hs 2
  have m4 : φs ^ 2 * φn ≤ Fs ^ 2 * Fq := mul_le_mul m3 hq hφn.le (by positivity)
  have m5 : φs ^ 2 * φn ^ 2 ≤ Fs ^ 2 * Fc * Fq := by
    have : φs ^ 2 * φn ≤ Fs ^ 2 * Fc := mul_le_mul m3 hc hφn.le (by positivity)
    have := mul_le_mul this hq hφn.le (by positivity)
    nlinarith
  have h3 : D1 * D2 / (Fs * Fc * Fq) ≤ D1 * D2 / (φs * φn ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) m2
  have h4 : D3 / (Fs * Fq) ≤ D3 / (φs * φn) :=
    div_le_div_of_nonneg_left hD3 (by positivity) m1
  have h5 : D1 ^ 3 / (Fs ^ 2 * Fc * Fq) ≤ D1 ^ 3 / (φs ^ 2 * φn ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) m5
  have h6 : D1 * D2 / (Fs ^ 2 * Fq) ≤ D1 * D2 / (φs ^ 2 * φn) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) m4
  linarith

variable (hpos : ∀ s, 0 < Phi0 k a s) (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a)
  (hq : -Q ≤ q) (hc : -Q ≤ c) (hqc : q ≠ c)
include hpos hk hQ ha hq hc hqc

/-- **Node bound of `Ψ[s, c, q]`**: only the values of `Φ` at the three nodes enter. -/
theorem Tf0_abs_le_node {φs φn s : ℝ} (hφs : 0 < φs) (hφn : 0 < φn) (hs : -Q ≤ s)
    (h1 : φs ≤ Phi0 k a s) (h2 : φn ≤ Phi0 k a c) (h3 : φn ≤ Phi0 k a q) :
    |Tf0 k a q c s| ≤ (exp (Q / 12) * k / 360) ^ 2 / (φs * φn ^ 2)
      + (exp (Q / 12) * k / 20160) / (φs * φn) :=
  node_bound0 (Tf0_node hpos hqc s) (PhD1_abs_le hk hQ ha hq hc) (PhD1_abs_le hk hQ ha hc hs)
    (PhD2_abs_le hk hQ ha hq hc hs) hφs hφn h1 h2 h3

/-- **Node bound of the derivative of `Ψ[s, c, q]`.** -/
theorem Tf1_abs_le_node {φs φn s : ℝ} (hφs : 0 < φs) (hφn : 0 < φn) (hs : -Q ≤ s)
    (h1 : φs ≤ Phi0 k a s) (h2 : φn ≤ Phi0 k a c) (h3 : φn ≤ Phi0 k a q) :
    |Tf1 k a q c s| ≤ (exp (Q / 12) * k / 360) * (exp (Q / 12) * k / 20160) / (φs * φn ^ 2)
      + (exp (Q / 12) * k / 1814400) / (φs * φn)
      + (exp (Q / 12) * k / 360) ^ 3 / (φs ^ 2 * φn ^ 2)
      + (exp (Q / 12) * k / 360) * (exp (Q / 12) * k / 20160) / (φs ^ 2 * φn) :=
  node_bound1 (Tf1_node hpos hqc s) (PhD1_abs_le hk hQ ha hq hc) (PhD1_abs_le hk hQ ha hc hs)
    (Phi1_abs_leG hk hQ ha hs) (PhD1'_abs_le hk hQ ha hc hs) (PhD2_abs_le hk hQ ha hq hc hs)
    (PhD2'_abs_le hk hQ ha hq hc hs) hφs hφn h1 h2 h3

end nodeBounds

end LatticeFracture

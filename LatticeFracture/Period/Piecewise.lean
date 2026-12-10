/-
Functions on the real line that are given piecewise on the intervals `(n - 1, n]`, with a
switch inside each interval: derivative and continuity at the joints from matching data.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Basic

namespace LatticeFracture.Period

open Set Filter Topology

theorem hasDerivAt_of_sides {f g h : ℝ → ℝ} {d a : ℝ} (hg : HasDerivAt g d a)
    (hh : HasDerivAt h d a) (hl : ∀ᶠ x in 𝓝[≤] a, f x = g x) (hr : ∀ᶠ x in 𝓝[≥] a, f x = h x) :
    HasDerivAt f d a := by
  have fa : f a = g a := hl.self_of_nhdsWithin self_mem_Iic
  have fb : f a = h a := hr.self_of_nhdsWithin self_mem_Ici
  have h1 : HasDerivWithinAt f d (Iic a) a := hg.hasDerivWithinAt.congr_of_eventuallyEq hl fa
  have h2 : HasDerivWithinAt f d (Ici a) a := hh.hasDerivWithinAt.congr_of_eventuallyEq hr fb
  have := h1.union h2
  rw [Iic_union_Ici] at this
  exact hasDerivWithinAt_univ.mp this

theorem continuousAt_of_sides {f g h : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a)
    (hh : ContinuousAt h a) (hl : ∀ᶠ x in 𝓝[≤] a, f x = g x) (hr : ∀ᶠ x in 𝓝[≥] a, f x = h x) :
    ContinuousAt f a := by
  have fa : f a = g a := hl.self_of_nhdsWithin self_mem_Iic
  have fb : f a = h a := hr.self_of_nhdsWithin self_mem_Ici
  have h1 : ContinuousWithinAt f (Iic a) a := hg.continuousWithinAt.congr_of_eventuallyEq hl fa
  have h2 : ContinuousWithinAt f (Ici a) a := hh.continuousWithinAt.congr_of_eventuallyEq hr fb
  have := h1.union h2
  rw [Iic_union_Ici] at this
  exact (continuousWithinAt_univ _ _).mp this

/-- Time within the period of the atom `⌈η⌉` at the travelling coordinate `η`. -/
noncomputable def tOf (w η : ℝ) : ℝ := ((⌈η⌉ : ℝ) - η) / w

/-- Piecewise function: branch `A` up to the switch time, branch `B` after it. -/
noncomputable def PW (w τ : ℝ) (fA fB : ℤ → ℝ → ℝ) (η : ℝ) : ℝ :=
  if tOf w η ≤ τ then fA ⌈η⌉ η else fB ⌈η⌉ η

variable {w τ : ℝ}

theorem tOf_nonneg (hw : 0 < w) (η : ℝ) : 0 ≤ tOf w η :=
  div_nonneg (sub_nonneg.mpr (Int.le_ceil η)) hw.le

theorem tOf_lt (hw : 0 < w) (η : ℝ) : tOf w η < 1 / w := by
  unfold tOf
  apply div_lt_div_of_pos_right _ hw
  have := Int.ceil_lt_add_one η
  linarith

theorem ceil_eq_of {η : ℝ} {n : ℤ} (h1 : (n : ℝ) - 1 < η) (h2 : η ≤ n) : ⌈η⌉ = n :=
  Int.ceil_eq_iff.mpr ⟨h1, h2⟩

theorem PW_eq_A {fA fB : ℤ → ℝ → ℝ} (hw : 0 < w) {η : ℝ} {n : ℤ} (h1 : (n : ℝ) - 1 < η)
    (h2 : η ≤ n) (h3 : (n : ℝ) - η ≤ w * τ) : PW w τ fA fB η = fA n η := by
  unfold PW tOf
  rw [ceil_eq_of h1 h2, if_pos]
  rw [div_le_iff₀ hw]; linarith

theorem PW_eq_B {fA fB : ℤ → ℝ → ℝ} (hw : 0 < w) {η : ℝ} {n : ℤ} (h1 : (n : ℝ) - 1 < η)
    (h2 : η ≤ n) (h3 : w * τ < (n : ℝ) - η) : PW w τ fA fB η = fB n η := by
  unfold PW tOf
  rw [ceil_eq_of h1 h2, if_neg]
  rw [div_le_iff₀ hw]; linarith

/-- Local form of a piecewise function near any point. -/
theorem PW_cases (hw : 0 < w) (hτ : 0 < τ) (hτ1 : w * τ < 1) (η₀ : ℝ) :
    (tOf w η₀ ≤ τ ∧ ∀ fA fB : ℤ → ℝ → ℝ, ∀ᶠ η in 𝓝 η₀, PW w τ fA fB η = fA ⌈η₀⌉ η)
    ∨ (τ < tOf w η₀ ∧ ∀ fA fB : ℤ → ℝ → ℝ, ∀ᶠ η in 𝓝 η₀, PW w τ fA fB η = fB ⌈η₀⌉ η)
    ∨ (tOf w η₀ = τ ∧ ∀ fA fB : ℤ → ℝ → ℝ, fA ⌈η₀⌉ η₀ = fB ⌈η₀⌉ η₀ →
        (∀ᶠ η in 𝓝[≤] η₀, PW w τ fA fB η = fB ⌈η₀⌉ η)
        ∧ (∀ᶠ η in 𝓝[≥] η₀, PW w τ fA fB η = fA ⌈η₀⌉ η))
    ∨ ((⌈η₀⌉ : ℝ) = η₀ ∧ ∀ fA fB : ℤ → ℝ → ℝ, fA ⌈η₀⌉ η₀ = fB (⌈η₀⌉ + 1) η₀ →
        (∀ᶠ η in 𝓝[≤] η₀, PW w τ fA fB η = fA ⌈η₀⌉ η)
        ∧ (∀ᶠ η in 𝓝[≥] η₀, PW w τ fA fB η = fB (⌈η₀⌉ + 1) η)) := by
  set n := ⌈η₀⌉ with hn
  have c1 : (n : ℝ) - 1 < η₀ := by have := Int.ceil_lt_add_one η₀; linarith
  have c2 : η₀ ≤ n := Int.le_ceil η₀
  have ht : tOf w η₀ = ((n : ℝ) - η₀) / w := rfl
  rcases lt_trichotomy ((n : ℝ) - η₀) (w * τ) with h | h | h
  · rcases c2.lt_or_eq with h0 | h0
    · -- interior of phase A
      left
      refine ⟨by rw [ht, div_le_iff₀ hw]; linarith, fun fA fB => ?_⟩
      have hm : Ioo (max ((n : ℝ) - 1) (n - w * τ)) n ∈ 𝓝 η₀ :=
        Ioo_mem_nhds (max_lt c1 (by linarith)) h0
      filter_upwards [hm] with η hη
      have a1 := (max_lt_iff.mp hη.1).1
      have a2 := (max_lt_iff.mp hη.1).2
      exact PW_eq_A hw a1 hη.2.le (by linarith)
    · -- integer point
      right; right; right
      refine ⟨h0.symm, fun fA fB hm => ⟨?_, ?_⟩⟩
      · have hm' : Ioi (max ((n : ℝ) - 1) (n - w * τ)) ∈ 𝓝 η₀ :=
          Ioi_mem_nhds (max_lt c1 (by linarith))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hm', self_mem_nhdsWithin] with η hη hη'
        have hη0 : max ((n : ℝ) - 1) (n - w * τ) < η := hη
        have a1 := (max_lt_iff.mp hη0).1
        have a2 := (max_lt_iff.mp hη0).2
        exact PW_eq_A hw a1 (le_trans hη' c2) (by linarith)
      · have hm' : Iio ((n : ℝ) + 1 - w * τ) ∈ 𝓝 η₀ := Iio_mem_nhds (by linarith)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hm', self_mem_nhdsWithin] with η hη hη'
        rcases (show η₀ ≤ η from hη').lt_or_eq with h1 | h1
        · have hη2 : η < (n : ℝ) + 1 - w * τ := hη
          have e : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          exact PW_eq_B hw (n := n + 1) (by rw [e]; linarith) (by rw [e]; linarith)
            (by rw [e]; linarith)
        · rw [← h1, ← hm]
          exact PW_eq_A hw c1 c2 (by linarith)
  · -- the switch
    right; right; left
    refine ⟨by rw [ht, h]; field_simp, fun fA fB hm => ⟨?_, ?_⟩⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds c1), self_mem_nhdsWithin]
        with η hη hη'
      rcases (show η ≤ η₀ from hη').lt_or_eq with h1 | h1
      · exact PW_eq_B hw hη (le_trans hη' c2) (by linarith)
      · rw [h1, ← hm]
        exact PW_eq_A hw c1 c2 (by linarith)
    · have hlt : η₀ < n := by nlinarith
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin]
        with η hη hη'
      have h1 : η₀ ≤ η := hη'
      exact PW_eq_A hw (by linarith) (le_of_lt hη) (by linarith)
  · -- interior of phase B
    right; left
    refine ⟨by rw [ht, lt_div_iff₀ hw]; linarith, fun fA fB => ?_⟩
    have hm : Ioo ((n : ℝ) - 1) (n - w * τ) ∈ 𝓝 η₀ := Ioo_mem_nhds c1 (by linarith)
    filter_upwards [hm] with η hη
    exact PW_eq_B hw hη.1 (by nlinarith [hη.2]) (by linarith [hη.2])

/-- Derivative of a piecewise function from the derivatives of the branches and matching at
the switch and at the integers. -/
theorem PW_hasDerivAt (hw : 0 < w) (hτ : 0 < τ) (hτ1 : w * τ < 1) (fA fB dA dB : ℤ → ℝ → ℝ)
    (η₀ : ℝ) (hA : ∀ n, HasDerivAt (fA n) (dA n η₀) η₀) (hB : ∀ n, HasDerivAt (fB n) (dB n η₀) η₀)
    (hsw : tOf w η₀ = τ → fA ⌈η₀⌉ η₀ = fB ⌈η₀⌉ η₀ ∧ dA ⌈η₀⌉ η₀ = dB ⌈η₀⌉ η₀)
    (hint : (⌈η₀⌉ : ℝ) = η₀ →
      fA ⌈η₀⌉ η₀ = fB (⌈η₀⌉ + 1) η₀ ∧ dA ⌈η₀⌉ η₀ = dB (⌈η₀⌉ + 1) η₀) :
    HasDerivAt (PW w τ fA fB) (PW w τ dA dB η₀) η₀ := by
  rcases PW_cases hw hτ hτ1 η₀ with ⟨h, hf⟩ | ⟨h, hf⟩ | ⟨h, hf⟩ | ⟨h, hf⟩
  · have e : PW w τ dA dB η₀ = dA ⌈η₀⌉ η₀ := if_pos h
    rw [e]
    exact (hA _).congr_of_eventuallyEq (hf fA fB)
  · have e : PW w τ dA dB η₀ = dB ⌈η₀⌉ η₀ := if_neg (not_le.mpr h)
    rw [e]
    exact (hB _).congr_of_eventuallyEq (hf fA fB)
  · obtain ⟨m1, m2⟩ := hsw h
    have e : PW w τ dA dB η₀ = dA ⌈η₀⌉ η₀ := if_pos h.le
    rw [e]
    obtain ⟨l, r⟩ := hf fA fB m1
    exact hasDerivAt_of_sides (by rw [m2]; exact hB _) (hA _) l r
  · obtain ⟨m1, m2⟩ := hint h
    have h0 : tOf w η₀ ≤ τ := by unfold tOf; rw [h, sub_self, zero_div]; exact hτ.le
    have e : PW w τ dA dB η₀ = dA ⌈η₀⌉ η₀ := if_pos h0
    rw [e]
    obtain ⟨l, r⟩ := hf fA fB m1
    exact hasDerivAt_of_sides (hA _) (by rw [m2]; exact hB _) l r

theorem PW_continuousAt (hw : 0 < w) (hτ : 0 < τ) (hτ1 : w * τ < 1) (fA fB : ℤ → ℝ → ℝ)
    (η₀ : ℝ) (hA : ∀ n, ContinuousAt (fA n) η₀) (hB : ∀ n, ContinuousAt (fB n) η₀)
    (hsw : tOf w η₀ = τ → fA ⌈η₀⌉ η₀ = fB ⌈η₀⌉ η₀)
    (hint : (⌈η₀⌉ : ℝ) = η₀ → fA ⌈η₀⌉ η₀ = fB (⌈η₀⌉ + 1) η₀) :
    ContinuousAt (PW w τ fA fB) η₀ := by
  rcases PW_cases hw hτ hτ1 η₀ with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨h, hf⟩ | ⟨h, hf⟩
  · exact (hA _).congr_of_eventuallyEq (hf fA fB)
  · exact (hB _).congr_of_eventuallyEq (hf fA fB)
  · obtain ⟨l, r⟩ := hf fA fB (hsw h)
    exact continuousAt_of_sides (hB _) (hA _) l r
  · obtain ⟨l, r⟩ := hf fA fB (hint h)
    exact continuousAt_of_sides (hA _) (hB _) l r

end LatticeFracture.Period

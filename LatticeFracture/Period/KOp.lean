/-
Banded kernels on ℤ as bounded operators on the bounded sequences (maximum norm).
-/
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LatticeFracture.Period

open scoped BoundedContinuousFunction

/-- Bounded real sequences on ℤ with the maximum norm.  A type synonym of `ℤ →ᵇ ℝ` that carries
only the normed-space structure (the ring structure of `ℤ →ᵇ ℝ` creates instance diamonds for
the operator algebra). -/
def E : Type := ℤ →ᵇ ℝ

namespace E

noncomputable instance : NormedAddCommGroup E := inferInstanceAs (NormedAddCommGroup (ℤ →ᵇ ℝ))

noncomputable instance : NormedSpace ℝ E := inferInstanceAs (NormedSpace ℝ (ℤ →ᵇ ℝ))

instance : CompleteSpace E := inferInstanceAs (CompleteSpace (ℤ →ᵇ ℝ))

instance : FunLike E ℤ ℝ := inferInstanceAs (FunLike (ℤ →ᵇ ℝ) ℤ ℝ)

/-- A bounded sequence. -/
def mk (f : ℤ → ℝ) (C : ℝ) (h : ∀ p, |f p| ≤ C) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C h

@[simp] theorem mk_apply (f : ℤ → ℝ) (C : ℝ) (h : ∀ p, |f p| ≤ C) (p : ℤ) : mk f C h p = f p := rfl

@[ext] theorem ext {x y : E} (h : ∀ p, x p = y p) : x = y :=
  BoundedContinuousFunction.ext (f := x) (g := y) h

@[simp] theorem add_apply (x y : E) (p : ℤ) : (x + y) p = x p + y p := rfl

@[simp] theorem sub_apply (x y : E) (p : ℤ) : (x - y) p = x p - y p := rfl

@[simp] theorem neg_apply (x : E) (p : ℤ) : (-x) p = -x p := rfl

@[simp] theorem smul_apply (c : ℝ) (x : E) (p : ℤ) : (c • x) p = c * x p := rfl

@[simp] theorem zero_apply (p : ℤ) : (0 : E) p = 0 := rfl

theorem abs_apply_le_norm (x : E) (p : ℤ) : |x p| ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (f := x) p

theorem norm_le {x : E} {C : ℝ} (hC : 0 ≤ C) : ‖x‖ ≤ C ↔ ∀ p, |x p| ≤ C :=
  BoundedContinuousFunction.norm_le (f := x) hC

end E

/-- `K` is supported in columns `p + off, …, p + off + len - 1` of row `p`, with absolute row
sums at most `R`. -/
structure IsBK (K : ℤ → ℤ → ℝ) (off : ℤ) (len : ℕ) (R : ℝ) : Prop where
  supp : ∀ p q, ¬(p + off ≤ q ∧ q < p + off + len) → K p q = 0
  rowsum : ∀ p, ∑ j ∈ Finset.range len, |K p (p + off + j)| ≤ R

/-- A sum over a frame equals the sum over any finite set containing the frame. -/
theorem sum_frame (f : ℤ → ℝ) (c : ℤ) (len : ℕ) (hf : ∀ q, ¬(c ≤ q ∧ q < c + len) → f q = 0)
    (S : Finset ℤ) (hS : ∀ q, c ≤ q → q < c + len → q ∈ S) :
    ∑ j ∈ Finset.range len, f (c + j) = ∑ q ∈ S, f q := by
  have hinj : Set.InjOn (fun j : ℕ => c + (j : ℤ)) (Finset.range len : Set ℕ) := by
    intro i _ j _ h
    simpa using h
  rw [← Finset.sum_image (f := f) hinj]
  apply Finset.sum_subset
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have := Finset.mem_range.mp hj
    exact hS _ (by omega) (by omega)
  · intro q _ hq
    apply hf
    rintro ⟨h1, h2⟩
    apply hq
    exact Finset.mem_image.mpr ⟨(q - c).toNat, Finset.mem_range.mpr (by omega), by omega⟩

/-- Action of a banded kernel on a sequence. -/
def kact (K : ℤ → ℤ → ℝ) (off : ℤ) (len : ℕ) (x : ℤ → ℝ) (p : ℤ) : ℝ :=
  ∑ j ∈ Finset.range len, K p (p + off + j) * x (p + off + j)

namespace IsBK

variable {K : ℤ → ℤ → ℝ} {off : ℤ} {len : ℕ} {R : ℝ}

theorem R_nonneg (h : IsBK K off len R) : 0 ≤ R :=
  le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (h.rowsum 0)

theorem kact_eq_sum (h : IsBK K off len R) (x : ℤ → ℝ) (p : ℤ) (S : Finset ℤ)
    (hS : ∀ q, p + off ≤ q → q < p + off + len → q ∈ S) :
    kact K off len x p = ∑ q ∈ S, K p q * x q :=
  sum_frame (fun q => K p q * x q) (p + off) len
    (fun q hq => by simp [h.supp p q hq]) S hS

theorem abs_eq_sum (h : IsBK K off len R) (p : ℤ) (S : Finset ℤ)
    (hS : ∀ q, p + off ≤ q → q < p + off + len → q ∈ S) :
    ∑ j ∈ Finset.range len, |K p (p + off + j)| = ∑ q ∈ S, |K p q| :=
  sum_frame (fun q => |K p q|) (p + off) len (fun q hq => by simp [h.supp p q hq]) S hS

theorem kact_le (h : IsBK K off len R) (x : ℤ → ℝ) (C : ℝ) (hx : ∀ q, |x q| ≤ C) (p : ℤ) :
    |kact K off len x p| ≤ R * C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hx 0)
  calc |kact K off len x p| ≤ ∑ j ∈ Finset.range len, |K p (p + off + j) * x (p + off + j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range len, |K p (p + off + j)| * C := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range len, |K p (p + off + j)|) * C := by rw [Finset.sum_mul]
    _ ≤ R * C := mul_le_mul_of_nonneg_right (h.rowsum p) hC

end IsBK

/-- The bounded operator of a banded kernel. -/
noncomputable def KOp {K : ℤ → ℤ → ℝ} {off : ℤ} {len : ℕ} {R : ℝ} (h : IsBK K off len R) :
    E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => E.mk (kact K off len x) (R * ‖x‖)
        (fun p => h.kact_le x ‖x‖ (fun q => x.abs_apply_le_norm q) p)
      map_add' := fun x y => by
        ext p
        simp [kact, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext p
        simp [kact, Finset.mul_sum, mul_left_comm] }
    R (fun x => by
      rw [E.norm_le (mul_nonneg h.R_nonneg (norm_nonneg _))]
      intro p
      exact h.kact_le x ‖x‖ (fun q => x.abs_apply_le_norm q) p)

section

variable {K : ℤ → ℤ → ℝ} {off : ℤ} {len : ℕ} {R : ℝ}

@[simp] theorem KOp_apply (h : IsBK K off len R) (x : E) (p : ℤ) :
    KOp h x p = kact K off len x p := rfl

theorem norm_KOp_le (h : IsBK K off len R) : ‖KOp h‖ ≤ R :=
  LinearMap.mkContinuous_norm_le _ h.R_nonneg _

/-- The operator depends only on the kernel. -/
theorem KOp_congr {K' : ℤ → ℤ → ℝ} {off' : ℤ} {len' : ℕ} {R' : ℝ} (h : IsBK K off len R)
    (h' : IsBK K' off' len' R') (hK : ∀ p q, K p q = K' p q) : KOp h = KOp h' := by
  ext x p
  rw [KOp_apply, KOp_apply,
    h.kact_eq_sum x p (Finset.Icc (p + min off off') (p + max (off + len) (off' + len')))
      (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by have := min_le_left off off'; omega,
        by have := le_max_left (off + len) (off' + len'); omega⟩),
    h'.kact_eq_sum x p (Finset.Icc (p + min off off') (p + max (off + len) (off' + len')))
      (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by have := min_le_right off off'; omega,
        by have := le_max_right (off + len) (off' + len'); omega⟩)]
  exact Finset.sum_congr rfl fun q _ => by rw [hK]

/-- Linear combinations of kernels. -/
theorem KOp_lin {K₁ K₂ : ℤ → ℤ → ℝ} {o₁ o₂ o₃ : ℤ} {l₁ l₂ l₃ : ℕ} {R₁ R₂ R₃ : ℝ} (a c : ℝ)
    (h₁ : IsBK K₁ o₁ l₁ R₁) (h₂ : IsBK K₂ o₂ l₂ R₂)
    (h₃ : IsBK (fun p q => a * K₁ p q + c * K₂ p q) o₃ l₃ R₃) :
    a • KOp h₁ + c • KOp h₂ = KOp h₃ := by
  ext x p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, E.add_apply,
    E.smul_apply, KOp_apply]
  set S := Finset.Icc (p + min o₁ (min o₂ o₃)) (p + max (o₁ + l₁) (max (o₂ + l₂) (o₃ + l₃))) with hS
  have m1 := min_le_left o₁ (min o₂ o₃)
  have m2 := min_le_right o₁ (min o₂ o₃)
  have m3 := min_le_left o₂ o₃
  have m4 := min_le_right o₂ o₃
  have M1 := le_max_left (o₁ + l₁) (max (o₂ + l₂) (o₃ + l₃))
  have M2 := le_max_right (o₁ + l₁) (max (o₂ + l₂) (o₃ + l₃))
  have M3 := le_max_left (o₂ + l₂) (o₃ + (l₃ : ℤ))
  have M4 := le_max_right (o₂ + l₂) (o₃ + (l₃ : ℤ))
  rw [h₁.kact_eq_sum x p S (fun q _ _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    h₂.kact_eq_sum x p S (fun q _ _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    h₃.kact_eq_sum x p S (fun q _ _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The identity kernel. -/
theorem isBK_one : IsBK (fun p q : ℤ => if p = q then (1 : ℝ) else 0) 0 1 1 where
  supp := fun p q h => by
    rw [if_neg]
    intro e
    apply h
    subst e
    constructor <;> simp
  rowsum := fun p => by simp

theorem KOp_one : KOp isBK_one = ContinuousLinearMap.id ℝ E := by
  ext x p
  simp [kact]

end

/-- Kernel product. -/
def kmul (K : ℤ → ℤ → ℝ) (a : ℤ) (la : ℕ) (L : ℤ → ℤ → ℝ) (p q : ℤ) : ℝ :=
  ∑ j ∈ Finset.range la, K p (p + a + j) * L (p + a + j) q

theorem IsBK.mul {K L : ℤ → ℤ → ℝ} {a b : ℤ} {la lb : ℕ} {R R' : ℝ} (hK : IsBK K a la R)
    (hL : IsBK L b lb R') : IsBK (kmul K a la L) (a + b) (la + lb - 1) (R * R') where
  supp := fun p q h => by
    apply Finset.sum_eq_zero
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [hL.supp (p + a + j) q (by omega), mul_zero]
  rowsum := fun p => by
    have key : ∀ j : ℕ, j < la →
        ∑ m ∈ Finset.range (la + lb - 1), |L (p + a + j) (p + (a + b) + m)| ≤ R' := by
      intro j hj
      have e1 := hL.abs_eq_sum (p + a + j) (Finset.Icc (p + a + b) (p + a + b + la + lb))
        (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have e2 := sum_frame (fun q => |L (p + a + j) q|) (p + (a + b)) (la + lb - 1)
        (fun q hq => by simp [hL.supp (p + a + j) q (by omega)])
        (Finset.Icc (p + a + b) (p + a + b + la + lb))
        (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [e2, ← e1]
      exact hL.rowsum _
    calc ∑ m ∈ Finset.range (la + lb - 1), |kmul K a la L p (p + (a + b) + m)|
        ≤ ∑ m ∈ Finset.range (la + lb - 1), ∑ j ∈ Finset.range la,
            |K p (p + a + j)| * |L (p + a + j) (p + (a + b) + m)| := by
          apply Finset.sum_le_sum
          intro m _
          unfold kmul
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ = ∑ j ∈ Finset.range la, |K p (p + a + j)| *
            ∑ m ∈ Finset.range (la + lb - 1), |L (p + a + j) (p + (a + b) + m)| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range la, |K p (p + a + j)| * R' := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (key j (Finset.mem_range.mp hj)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range la, |K p (p + a + j)|) * R' := by rw [Finset.sum_mul]
      _ ≤ R * R' := mul_le_mul_of_nonneg_right (hK.rowsum p) hL.R_nonneg

/-- **Composition of kernel operators is the kernel product.** -/
theorem KOp_comp {K L : ℤ → ℤ → ℝ} {a b : ℤ} {la lb : ℕ} {R R' : ℝ} (hK : IsBK K a la R)
    (hL : IsBK L b lb R') : (KOp hK).comp (KOp hL) = KOp (hK.mul hL) := by
  ext x p
  simp only [ContinuousLinearMap.comp_apply, KOp_apply]
  unfold kact
  simp only [KOp_apply]
  have key : ∀ j : ℕ, j < la →
      kact L b lb x (p + a + j)
        = ∑ m ∈ Finset.range (la + lb - 1), L (p + a + j) (p + (a + b) + m) * x (p + (a + b) + m) := by
    intro j hj
    have e1 := hL.kact_eq_sum x (p + a + j) (Finset.Icc (p + a + b) (p + a + b + la + lb))
      (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have e2 := sum_frame (fun q => L (p + a + j) q * x q) (p + (a + b)) (la + lb - 1)
      (fun q hq => by simp [hL.supp (p + a + j) q (by omega)])
      (Finset.Icc (p + a + b) (p + a + b + la + lb))
      (fun q h1 h2 => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [e2, e1]
  calc ∑ j ∈ Finset.range la, K p (p + a + j) * kact L b lb x (p + a + j)
      = ∑ j ∈ Finset.range la, ∑ m ∈ Finset.range (la + lb - 1),
          K p (p + a + j) * L (p + a + j) (p + (a + b) + m) * x (p + (a + b) + m) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [key j (Finset.mem_range.mp hj), Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m ∈ Finset.range (la + lb - 1), kmul K a la L p (p + (a + b) + m) * x (p + (a + b) + m) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        unfold kmul
        rw [Finset.sum_mul]

end LatticeFracture.Period

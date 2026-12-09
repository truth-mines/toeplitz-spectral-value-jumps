module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared Operator Resolvent Helpers

Reusable lemmas for `resolvent` and `resolventSet` on bounded linear operators `E →L[ℂ] E` and
complex Banach algebras:
- conjugation by a `LinearIsometryEquiv` preserves operator norm, powers, `resolventSet`, and
  resolvent norms;
- restriction to a finite-dimensional invariant subspace preserves `resolventSet` and does not
  increase resolvent norms;
- scalar rescaling `η • A` (`η ≠ 0`) rescales the resolvent argument;
- rewriting `(1 - w • A)⁻¹ʳ` via `resolvent A w⁻¹`, its differentiability, and its derivative `A`
  at `w = 0`;
- eigenvectors belong to `spectrum ℂ A`.
-/

@[expose] public section

open scoped Ring

namespace ToeplitzSpectralValueJumps.Resolvent

section AlgBasic

/-- If `x * y = 1` and `y * x = 1`, then `Ring.inverse x = y`. -/
theorem ringInverse_eq_of_mul_eq_one {R : Type*} [Ring R] {x y : R}
    (hxy : x * y = 1) (hyx : y * x = 1) :
    Ring.inverse x = y := by
  let u : Rˣ := ⟨x, y, hxy, hyx⟩
  change Ring.inverse (u : R) = (↑u⁻¹ : R)
  exact Ring.inverse_unit u

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Left multiplication of `z • 1 - a` by `resolvent a z` equals `1` on the resolvent set. -/
theorem mul_resolvent_eq_one {a : R} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    (algebraMap ℂ R z - a) * resolvent a z = 1 := by
  rw [resolvent, Ring.mul_inverse_cancel _ hz]

/-- Right multiplication of `resolvent a z` by `z • 1 - a` equals `1` on the resolvent set. -/
theorem resolvent_mul_eq_one {a : R} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    resolvent a z * (algebraMap ℂ R z - a) = 1 := by
  rw [resolvent, Ring.inverse_mul_cancel _ hz]

/-- Scaling `a` by a nonzero complex scalar `η` scales `resolventSet` by `η`. -/
theorem mem_resolventSet_smul_iff {a : R} {η z : ℂ} (hη : η ≠ 0) :
    z ∈ resolventSet ℂ (η • a) ↔ (η⁻¹ * z) ∈ resolventSet ℂ a := by
  change IsUnit (algebraMap ℂ R z - η • a) ↔ IsUnit (algebraMap ℂ R (η⁻¹ * z) - a)
  have hfac : algebraMap ℂ R z - η • a =
      algebraMap ℂ R η * (algebraMap ℂ R (η⁻¹ * z) - a) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hη, Algebra.smul_def]
  rw [hfac]
  exact IsUnit.mul_left_iff (Units.isUnit (Units.mk0 η hη) |>.map (algebraMap ℂ R))

/-- Scaling `a` by a nonzero complex scalar `η` rescales the resolvent accordingly. -/
theorem resolvent_smul {a : R} {η z : ℂ} (hη : η ≠ 0)
    (hz : (η⁻¹ * z) ∈ resolventSet ℂ a) :
    resolvent (η • a) z = η⁻¹ • resolvent a (η⁻¹ * z) := by
  have hfac : algebraMap ℂ R z - η • a = η • (algebraMap ℂ R (η⁻¹ * z) - a) := by
    rw [smul_sub]
    congr 1
    rw [Algebra.smul_def, ← map_mul, mul_inv_cancel_left₀ hη]
  refine ringInverse_eq_of_mul_eq_one ?_ ?_
  · rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hη, one_smul, mul_resolvent_eq_one hz]
  · rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hη, one_smul, resolvent_mul_eq_one hz]

/-- For `w ≠ 0`, `1 - w • a` is a unit iff `w⁻¹ ∈ resolventSet ℂ a`. -/
theorem isUnit_one_sub_smul_iff {a : R} {w : ℂ} (hw : w ≠ 0) :
    IsUnit (1 - w • a) ↔ w⁻¹ ∈ resolventSet ℂ a := by
  change IsUnit (1 - w • a) ↔ IsUnit (algebraMap ℂ R w⁻¹ - a)
  have hfac : (1 : R) - w • a = algebraMap ℂ R w * (algebraMap ℂ R w⁻¹ - a) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel₀ hw, map_one, Algebra.smul_def]
  rw [hfac]
  exact IsUnit.mul_left_iff (Units.isUnit (Units.mk0 w hw) |>.map (algebraMap ℂ R))

/-- For `w ≠ 0` with `w⁻¹ ∈ resolventSet ℂ a`, `(1 - w • a)⁻¹ʳ = w⁻¹ • resolvent a w⁻¹`. -/
theorem ringInverse_one_sub_smul {a : R} {w : ℂ} (hw : w ≠ 0) (hz : w⁻¹ ∈ resolventSet ℂ a) :
    Ring.inverse (1 - w • a) = w⁻¹ • resolvent a w⁻¹ := by
  have hfac : (1 : R) - w • a = w • (algebraMap ℂ R w⁻¹ - a) := by
    rw [smul_sub]
    congr 1
    rw [Algebra.smul_def, ← map_mul, mul_inv_cancel₀ hw, map_one]
  refine ringInverse_eq_of_mul_eq_one ?_ ?_
  · rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hw, one_smul, mul_resolvent_eq_one hz]
  · rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hw, one_smul, resolvent_mul_eq_one hz]

end AlgBasic

section AnalyticInverse

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- At `w` where `1 - w • a` is a unit, `w ↦ (1 - w • a)⁻¹ʳ` is complex differentiable. -/
theorem differentiableAt_ringInverse_one_sub_smul (a : R) {w : ℂ} (hw : IsUnit (1 - w • a)) :
    DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - z • a)) w := by
  have hlin : DifferentiableAt ℂ (fun z : ℂ => (1 : R) - z • a) w :=
    (differentiableAt_const (1 : R)).sub (differentiableAt_id.smul_const a)
  exact (differentiableAt_inverse hw).comp w hlin

/-- The derivative of `w ↦ (1 - w • a)⁻¹ʳ` at `w = 0` is `a`. -/
theorem hasDerivAt_ringInverse_one_sub_smul_zero (a : R) :
    HasDerivAt (fun z : ℂ => Ring.inverse (1 - z • a)) a 0 := by
  have hinv : HasFDerivAt (Ring.inverse : R → R)
      (-ContinuousLinearMap.mulLeftRight ℂ R (1 : R) (1 : R)) ((1 : R) - (0 : ℂ) • a) := by
    simpa using hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Rˣ)
  have hlin : HasDerivAt (fun z : ℂ => (1 : R) - z • a) (-a) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (1 : R)).sub ((hasDerivAt_id (0 : ℂ)).smul_const a)
    convert h using 1
    · rfl
    · simp
  have hcomp := hinv.comp_hasDerivAt (0 : ℂ) hlin
  have hval : (-ContinuousLinearMap.mulLeftRight ℂ R (1 : R) (1 : R)) (-a) = a := by
    simp [ContinuousLinearMap.mulLeftRight_apply]
  rw [hval] at hcomp
  exact hcomp

end AnalyticInverse

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Conjugation of bounded linear operators by a linear isometry equivalence `U : E ≃ₗᵢ[ℂ] F`,
bundled as a `ℂ`-algebra equivalence `(E →L[ℂ] E) ≃ₐ[ℂ] (F →L[ℂ] F)`. -/
def conjIsometry (U : E ≃ₗᵢ[ℂ] F) : (E →L[ℂ] E) ≃ₐ[ℂ] (F →L[ℂ] F) where
  toFun A := (U.toContinuousLinearEquiv : E →L[ℂ] F).comp
    (A.comp (U.symm.toContinuousLinearEquiv : F →L[ℂ] E))
  invFun B := (U.symm.toContinuousLinearEquiv : F →L[ℂ] E).comp
    (B.comp (U.toContinuousLinearEquiv : E →L[ℂ] F))
  left_inv A := by
    ext x
    simp
  right_inv B := by
    ext y
    simp
  map_mul' A₁ A₂ := by
    ext y
    simp
  map_add' A₁ A₂ := by
    ext y
    simp
  commutes' z := by
    ext y
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem conjIsometry_apply (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (y : F) :
    conjIsometry U A y = U (A (U.symm y)) := rfl

/-- Conjugation by a linear isometry equivalence preserves the operator norm. -/
theorem norm_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    ‖conjIsometry U A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y => ?_
    rw [conjIsometry_apply, U.norm_map]
    calc ‖A (U.symm y)‖ ≤ ‖A‖ * ‖U.symm y‖ := A.le_opNorm _
      _ = ‖A‖ * ‖y‖ := by rw [U.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    calc ‖A x‖ = ‖U (A (U.symm (U x)))‖ := by simp [U.norm_map]
      _ = ‖conjIsometry U A (U x)‖ := rfl
      _ ≤ ‖conjIsometry U A‖ * ‖U x‖ := (conjIsometry U A).le_opNorm _
      _ = ‖conjIsometry U A‖ * ‖x‖ := by rw [U.norm_map]

/-- Conjugation by a linear isometry equivalence preserves `resolventSet`. -/
theorem resolventSet_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    resolventSet ℂ (conjIsometry U A) = resolventSet ℂ A := by
  ext z
  change IsUnit (algebraMap ℂ (F →L[ℂ] F) z - conjIsometry U A) ↔
    IsUnit (algebraMap ℂ (E →L[ℂ] E) z - A)
  have h : algebraMap ℂ (F →L[ℂ] F) z - conjIsometry U A =
      conjIsometry U (algebraMap ℂ (E →L[ℂ] E) z - A) := by
    rw [map_sub, AlgEquiv.commutes]
  rw [h]
  constructor
  · intro hu
    simpa using hu.map (conjIsometry U).symm.toMonoidHom
  · intro hu
    exact hu.map (conjIsometry U).toMonoidHom

/-- Conjugation by a linear isometry equivalence commutes with `resolvent`. -/
theorem resolvent_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    resolvent (conjIsometry U A) z = conjIsometry U (resolvent A z) := by
  refine ringInverse_eq_of_mul_eq_one ?_ ?_
  · have h : algebraMap ℂ (F →L[ℂ] F) z - conjIsometry U A =
        conjIsometry U (algebraMap ℂ (E →L[ℂ] E) z - A) := by
      rw [map_sub, AlgEquiv.commutes]
    rw [h, ← map_mul, mul_resolvent_eq_one hz, map_one]
  · have h : algebraMap ℂ (F →L[ℂ] F) z - conjIsometry U A =
        conjIsometry U (algebraMap ℂ (E →L[ℂ] E) z - A) := by
      rw [map_sub, AlgEquiv.commutes]
    rw [h, ← map_mul, resolvent_mul_eq_one hz, map_one]

/-- Conjugation by a linear isometry equivalence preserves the norm of the resolvent. -/
theorem norm_resolvent_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    ‖resolvent (conjIsometry U A) z‖ = ‖resolvent A z‖ := by
  rw [resolvent_conjIsometry U A hz, norm_conjIsometry]

/-- Restriction of a bounded linear operator `A : E →L[ℂ] E` to an `A`-invariant submodule `W`. -/
noncomputable def restrictInvariant (A : E →L[ℂ] E) {W : Submodule ℂ E} (hW : ∀ x ∈ W, A x ∈ W) :
    W →L[ℂ] W :=
  LinearMap.mkContinuous (A.toLinearMap.restrict hW) ‖A‖ fun x => by
    change ‖A x.1‖ ≤ ‖A‖ * ‖x.1‖
    exact A.le_opNorm x.1

@[simp]
theorem restrictInvariant_apply (A : E →L[ℂ] E) {W : Submodule ℂ E}
    (hW : ∀ x ∈ W, A x ∈ W) (x : W) :
    (restrictInvariant A hW x : E) = A x := rfl

theorem norm_restrictInvariant_le (A : E →L[ℂ] E) {W : Submodule ℂ E}
    (hW : ∀ x ∈ W, A x ∈ W) :
    ‖restrictInvariant A hW‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem restrictInvariant_pow_apply (A : E →L[ℂ] E) {W : Submodule ℂ E}
    (hW : ∀ x ∈ W, A x ∈ W) (k : ℕ) (x : W) :
    ((restrictInvariant A hW ^ k) x : E) = (A ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      restrictInvariant_apply, ih]

/-- If `W` is a finite-dimensional `A`-invariant subspace and `z ∈ resolventSet ℂ A`, then `W` is
also invariant under `resolvent A z`. -/
theorem resolvent_mem_of_finiteDimensional_invariant (A : E →L[ℂ] E) {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    ∀ x ∈ W, resolvent A z x ∈ W := by
  let T : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) z - A
  have hTW : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    change z • x - A x ∈ W
    exact W.sub_mem (W.smul_mem z hx) (hW x hx)
  let TW : W →ₗ[ℂ] W := T.toLinearMap.restrict hTW
  have hinj : Function.Injective TW := by
    intro u v huv
    apply Subtype.ext
    have hEq : T u.1 = T v.1 := congrArg Subtype.val huv
    have hL := resolvent_mul_eq_one hz
    have h1 := congrArg (fun (L : E →L[ℂ] E) => L u.1) hL
    have h2 := congrArg (fun (L : E →L[ℂ] E) => L v.1) hL
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1 h2
    calc u.1 = resolvent A z (T u.1) := h1.symm
      _ = resolvent A z (T v.1) := by rw [hEq]
      _ = v.1 := h2
  have hsurj : Function.Surjective TW := LinearMap.injective_iff_surjective.mp hinj
  intro x hx
  obtain ⟨u, hu⟩ := hsurj ⟨x, hx⟩
  have hTu : T u.1 = x := congrArg Subtype.val hu
  have hL := resolvent_mul_eq_one hz
  have h1 := congrArg (fun (L : E →L[ℂ] E) => L u.1) hL
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
  rw [← hTu]
  change resolvent A z (T u.1) ∈ W
  rw [h1]
  exact u.2

/-- Restricting to a finite-dimensional `A`-invariant subspace preserves `resolventSet`. -/
theorem mem_resolventSet_restrictInvariant (A : E →L[ℂ] E) {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    z ∈ resolventSet ℂ (restrictInvariant A hW) := by
  have hRW := resolvent_mem_of_finiteDimensional_invariant A hW hz
  let RW : W →L[ℂ] W := restrictInvariant (resolvent A z) hRW
  refine ⟨⟨algebraMap ℂ (W →L[ℂ] W) z - restrictInvariant A hW, RW, ?_, ?_⟩, rfl⟩
  · ext x
    have h1 := congrArg (fun (L : E →L[ℂ] E) => L x.1) (mul_resolvent_eq_one hz)
    simpa [RW, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using h1
  · ext x
    have h1 := congrArg (fun (L : E →L[ℂ] E) => L x.1) (resolvent_mul_eq_one hz)
    simpa [RW, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using h1

/-- The resolvent of the restriction to a finite-dimensional invariant subspace agrees with the
restriction of the ambient resolvent. -/
theorem resolvent_restrictInvariant (A : E →L[ℂ] E) {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    resolvent (restrictInvariant A hW) z =
      restrictInvariant (resolvent A z)
        (resolvent_mem_of_finiteDimensional_invariant A hW hz) := by
  refine ringInverse_eq_of_mul_eq_one ?_ ?_
  · ext x
    have h1 := congrArg (fun (L : E →L[ℂ] E) => L x.1) (mul_resolvent_eq_one hz)
    simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using h1
  · ext x
    have h1 := congrArg (fun (L : E →L[ℂ] E) => L x.1) (resolvent_mul_eq_one hz)
    simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using h1

/-- The resolvent norm of a restriction to a finite-dimensional invariant subspace is bounded by
the ambient resolvent norm. -/
theorem norm_resolvent_restrictInvariant_le (A : E →L[ℂ] E) {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    ‖resolvent (restrictInvariant A hW) z‖ ≤ ‖resolvent A z‖ := by
  rw [resolvent_restrictInvariant A hW hz]
  exact norm_restrictInvariant_le (resolvent A z) _

/-- An eigenvalue of a bounded operator belongs to its spectrum. -/
theorem mem_spectrum_of_eigenvector (A : E →L[ℂ] E) {a : ℂ} {v : E}
    (hv : v ≠ 0) (hav : A v = a • v) : a ∈ spectrum ℂ A := by
  intro ha
  have hL := resolvent_mul_eq_one ha
  have h1 := congrArg (fun (L : E →L[ℂ] E) => L v) hL
  simp only [mul_apply_eq_comp, one_apply_eq_self,
    sub_apply, Algebra.algebraMap_eq_smul_one,
    smul_apply, hav, sub_self, map_zero] at h1
  exact hv h1.symm

end Operators

end ToeplitzSpectralValueJumps.Resolvent

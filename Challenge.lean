module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps

This challenge states the machine-checked refutation of Böttcher–Grudsky Conjecture 2.3
(*Linear Algebra Appl.* 351–352, 2002, p. 102), the sharp Laurent band span threshold `p + q = 3`
for half-line banded Toeplitz operators on `ℓ²(ℕ)`, and the exact hole-selection criterion for all
analytic polynomial Toeplitz operators `a(S)`.

## Scope and definition notes

- `Ell2Nat` is Mathlib's `lp (fun _ : ℕ => ℂ) 2`; `shiftOp` is the unilateral shift `S`,
  `backShiftOp` is its Hilbert adjoint `S†`, `toeplitzOp a` is the half-line banded Toeplitz
  operator for `a : ℤ →₀ ℂ`, and `toeplitzPolyOp p = Polynomial.aeval shiftOp p`.
- `spectrum`, `resolvent`, `IsCompactOperator`, `Submodule.starProjection`, `connectedComponentIn`,
  and `Metric.hausdorffDist` are Mathlib's standard definitions.
- Non-analytic general Laurent symbols of band span `p + q ≥ 3` are outside the scope of the
  single-hole iff characterization (proved for all analytic polynomial symbols `a : Polynomial ℂ`).
-/

@[expose] public section

namespace ToeplitzSpectralValueJumps

open scoped ComplexInnerProductSpace ENNReal InnerProductSpace

/-- The complex Hilbert space `ℓ²(ℕ)`, identified with the Hardy space `H²(𝔻)`. -/
abbrev Ell2Nat : Type := lp (fun _ : ℕ => ℂ) 2

/-- The first standard basis vector `e₀ ∈ ℓ²(ℕ)`, corresponding to `1 ∈ H²(𝔻)`. -/
noncomputable def e0 : Ell2Nat := lp.single 2 (0 : ℕ) (1 : ℂ)

/-- Underlying sequence map of the unilateral shift: `(S f) 0 = 0`, `(S f) (n + 1) = f n`. -/
def shiftFun (f : Ell2Nat) : Ell2Nat :=
  ⟨fun n => Nat.casesOn n 0 (fun m => f m), by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hf : Summable fun n : ℕ => ‖f n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff h2).1 (lp.memℓp f)
    refine (memℓp_gen_iff h2).2 ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_nat_add_iff 1).1 (by simpa using hf)⟩

/-- The unilateral shift `S : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)`, acting by `(S f) 0 = 0` and `(S f) (n + 1) = f n`. -/
noncomputable def shiftOp : Ell2Nat →L[ℂ] Ell2Nat :=
  LinearMap.mkContinuous
    ({ toFun := shiftFun
       map_add' := fun f g => lp.ext <| funext fun n => by
         change shiftFun (f + g) n = shiftFun f n + shiftFun g n
         cases n <;> simp [shiftFun]
       map_smul' := fun c f => lp.ext <| funext fun n => by
         change shiftFun (c • f) n = c * shiftFun f n
         cases n <;> simp [shiftFun] } : Ell2Nat →ₗ[ℂ] Ell2Nat)
    1 (fun f => by
      have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm : ∀ g : Ell2Nat, ‖g‖ ^ 2 = ∑' n : ℕ, ‖g n‖ ^ 2 := fun g => by
        rw [lp.norm_eq_tsum_rpow h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hnn : 0 ≤ ∑' n : ℕ, ‖g n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      have hsq : ‖shiftFun f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [hnorm (shiftFun f), hnorm f]
        have hs : Summable fun n : ℕ => ‖shiftFun f n‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff h2).1 (lp.memℓp (shiftFun f))
        rw [hs.tsum_eq_zero_add]
        simp [shiftFun]
      rw [one_mul]
      change ‖shiftFun f‖ ≤ ‖f‖
      nlinarith [norm_nonneg (shiftFun f), norm_nonneg f])

/-- The backward shift `S† : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)`, defined as the Hilbert adjoint of `shiftOp`. -/
noncomputable def backShiftOp : Ell2Nat →L[ℂ] Ell2Nat :=
  ContinuousLinearMap.adjoint shiftOp

/-- Integer shift powers for half-line Toeplitz operators: `S^k` for `k ≥ 0` and `(S†)^(-k)` for
`k < 0`. -/
noncomputable def shiftPow (k : ℤ) : Ell2Nat →L[ℂ] Ell2Nat :=
  if 0 ≤ k then shiftOp ^ k.toNat else backShiftOp ^ (-k).toNat

/-- The half-line banded Toeplitz operator `T(a) = ∑ₖ aₖ S^{(k)}` attached to a Laurent polynomial
symbol `a : ℤ →₀ ℂ`. Its matrix entry `(m, n)` is `a(m - n)`. -/
noncomputable def toeplitzOp (a : ℤ →₀ ℂ) : Ell2Nat →L[ℂ] Ell2Nat :=
  a.sum fun k c => c • shiftPow k

/-- Bandwidth bound: the Laurent symbol `a` is supported in `[-p, q]`, giving band span `p + q`. -/
def laurentBandBound (a : ℤ →₀ ℂ) (p q : ℕ) : Prop :=
  ∀ k ∈ a.support, -(p : ℤ) ≤ k ∧ k ≤ (q : ℤ)

/-- Embed an analytic polynomial `p : Polynomial ℂ` as a Laurent symbol supported on `ℕ ⊆ ℤ`. -/
noncomputable def laurentOfPoly (p : Polynomial ℂ) : ℤ →₀ ℂ :=
  p.sum fun n c => Finsupp.single (n : ℤ) c

/-- The analytic Toeplitz operator `a(S)` for a polynomial symbol `a : Polynomial ℂ`. -/
noncomputable def toeplitzPolyOp (p : Polynomial ℂ) : Ell2Nat →L[ℂ] Ell2Nat :=
  Polynomial.aeval shiftOp p

/-- The Böttcher–Grudsky transfer operator `C (A - λI)⁻¹ B`, using Mathlib's sign convention
`resolvent A λ = (λI - A)⁻¹ʳ = -(A - λI)⁻¹ʳ`. -/
noncomputable def transferOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) (lam : ℂ) : H →L[ℂ] H :=
  C.comp ((-resolvent A lam).comp B)

/-- Open-ball structured spectral value set `U_<(ε) = ⋃_{‖Δ‖ < ε} σ(A + B Δ C)`. -/
def spectralValueSetOpen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) (ε : ℝ) : Set ℂ :=
  ⋃ (Δ : H →L[ℂ] H) (_ : ‖Δ‖ < ε), spectrum ℂ (A + B.comp (Δ.comp C))

/-- Closed-ball structured spectral value set `U_≤(ε) = ⋃_{‖Δ‖ ≤ ε} σ(A + B Δ C)`. -/
def spectralValueSetClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) (ε : ℝ) : Set ℂ :=
  ⋃ (Δ : H →L[ℂ] H) (_ : ‖Δ‖ ≤ ε), spectrum ℂ (A + B.comp (Δ.comp C))

/-- Böttcher–Grudsky Conjecture 2.3 property for a triple `(A, B, C)`: on every connected
component of the resolvent set `(σ(A))ᶜ`, if `λ ↦ ‖C (A - λI)⁻¹ B‖` is constant on some nonempty
open disk in that component, then `C (A - λI)⁻¹ B` vanishes identically on that component. -/
def SatisfiesBGConjecture23 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) : Prop :=
  ∀ (lam₀ : ℂ) (r : ℝ), 0 < r → Metric.ball lam₀ r ⊆ (spectrum ℂ A)ᶜ →
    (∃ M : ℝ, ∀ lam ∈ Metric.ball lam₀ r, ‖transferOp A B C lam‖ = M) →
    ∀ lam ∈ connectedComponentIn (spectrum ℂ A)ᶜ lam₀, transferOp A B C lam = 0

/-- Rank-one operator `f ↦ L(f) • u`. -/
noncomputable def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (L : H →L[ℂ] ℂ) : H →L[ℂ] H :=
  L.smulRight u

/-- Orthogonal projection onto the line `ℂ ∙ v` (`0` if `v = 0`). -/
noncomputable def projOnVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) : H →L[ℂ] H :=
  rankOneOp v ((‖v‖ ^ 2 : ℂ)⁻¹ • InnerProductSpace.toDual ℂ H v)

/-- Orthogonal projection onto `ℂ ∙ e₀` in `ℓ²(ℕ)`: `projE0 f = f 0 • e₀`. -/
noncomputable def projE0 : Ell2Nat →L[ℂ] Ell2Nat :=
  projOnVec e0

/-- The cubic analytic polynomial `a(z) = (z + 11/10)^3 + (z + 11/10)/16`. -/
noncomputable def cubicPoly : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C (11 / 10 : ℂ)) ^ 3 +
    Polynomial.C (1 / 16 : ℂ) * (Polynomial.X + Polynomial.C (11 / 10 : ℂ))

/-- The spectrum `K = σ(a(S)) = a(closedBall 0 1)` of the cubic Toeplitz operator. -/
def cubicSpec : Set ℂ :=
  spectrum ℂ (toeplitzPolyOp cubicPoly)

/-- Upper-envelope profile `y² = loopProfile(x)` of the Jordan loop `J` on `[-5/32, 1/32]`. -/
noncomputable def loopProfile (x : ℝ) : ℝ :=
  (4 / 3 * (1 / 32 - x)) * (1 / 4 - 4 / 3 * (1 / 32 - x)) ^ 2

/-- The bounded interior `D_J` of the Jordan loop `J ⊆ cubicSpec` enclosing `0`. -/
def loopInterior : Set ℂ :=
  {w : ℂ | -5 / 32 < w.re ∧ w.re < 1 / 32 ∧ w.im ^ 2 < loopProfile w.re}

/-- Compatibility of the Laurent and polynomial Toeplitz definitions: `T(laurentOfPoly p) = p(S)`. -/
theorem toeplitzOp_laurentOfPoly (p : Polynomial ℂ) :
    toeplitzOp (laurentOfPoly p) = toeplitzPolyOp p := by
  sorry

/-- Spectral mapping for analytic polynomial Toeplitz operators: `σ(p(S)) = p(closedBall 0 1)`. -/
theorem spectrum_toeplitzPolyOp (p : Polynomial ℂ) :
    spectrum ℂ (toeplitzPolyOp p) = (fun z => p.eval z) '' Metric.closedBall (0 : ℂ) 1 := by
  sorry

/-- **Böttcher–Grudsky Theorem 2.1**: on any complete complex Hilbert space, if `(σ(A))ᶜ` is
connected and at least one of `B, C` is compact, then `(A, B, C)` satisfies Conjecture 2.3. -/
theorem satisfiesBGConjecture23_of_isConnected_resolventSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B C : H →L[ℂ] H)
    (hcomp : IsCompactOperator B ∨ IsCompactOperator C)
    (hconn : IsConnected (spectrum ℂ A)ᶜ) :
    SatisfiesBGConjecture23 A B C := by
  sorry

/-- **Counterexample to Böttcher–Grudsky Conjecture 2.3 and exact spectral value set jump**:
for `a(z) = (z + 11/10)^3 + (z + 11/10)/16` (Laurent band span `3`), there exist rank-one compact
channels `B = projE0`, `C = rankOneOp e0 L` whose transfer operator equals `1_{D_J} • projE0` on
`cubicSpecᶜ`, refuting Conjecture 2.3 and making `U_<(ε)` and `U_≤(ε)` jump from `K` to `K ∪ D_J`
at `ε = 1` with Hausdorff distance at least `1 / 1000`. -/
theorem cubic_bgConjecture23_counterexample :
    laurentBandBound (laurentOfPoly cubicPoly) 0 3 ∧
    ∃ L : Ell2Nat →L[ℂ] ℂ,
      let B : Ell2Nat →L[ℂ] Ell2Nat := projE0
      let C : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 L
      IsCompactOperator B ∧
      IsCompactOperator C ∧
      (∀ lam ∈ cubicSpecᶜ,
        transferOp (toeplitzPolyOp cubicPoly) B C lam =
          Set.indicator loopInterior (fun _ => (1 : ℂ)) lam • projE0) ∧
      ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) B C ∧
      ((∀ ε : ℝ, 0 < ε → ε < 1 →
        spectralValueSetOpen (toeplitzPolyOp cubicPoly) B C ε = cubicSpec ∧
        spectralValueSetClosed (toeplitzPolyOp cubicPoly) B C ε = cubicSpec) ∧
      (spectralValueSetOpen (toeplitzPolyOp cubicPoly) B C 1 = cubicSpec ∧
        spectralValueSetClosed (toeplitzPolyOp cubicPoly) B C 1 =
          cubicSpec ∪ loopInterior) ∧
      (∀ ε : ℝ, 1 < ε →
        spectralValueSetOpen (toeplitzPolyOp cubicPoly) B C ε =
          cubicSpec ∪ loopInterior ∧
        spectralValueSetClosed (toeplitzPolyOp cubicPoly) B C ε =
          cubicSpec ∪ loopInterior)) ∧
      (1 / 1000 : ℝ) ≤ Metric.hausdorffDist cubicSpec (cubicSpec ∪ loopInterior) ∧
      IsCompact cubicSpec ∧
      IsCompact (cubicSpec ∪ loopInterior) := by
  sorry

/-- **Orthogonal-projection realization of the cubic counterexample**: there exists a nonzero vector
`v ⊥ e₀` such that the rank-one orthogonal projections `B = P_{e₀}` and `C = P_v` are compact,
satisfy `‖C (a(S) - λI)⁻¹ B‖ = 1_{D_J}(λ) / ‖v‖` on `cubicSpecᶜ`, violate Conjecture 2.3, and make
`U_<(ε)` and `U_≤(ε)` jump from `K` to `K ∪ D_J` at threshold `‖v‖`. -/
theorem cubic_orthogonalProjection_counterexample :
    ∃ v : Ell2Nat,
      v ≠ 0 ∧
      ⟪v, e0⟫_ℂ = 0 ∧
      let B : Ell2Nat →L[ℂ] Ell2Nat := (Submodule.span ℂ ({e0} : Set Ell2Nat)).starProjection
      let C : Ell2Nat →L[ℂ] Ell2Nat := (Submodule.span ℂ ({v} : Set Ell2Nat)).starProjection
      IsCompactOperator B ∧
      IsCompactOperator C ∧
      (∀ lam ∈ cubicSpecᶜ,
        ‖transferOp (toeplitzPolyOp cubicPoly) B C lam‖ =
          Set.indicator loopInterior (fun _ => (‖v‖)⁻¹) lam) ∧
      ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) B C ∧
      (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
        lam ∈ spectralValueSetOpen (toeplitzPolyOp cubicPoly) B C ε ↔
          lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖v‖ < ε)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ lam : ℂ,
        lam ∈ spectralValueSetClosed (toeplitzPolyOp cubicPoly) B C ε ↔
          lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖v‖ ≤ ε)) := by
  sorry

/-- Every banded half-line Toeplitz operator `T(a)` with Laurent support in `[-p, q]` and band
span `p + q ≤ 2` has connected resolvent set. -/
theorem isConnected_resolventSet_of_bandSpan_le_two {a : ℤ →₀ ℂ} {p q : ℕ}
    (ha : laurentBandBound a p q) (hpq : p + q ≤ 2) :
    IsConnected (spectrum ℂ (toeplitzOp a))ᶜ := by
  sorry

/-- Every banded half-line Toeplitz operator `T(a)` with Laurent band span `p + q ≤ 2` satisfies
Böttcher–Grudsky Conjecture 2.3 for all bounded channels `(B, C)` with at least one compact member. -/
theorem satisfiesBGConjecture23_of_bandSpan_le_two {a : ℤ →₀ ℂ} {p q : ℕ}
    (ha : laurentBandBound a p q) (hpq : p + q ≤ 2)
    (B C : Ell2Nat →L[ℂ] Ell2Nat) (hcomp : IsCompactOperator B ∨ IsCompactOperator C) :
    SatisfiesBGConjecture23 (toeplitzOp a) B C := by
  sorry

/-- Exactness of band span `3`: no Laurent window `[-p, q]` of band span `p + q ≤ 2` contains the
counterexample symbol `laurentOfPoly cubicPoly`. -/
theorem three_le_bandSpan_cubicPoly {p q : ℕ}
    (hb : laurentBandBound (laurentOfPoly cubicPoly) p q) : 3 ≤ p + q := by
  sorry

/-- **Single-hole selection for analytic polynomial Toeplitz operators**: for every complex
polynomial `a` and every bounded connected component `G` of `(σ(a(S)))ᶜ`, there exist rank-one
compact channels `B = projE0` and `C = rankOneOp e0 L` with `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`
on `(σ(a(S)))ᶜ`. -/
theorem exists_rankOne_compact_hole_selector (a : Polynomial ℂ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀)) :
    ∃ L : Ell2Nat →L[ℂ] ℂ,
      let B : Ell2Nat →L[ℂ] Ell2Nat := projE0
      let C : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 L
      IsCompactOperator B ∧ IsCompactOperator C ∧
      ∀ lam ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
        transferOp (toeplitzPolyOp a) B C lam =
          (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀).indicator (fun _ => (1 : ℂ)) lam •
            projE0 := by
  sorry

/-- **Exact criterion for analytic polynomial Toeplitz operators**: compact channels violating
Böttcher–Grudsky Conjecture 2.3 exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected. -/
theorem exists_compact_counterexample_iff_not_isConnected_resolventSet (a : Polynomial ℂ) :
    (∃ B C : Ell2Nat →L[ℂ] Ell2Nat,
      (IsCompactOperator B ∨ IsCompactOperator C) ∧
      ¬ SatisfiesBGConjecture23 (toeplitzPolyOp a) B C) ↔
    ¬ IsConnected (spectrum ℂ (toeplitzPolyOp a))ᶜ := by
  sorry

end ToeplitzSpectralValueJumps

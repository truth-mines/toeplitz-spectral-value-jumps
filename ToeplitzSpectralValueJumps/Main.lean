module

public import ToeplitzSpectralValueJumps.CubicCounterexample
public import ToeplitzSpectralValueJumps.ConnectedResolvent
public import ToeplitzSpectralValueJumps.HoleSelection

/-!
# Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps

This module proves the headline theorems matching `Challenge.lean`:

1. **`cubic_bgConjecture23_counterexample`** and **`cubic_orthogonalProjection_counterexample`**:
   For the cubic polynomial `a(z) = (z + 11/10)^3 + (z + 11/10)/16` of Laurent band span `3`,
   rank-one compact channels `B = P_{e₀}`, `C = rankOneOp e0 L` (and orthogonal projections
   `P_{e₀}`, `P_v` with `v ⊥ e₀`) produce a positive locally constant transfer norm on the bounded
   resolvent component containing `0`, disproving Böttcher–Grudsky Conjecture 2.3. The structured
   spectral value sets `U_<(ε)` and `U_≤(ε)` jump from `K` to `K ∪ D_J` at one feedback threshold
   with Hausdorff distance at least `1 / 1000`.
2. **`three_le_bandSpan_cubicPoly`** (together with `isConnected_resolventSet_of_bandSpan_le_two`
   and `satisfiesBGConjecture23_of_bandSpan_le_two`):
   Every banded half-line Toeplitz operator `T(a)` whose Laurent symbol is supported in `[-p, q]`
   with band span `p + q ≤ 2` has connected resolvent set and satisfies Böttcher–Grudsky
   Conjecture 2.3 for all compact-channel pairs `(B, C)`, whereas band span `3` admits a
   rank-one compact counterexample.
3. **`exists_rankOne_compact_hole_selector`** and
   **`exists_compact_counterexample_iff_not_isConnected_resolventSet`**:
   For every complex polynomial `a : Polynomial ℂ` and every bounded connected component `G` of
   `(σ(a(S)))ᶜ`, there exist rank-one compact channels with `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}`
   on `(σ(a(S)))ᶜ`. Consequently, compact channels violating Conjecture 2.3 exist for `a(S)` if
   and only if `(σ(a(S)))ᶜ` is disconnected.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ToeplitzSpectralValueJumps

/-! ## Exact Laurent band span of the cubic counterexample -/

/-- The cubic symbol `a(z) = (z + 11/10)^3 + (z + 11/10)/16` has Laurent support inside `[0, 3]`. -/
theorem laurentBandBound_cubicPoly :
    laurentBandBound (laurentOfPoly cubicPoly) 0 3 := by
  intro k hk
  have h := laurentBandBound_laurentOfPoly cubicPoly k hk
  have hdeg := cubicPoly_natDegree_le
  omega

/-- Exactness of band span `3`: no Laurent window `[-p, q]` of band span `p + q ≤ 2` contains the
counterexample symbol `laurentOfPoly cubicPoly`. -/
theorem three_le_bandSpan_cubicPoly {p q : ℕ}
    (hb : laurentBandBound (laurentOfPoly cubicPoly) p q) : 3 ≤ p + q := by
  by_contra hlt
  have hle : p + q ≤ 2 := by omega
  have hsat := satisfiesBGConjecture23_of_bandSpan_le_two hb hle cubicB cubicC
    (Or.inl isCompactOperator_cubicB)
  rw [toeplitzOp_laurentOfPoly] at hsat
  exact not_satisfiesBGConjecture23_cubic hsat

/-! ## Bundled flagship theorems -/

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
      IsCompact (cubicSpec ∪ loopInterior) :=
  ⟨laurentBandBound_cubicPoly, cubicFunctional, isCompactOperator_cubicB, isCompactOperator_cubicC,
    fun _ hlam => transferOp_cubic_eq hlam, not_satisfiesBGConjecture23_cubic,
    spectralValueSets_cubic_table, hausdorffDist_cubic_jump_ge, isCompact_cubicSpec,
    isCompact_cubicSpec_union_loopInterior⟩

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
  refine ⟨cubicRieszVec, cubicRieszVec_ne_zero, inner_cubicRieszVec_e0, ?_⟩
  have hB : (Submodule.span ℂ ({e0} : Set Ell2Nat)).starProjection = cubicB :=
    (projOnVec_eq_starProjection e0).symm
  have hC : (Submodule.span ℂ ({cubicRieszVec} : Set Ell2Nat)).starProjection = cubicCProj :=
    (projOnVec_eq_starProjection cubicRieszVec).symm
  dsimp only
  rw [hB, hC]
  exact ⟨isCompactOperator_cubicB, isCompactOperator_cubicCProj,
    fun _ hlam => norm_transferOp_cubicProj_eq hlam, not_satisfiesBGConjecture23_cubicProj,
    fun _ hε => mem_spectralValueSetOpen_cubicProj_iff hε,
    fun _ hε => mem_spectralValueSetClosed_cubicProj_iff hε⟩

end ToeplitzSpectralValueJumps

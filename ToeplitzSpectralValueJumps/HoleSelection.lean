module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import ToeplitzSpectralValueJumps.ConnectedResolvent

/-!
# Bounded Resolvent Holes and Exact Criterion for Analytic Polynomial Toeplitz Operators

This file proves the general hole-selection theorem and exact characterization for analytic
polynomial Toeplitz operators `a(S) = toeplitzPolyOp a` on `ℓ²(ℕ)`:

* `exists_rankOne_compact_hole_selector`: for every `a : Polynomial ℂ` and every bounded
  connected component `G = connectedComponentIn (σ(a(S)))ᶜ lam₀` of the resolvent set, there exist
  rank-one (hence compact) operators `B = projE0` and `C = rankOneOp e0 L` such that
  `C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}` for all `λ ∈ (σ(a(S)))ᶜ`.
* `not_satisfiesBGConjecture23_of_hole_selector`: this triple `(a(S), B, C)` violates
  Böttcher–Grudsky Conjecture 2.3.
* `exists_compact_counterexample_iff_not_isConnected_resolventSet`: combined with Theorem 2.1
  (`satisfiesBGConjecture23_of_isConnected_resolventSet`), compact channels violating Conjecture 2.3
  exist for `a(S)` if and only if `(σ(a(S)))ᶜ` is disconnected.

The proof has four elementary parts:
1. Open mapping for polynomials gives `∂G ⊆ a(𝕊¹)` and a positive diameter lower bound on `∂G`.
2. Rectangular-grid Cauchy integration on `G` bounds `‖∑_{λ_j ∈ G} c_j‖` by a constant multiple of
   `∫₀^{2π} ‖F(a(e^{it}))‖ · ‖(d/dt) a(e^{it})‖ dt`.
3. `ℓ¹`-convolution inversion for polynomials root-free on `closedBall 0 1` shows
   `(a(S) - λI)⁻¹ e₀ ∈ ℓ¹(ℕ)`, yielding radial boundary limits and Parseval's identity on `𝕋`.
4. Cauchy–Schwarz on `[0, 2π]`, continuous linear extension (`LinearMap.extendOfNorm`), and
   orthogonal projection onto the closed resolvent span produce the bounded functional `L`.
-/

@[expose] public section

open scoped ComplexInnerProductSpace ENNReal

namespace ToeplitzSpectralValueJumps

/-! ## Part 1: Boundary geometry of bounded resolvent components -/

section HoleGeometry

private theorem isOpen_resolvent_component (A : Ell2Nat →L[ℂ] Ell2Nat) (lam₀ : ℂ) :
    IsOpen (connectedComponentIn (spectrum ℂ A)ᶜ lam₀) :=
  (spectrum.isClosed A).isOpen_compl.connectedComponentIn

private theorem frontier_resolvent_component_subset (A : Ell2Nat →L[ℂ] Ell2Nat) (lam₀ : ℂ) :
    frontier (connectedComponentIn (spectrum ℂ A)ᶜ lam₀) ⊆ spectrum ℂ A := by
  set G := connectedComponentIn (spectrum ℂ A)ᶜ lam₀
  have hG_open : IsOpen G := isOpen_resolvent_component A lam₀
  intro w hw
  by_contra hw_compl
  have hw_mem_compl : w ∈ (spectrum ℂ A)ᶜ := hw_compl
  have hw_cl : w ∈ closure G := hw.1
  have hw_not_G : w ∉ G := by
    rw [← hG_open.interior_eq]
    exact hw.2
  set H := connectedComponentIn (spectrum ℂ A)ᶜ w
  have hH_open : IsOpen H := isOpen_resolvent_component A w
  have hw_H : w ∈ H := mem_connectedComponentIn hw_mem_compl
  obtain ⟨y, hy_H, hy_G⟩ := mem_closure_iff.1 hw_cl H hH_open hw_H
  have hHG : H = G :=
    (connectedComponentIn_eq hy_H).trans (connectedComponentIn_eq hy_G).symm
  exact hw_not_G (hHG ▸ hw_H)

private theorem poly_natDegree_ne_zero_of_bounded_hole (a : Polynomial ℂ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀)) :
    a.natDegree ≠ 0 := by
  intro hdeg
  have hconn : IsConnected (spectrum ℂ (toeplitzPolyOp a))ᶜ :=
    isConnected_resolventSet_poly_deg_le_two a (by omega)
  have hEq : connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀ =
      (spectrum ℂ (toeplitzPolyOp a))ᶜ :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hlam₀ Set.Subset.rfl)
  rw [hEq] at hG_bdd
  obtain ⟨R, hR⟩ := hG_bdd.subset_closedBall (0 : ℂ)
  let M : ℝ := max R ‖toeplitzPolyOp a‖ + 1
  have hM_gt_R : R < M := by dsimp [M]; linarith [le_max_left R ‖toeplitzPolyOp a‖]
  have hM_gt_A : ‖toeplitzPolyOp a‖ < M := by
    dsimp [M]; linarith [le_max_right R ‖toeplitzPolyOp a‖]
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]; linarith [norm_nonneg (toeplitzPolyOp a), le_max_right R ‖toeplitzPolyOp a‖]
  have hz_not_spec : (M : ℂ) ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ := by
    intro hmem
    have hle := spectrum.subset_closedBall_norm (toeplitzPolyOp a) hmem
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hM_nonneg]
      at hle
    linarith
  have hz_ball := hR hz_not_spec
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hM_nonneg]
    at hz_ball
  linarith

private theorem frontier_hole_subset_poly_sphere (a : Polynomial ℂ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀)) :
    frontier (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀) ⊆
      a.eval '' Metric.sphere (0 : ℂ) 1 := by
  set G := connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀
  have hdeg : a.natDegree ≠ 0 := poly_natDegree_ne_zero_of_bounded_hole a hlam₀ hG_bdd
  let U : Set ℂ := a.eval '' Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U :=
    (Polynomial.isOpenQuotientMap_eval a hdeg).isOpenMap _ Metric.isOpen_ball
  have hU_sub : U ⊆ spectrum ℂ (toeplitzPolyOp a) := by
    rw [spectrum_toeplitzPolyOp]
    exact Set.image_mono Metric.ball_subset_closedBall
  have hU_disj_G : Disjoint U G := by
    refine Set.disjoint_left.2 fun x hxU hxG => ?_
    exact connectedComponentIn_subset _ _ hxG (hU_sub hxU)
  have hU_disj_cl : Disjoint U (closure G) := hU_disj_G.closure_right hU_open
  intro w hw
  have hw_spec : w ∈ spectrum ℂ (toeplitzPolyOp a) := frontier_resolvent_component_subset _ _ hw
  rw [spectrum_toeplitzPolyOp] at hw_spec
  rcases hw_spec with ⟨z, hz_cb, rfl⟩
  have hz_not_ball : z ∉ Metric.ball (0 : ℂ) 1 := by
    intro hz_ball
    exact Set.disjoint_left.1 hU_disj_cl ⟨z, hz_ball, rfl⟩ hw.1
  rw [Metric.mem_closedBall, dist_zero_right] at hz_cb
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hz_not_ball
  refine ⟨z, ?_, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact le_antisymm hz_cb hz_not_ball

/-- Every point of `ℂ` lies at distance at least `2 * δ₀` from some point of `a(𝕊¹)`, where
`2 * δ₀` is the radius of a disk around `lam₀` inside `G`. -/
private theorem exists_diam_frontier_ge (a : Polynomial ℂ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q : ℂ, ∃ p ∈ a.eval '' Metric.sphere (0 : ℂ) 1, 2 * δ₀ ≤ ‖p - q‖ := by
  set G := connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀
  have hG_open : IsOpen G := isOpen_resolvent_component _ lam₀
  have hlam₀_G : lam₀ ∈ G := mem_connectedComponentIn hlam₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hG_open lam₀ hlam₀_G
  obtain ⟨R, hR_sub⟩ := hG_bdd.subset_closedBall lam₀
  have hray : ∀ dir : ℂ, ‖dir‖ = 1 → ∃ t : ℝ, r ≤ t ∧ lam₀ + (t : ℂ) * dir ∈ frontier G := by
    intro dir hdir
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ lam₀ + (t : ℂ) * dir ∉ G}
    let R0 : ℝ := max R 0 + 1
    have hR0_pos : 0 ≤ R0 := by dsimp [R0]; linarith [le_max_right R 0]
    have hR0_mem : R0 ∈ S := by
      refine ⟨hR0_pos, fun hmem => ?_⟩
      have hle := hR_sub hmem
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hdir, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hR0_pos] at hle
      dsimp [R0] at hle
      linarith [le_max_left R 0]
    have hS_ne : S.Nonempty := ⟨R0, hR0_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    let t0 : ℝ := sInf S
    have hr_le_t0 : r ≤ t0 := by
      refine le_csInf hS_ne fun t ht => ?_
      by_contra hlt
      push Not at hlt
      have hdist : dist (lam₀ + (t : ℂ) * dir) lam₀ < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hdir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        exact hlt
      exact ht.2 (hr_sub hdist)
    have ht0_not_G : lam₀ + (t0 : ℂ) * dir ∉ G := by
      intro hmem
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hG_open _ hmem
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t0 < t0 + δ by linarith)
      have ht0_le_t : t0 ≤ t := csInf_le hS_bdd htS
      have hdist : dist (lam₀ + (t : ℂ) * dir) (lam₀ + (t0 : ℂ) * dir) < δ := by
        rw [dist_eq_norm]
        have hsub : (lam₀ + (t : ℂ) * dir) - (lam₀ + (t0 : ℂ) * dir) = ((t - t0 : ℝ) : ℂ) * dir := by
          push_cast; ring
        rw [hsub, norm_mul, hdir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 ht0_le_t)]
        linarith
      exact htS.2 (hδ_sub hdist)
    have ht0_cl : lam₀ + (t0 : ℂ) * dir ∈ closure G := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (r / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
      have hδ_le_r : δ ≤ r / 2 := min_le_right _ _
      have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      let s : ℝ := t0 - δ
      have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
      have hs_lt : s < t0 := by dsimp [s]; linarith
      have hs_not_S : s ∉ S := notMem_of_lt_csInf hs_lt hS_bdd
      have hs_mem_G : lam₀ + (s : ℂ) * dir ∈ G := by
        by_contra hnot
        exact hs_not_S ⟨hs_nonneg, hnot⟩
      refine ⟨lam₀ + (s : ℂ) * dir, hs_mem_G, ?_⟩
      rw [dist_eq_norm]
      have hsub : (lam₀ + (t0 : ℂ) * dir) - (lam₀ + (s : ℂ) * dir) = ((δ : ℝ) : ℂ) * dir := by
        dsimp [s]; push_cast; ring
      rw [hsub, norm_mul, hdir, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt_ε
    refine ⟨t0, hr_le_t0, ht0_cl, ?_⟩
    rw [hG_open.interior_eq]
    exact ht0_not_G
  obtain ⟨t1, ht1_ge, hp1_fr⟩ := hray 1 (by simp)
  obtain ⟨t2, ht2_ge, hp2_fr⟩ := hray (-1) (by simp)
  have hfr_sub := frontier_hole_subset_poly_sphere a hlam₀ hG_bdd
  have hp1_S : lam₀ + (t1 : ℂ) * 1 ∈ a.eval '' Metric.sphere (0 : ℂ) 1 := hfr_sub hp1_fr
  have hp2_S : lam₀ + (t2 : ℂ) * (-1) ∈ a.eval '' Metric.sphere (0 : ℂ) 1 := hfr_sub hp2_fr
  refine ⟨r / 2, half_pos hr_pos, fun q => ?_⟩
  have hdist : 2 * r ≤ ‖(lam₀ + (t1 : ℂ) * 1) - (lam₀ + (t2 : ℂ) * (-1))‖ := by
    have hdiff : (lam₀ + (t1 : ℂ) * 1) - (lam₀ + (t2 : ℂ) * (-1)) = ((t1 + t2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have htri : ‖(lam₀ + (t1 : ℂ) * 1) - (lam₀ + (t2 : ℂ) * (-1))‖ ≤
      ‖(lam₀ + (t1 : ℂ) * 1) - q‖ + ‖(lam₀ + (t2 : ℂ) * (-1)) - q‖ := by
    calc
      ‖(lam₀ + (t1 : ℂ) * 1) - (lam₀ + (t2 : ℂ) * (-1))‖
          = ‖((lam₀ + (t1 : ℂ) * 1) - q) - ((lam₀ + (t2 : ℂ) * (-1)) - q)‖ := by ring_nf
      _ ≤ ‖(lam₀ + (t1 : ℂ) * 1) - q‖ + ‖(lam₀ + (t2 : ℂ) * (-1)) - q‖ := norm_sub_le _ _
  by_cases h1 : r ≤ ‖(lam₀ + (t1 : ℂ) * 1) - q‖
  · exact ⟨_, hp1_S, by linarith⟩
  · exact ⟨_, hp2_S, by linarith⟩

end HoleGeometry

/-! ## Part 2: Rectangular-grid Cauchy estimate -/

section RectangularGrid

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[x₁, x₂] × [y₁, y₂]`. -/
private noncomputable def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x in x₁..x₂, f (↑x + ↑y₁ * Complex.I)) -
  (∫ x in x₁..x₂, f (↑x + ↑y₂ * Complex.I)) +
  Complex.I * (∫ y in y₁..y₂, f (↑x₂ + ↑y * Complex.I)) -
  Complex.I * (∫ y in y₁..y₂, f (↑x₁ + ↑y * Complex.I))

private theorem rectInt_inv_sub_eq_zero_of_notMem {lam : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hnot : ¬ (x₁ ≤ lam.re ∧ lam.re ≤ x₂ ∧ y₁ ≤ lam.im ∧ lam.im ≤ y₂)) :
    rectInt (fun w => (w - lam)⁻¹) x₁ x₂ y₁ y₂ = 0 := by
  let z : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I
  let w : ℂ := (x₂ : ℂ) + (y₂ : ℂ) * Complex.I
  have hz_re : z.re = x₁ := by simp [z]
  have hz_im : z.im = y₁ := by simp [z]
  have hw_re : w.re = x₂ := by simp [w]
  have hw_im : w.im = y₂ := by simp [w]
  have hdiff : DifferentiableOn ℂ (fun u => (u - lam)⁻¹)
      (Complex.reProdIm (Set.uIcc z.re w.re) (Set.uIcc z.im w.im)) := by
    intro u hu
    rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le] at hu
    have hne : u - lam ≠ 0 := by
      intro h0
      have hEq : u = lam := sub_eq_zero.1 h0
      subst hEq
      exact hnot ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2⟩
    exact ((differentiableAt_id.sub (differentiableAt_const lam)).inv hne).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun u => (u - lam)⁻¹) z w hdiff
  simpa [rectInt, hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using h

private theorem rectInt_inv_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectInt (fun w => w⁻¹) a b c d = 2 * Real.pi * Complex.I := by
  have h_bot : ∫ x in a..b, ((x : ℂ) + (c : ℂ) * Complex.I)⁻¹ =
      Complex.log ((b : ℂ) + (c : ℂ) * Complex.I) - Complex.log ((a : ℂ) + (c : ℂ) * Complex.I) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + (c : ℂ) * Complex.I))
          (((x : ℂ) + (c : ℂ) * Complex.I)⁻¹) x := by
      intro x _
      have hslit : (x : ℂ) + (c : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hc.ne])
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (c : ℂ) * Complex.I) 1 x :=
        Complex.ofRealCLM.hasDerivAt.add_const _
      simpa [one_div] using h1.clog_real hslit
    have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (c : ℂ) * Complex.I)⁻¹)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      have hne : (x : ℂ) + (c : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        exact hc.ne him
      exact (ContinuousAt.inv₀
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const) hne).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h_top : ∫ x in a..b, ((x : ℂ) + (d : ℂ) * Complex.I)⁻¹ =
      Complex.log ((b : ℂ) + (d : ℂ) * Complex.I) - Complex.log ((a : ℂ) + (d : ℂ) * Complex.I) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + (d : ℂ) * Complex.I))
          (((x : ℂ) + (d : ℂ) * Complex.I)⁻¹) x := by
      intro x _
      have hslit : (x : ℂ) + (d : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hd.ne'])
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (d : ℂ) * Complex.I) 1 x :=
        Complex.ofRealCLM.hasDerivAt.add_const _
      simpa [one_div] using h1.clog_real hslit
    have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (d : ℂ) * Complex.I)⁻¹)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      have hne : (x : ℂ) + (d : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        exact hd.ne' him
      exact (ContinuousAt.inv₀
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const) hne).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h_right : Complex.I * ∫ y in c..d, ((b : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      Complex.log ((b : ℂ) + (d : ℂ) * Complex.I) - Complex.log ((b : ℂ) + (c : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ => Complex.log ((b : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * ((b : ℂ) + (y : ℂ) * Complex.I)⁻¹) y := by
      intro y _
      have hslit : (b : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inl (by simp [hb])
      have h1 : HasDerivAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (b : ℂ)
      simpa [div_eq_mul_inv] using h1.clog_real hslit
    have hint : IntervalIntegrable (fun y : ℝ => Complex.I * ((b : ℂ) + (y : ℂ) * Complex.I)⁻¹)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hne : (b : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        exact hb.ne' hre
      exact (continuousAt_const.mul (ContinuousAt.inv₀
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
        hne)).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h_left : Complex.I * ∫ y in c..d, ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      Complex.log (-((a : ℂ) + (d : ℂ) * Complex.I)) -
        Complex.log (-((a : ℂ) + (c : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ => Complex.log (-((a : ℂ) + (t : ℂ) * Complex.I)))
          (Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹) y := by
      intro y _
      have hslit : -((a : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane :=
        Or.inl (by simp [ha])
      have h0 : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (a : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => -((a : ℂ) + (t : ℂ) * Complex.I)) (-Complex.I) y :=
        h0.neg
      have h2 := h1.clog_real hslit
      have heq : (-Complex.I) / -((a : ℂ) + (y : ℂ) * Complex.I) =
          Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
        rw [neg_div_neg_eq, div_eq_mul_inv]
      rwa [heq] at h2
    have hint : IntervalIntegrable (fun y : ℝ => Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        exact ha.ne hre
      exact (continuousAt_const.mul (ContinuousAt.inv₀
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
        hne)).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold rectInt
  rw [h_bot, h_top, h_right, h_left]
  set z₁ : ℂ := (a : ℂ) + (d : ℂ) * Complex.I
  set z₂ : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  have htel :
      (Complex.log ((b : ℂ) + (c : ℂ) * Complex.I) - Complex.log z₂) -
      (Complex.log ((b : ℂ) + (d : ℂ) * Complex.I) - Complex.log z₁) +
      (Complex.log ((b : ℂ) + (d : ℂ) * Complex.I) - Complex.log ((b : ℂ) + (c : ℂ) * Complex.I)) -
      (Complex.log (-z₁) - Complex.log (-z₂)) =
      (Complex.log z₁ - Complex.log (-z₁)) - (Complex.log z₂ - Complex.log (-z₂)) := by ring
  rw [htel]
  have h1 : Complex.log z₁ - Complex.log (-z₁) = (Real.pi : ℂ) * Complex.I := by
    have hz1_im : 0 < z₁.im := by simp [z₁, hd]
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz1_im]
  have h2 : Complex.log z₂ - Complex.log (-z₂) = -((Real.pi : ℂ) * Complex.I) := by
    have hz2_im : z₂.im < 0 := by simp [z₂, hc]
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz2_im]
  rw [h1, h2]
  ring

private theorem rectInt_inv_sub_eq_two_pi_I {lam : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < lam.re) (hx₂ : lam.re < x₂) (hy₁ : y₁ < lam.im) (hy₂ : lam.im < y₂) :
    rectInt (fun w => (w - lam)⁻¹) x₁ x₂ y₁ y₂ = 2 * Real.pi * Complex.I := by
  have hsub_eq : ∀ u v : ℝ,
      ((u : ℂ) + (v : ℂ) * Complex.I) - lam =
        (((u - lam.re : ℝ) : ℂ) + ((v - lam.im : ℝ) : ℂ) * Complex.I) := by
    intro u v
    apply Complex.ext <;> simp
  unfold rectInt
  simp_rw [hsub_eq]
  rw [intervalIntegral.integral_comp_sub_right
        (fun x : ℝ => ((x : ℂ) + ((y₁ - lam.im : ℝ) : ℂ) * Complex.I)⁻¹) lam.re,
      intervalIntegral.integral_comp_sub_right
        (fun x : ℝ => ((x : ℂ) + ((y₂ - lam.im : ℝ) : ℂ) * Complex.I)⁻¹) lam.re,
      intervalIntegral.integral_comp_sub_right
        (fun y : ℝ => (((x₂ - lam.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) lam.im,
      intervalIntegral.integral_comp_sub_right
        (fun y : ℝ => (((x₁ - lam.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) lam.im]
  exact rectInt_inv_zero (sub_neg.2 hx₁) (sub_pos.2 hx₂) (sub_neg.2 hy₁) (sub_pos.2 hy₂)

private def gridSq (x₀ y₀ h : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {w : ℂ | x₀ + (p.1 : ℝ) * h ≤ w.re ∧ w.re ≤ x₀ + ((p.1 + 1 : ℤ) : ℝ) * h ∧
           y₀ + (p.2 : ℝ) * h ≤ w.im ∧ w.im ≤ y₀ + ((p.2 + 1 : ℤ) : ℝ) * h}

private def box3 (x₀ y₀ h : ℝ) (q : ℤ × ℤ) : Set ℂ :=
  {w : ℂ | x₀ + ((q.1 - 1 : ℤ) : ℝ) * h ≤ w.re ∧ w.re ≤ x₀ + ((q.1 + 2 : ℤ) : ℝ) * h ∧
           y₀ + ((q.2 - 1 : ℤ) : ℝ) * h ≤ w.im ∧ w.im ≤ y₀ + ((q.2 + 2 : ℤ) : ℝ) * h}

private theorem isClosed_box3 (x₀ y₀ h : ℝ) (q : ℤ × ℤ) : IsClosed (box3 x₀ y₀ h q) := by
  have h1 : IsClosed {w : ℂ | x₀ + ((q.1 - 1 : ℤ) : ℝ) * h ≤ w.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {w : ℂ | w.re ≤ x₀ + ((q.1 + 2 : ℤ) : ℝ) * h} :=
    isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {w : ℂ | y₀ + ((q.2 - 1 : ℤ) : ℝ) * h ≤ w.im} :=
    isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {w : ℂ | w.im ≤ y₀ + ((q.2 + 2 : ℤ) : ℝ) * h} :=
    isClosed_le Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem norm_sub_le_two_mul_h_of_mem_gridSq {x₀ y₀ h : ℝ} (_hh : 0 < h) {p : ℤ × ℤ}
    {u v : ℂ} (hu : u ∈ gridSq x₀ y₀ h p) (hv : v ∈ gridSq x₀ y₀ h p) :
    ‖u - v‖ ≤ 2 * h := by
  have hre : |(u - v).re| ≤ h := by
    rw [Complex.sub_re, abs_le]
    have h1 := hu.1; have h2 := hu.2.1; have h3 := hv.1; have h4 := hv.2.1
    push_cast at h2 h4
    constructor <;> linarith
  have him : |(u - v).im| ≤ h := by
    rw [Complex.sub_im, abs_le]
    have h1 := hu.2.2.1; have h2 := hu.2.2.2; have h3 := hv.2.2.1; have h4 := hv.2.2.2
    push_cast at h2 h4
    constructor <;> linarith
  calc
    ‖u - v‖ ≤ |(u - v).re| + |(u - v).im| := Complex.norm_le_abs_re_add_abs_im (u - v)
    _ ≤ h + h := add_le_add hre him
    _ = 2 * h := by ring

private theorem mem_box3_of_norm_sub_le_h {x₀ y₀ h : ℝ} {q : ℤ × ℤ} {u v : ℂ}
    (hu : u ∈ gridSq x₀ y₀ h q) (hdist : ‖v - u‖ ≤ h) :
    v ∈ box3 x₀ y₀ h q := by
  have hre_abs : |v.re - u.re| ≤ h := by
    have := Complex.abs_re_le_norm (v - u)
    rw [Complex.sub_re] at this
    exact this.trans hdist
  have him_abs : |v.im - u.im| ≤ h := by
    have := Complex.abs_im_le_norm (v - u)
    rw [Complex.sub_im] at this
    exact this.trans hdist
  rw [abs_le] at hre_abs him_abs
  have hu1 := hu.1; have hu2 := hu.2.1; have hu3 := hu.2.2.1; have hu4 := hu.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (push_cast at hu2 hu4 ⊢; linarith)

private theorem sum_indicator_box3_le_sixteen {x₀ y₀ h : ℝ} (hh : 0 < h)
    (B : Finset (ℤ × ℤ)) (u : ℂ) :
    ∑ q ∈ B, (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) u ≤ 16 := by
  classical
  let k₀ : ℤ := ⌊(u.re - x₀) / h⌋
  let l₀ : ℤ := ⌊(u.im - y₀) / h⌋
  let S : Finset (ℤ × ℤ) := Finset.Icc (k₀ - 2) (k₀ + 1) ×ˢ Finset.Icc (l₀ - 2) (l₀ + 1)
  have hsub : B.filter (fun q => u ∈ box3 x₀ y₀ h q) ⊆ S := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hu := hq.2
    have hre1 : ((q.1 - 1 : ℤ) : ℝ) ≤ (u.re - x₀) / h := by
      rw [le_div_iff₀ hh]; linarith [hu.1]
    have hre2 : (u.re - x₀) / h ≤ ((q.1 + 2 : ℤ) : ℝ) := by
      rw [div_le_iff₀ hh]; linarith [hu.2.1]
    have him1 : ((q.2 - 1 : ℤ) : ℝ) ≤ (u.im - y₀) / h := by
      rw [le_div_iff₀ hh]; linarith [hu.2.2.1]
    have him2 : (u.im - y₀) / h ≤ ((q.2 + 2 : ℤ) : ℝ) := by
      rw [div_le_iff₀ hh]; linarith [hu.2.2.2]
    have hk_le : (k₀ : ℝ) ≤ (u.re - x₀) / h := Int.floor_le _
    have hk_lt : (u.re - x₀) / h < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hl_le : (l₀ : ℝ) ≤ (u.im - y₀) / h := Int.floor_le _
    have hl_lt : (u.im - y₀) / h < (l₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hq1_lo : k₀ - 2 ≤ q.1 := by
      have : (k₀ : ℝ) ≤ (q.1 : ℝ) + 2 := by push_cast at hre2; linarith
      have : (k₀ - 2 : ℤ) ≤ q.1 := by exact_mod_cast (show ((k₀ - 2 : ℤ) : ℝ) ≤ (q.1 : ℝ) by
        push_cast; linarith)
      exact this
    have hq1_hi : q.1 ≤ k₀ + 1 := by
      have : ((q.1 - 1 : ℤ) : ℝ) < ((k₀ + 1 : ℤ) : ℝ) := by push_cast at hre1 ⊢; linarith
      have : q.1 - 1 < k₀ + 1 := by exact_mod_cast this
      omega
    have hq2_lo : l₀ - 2 ≤ q.2 := by
      have : ((l₀ - 2 : ℤ) : ℝ) ≤ (q.2 : ℝ) := by push_cast at him2 ⊢; linarith
      exact_mod_cast this
    have hq2_hi : q.2 ≤ l₀ + 1 := by
      have : ((q.2 - 1 : ℤ) : ℝ) < ((l₀ + 1 : ℤ) : ℝ) := by push_cast at him1 ⊢; linarith
      have : q.2 - 1 < l₀ + 1 := by exact_mod_cast this
      omega
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hq1_lo, hq1_hi⟩, Finset.mem_Icc.2 ⟨hq2_lo, hq2_hi⟩⟩
  have hsum_eq :
      ∑ q ∈ B, (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) u =
        ((B.filter fun q => u ∈ box3 x₀ y₀ h q).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hmem : u ∈ box3 x₀ y₀ h q <;> simp [hmem]
  rw [hsum_eq]
  have hcard_S : S.card = 16 := by
    dsimp [S]
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : (k₀ + 1 + 1 - (k₀ - 2)).toNat = 4 := by omega
    have h2 : (l₀ + 1 + 1 - (l₀ - 2)).toNat = 4 := by omega
    rw [h1, h2]
  have hle : (B.filter fun q => u ∈ box3 x₀ y₀ h q).card ≤ 16 :=
    (Finset.card_le_card hsub).trans hcard_S.le
  exact_mod_cast hle

private theorem exists_frontier_mem_gridSq {G : Set ℂ} (hG_open : IsOpen G)
    {x₀ y₀ h : ℝ} {q : ℤ × ℤ} {u_in : ℂ}
    (hu_in_sq : u_in ∈ gridSq x₀ y₀ h q) (hu_in_G : u_in ∈ G)
    (hnot_sub : ¬ gridSq x₀ y₀ h q ⊆ G) :
    ∃ q_pt ∈ frontier G, q_pt ∈ gridSq x₀ y₀ h q := by
  have hnot_all : ∃ u_out ∈ gridSq x₀ y₀ h q, u_out ∉ G := by
    by_contra hall
    push Not at hall
    exact hnot_sub hall
  rcases hnot_all with ⟨u_out, hu_out_sq, hu_out_G⟩
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * u_in + (s : ℂ) * u_out
  have hseg_sq : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ gridSq x₀ y₀ h q := by
    intro s hs
    have hre : (seg s).re = (1 - s) * u_in.re + s * u_out.re := by simp [seg]
    have him : (seg s).im = (1 - s) * u_in.im + s * u_out.im := by simp [seg]
    have h1ms : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]; nlinarith [hu_in_sq.1, hu_out_sq.1, hs.1, h1ms]
    · rw [hre]; nlinarith [hu_in_sq.2.1, hu_out_sq.2.1, hs.1, h1ms]
    · rw [him]; nlinarith [hu_in_sq.2.2.1, hu_out_sq.2.2.1, hs.1, h1ms]
    · rw [him]; nlinarith [hu_in_sq.2.2.2, hu_out_sq.2.2.2, hs.1, h1ms]
  have hseg_cont : Continuous seg := by
    dsimp [seg]
    fun_prop
  let T : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ seg s ∉ G}
  have h1_mem : (1 : ℝ) ∈ T := by
    refine ⟨by norm_num, le_rfl, ?_⟩
    have : seg 1 = u_out := by simp [seg]
    rwa [this]
  have hT_ne : T.Nonempty := ⟨1, h1_mem⟩
  have hT_bdd : BddBelow T := ⟨0, fun s hs => hs.1⟩
  let s₀ : ℝ := sInf T
  have hs₀_nonneg : 0 ≤ s₀ := le_csInf hT_ne fun s hs => hs.1
  have hs₀_le_one : s₀ ≤ 1 := csInf_le hT_bdd h1_mem
  have hseg_s₀_not_G : seg s₀ ∉ G := by
    intro hmem
    have hopen_pre : IsOpen (seg ⁻¹' G) := hG_open.preimage hseg_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_pre s₀ hmem
    obtain ⟨s, hsT, hs_lt⟩ := exists_lt_of_csInf_lt hT_ne (show s₀ < s₀ + δ by linarith)
    have hs₀_le_s : s₀ ≤ s := csInf_le hT_bdd hsT
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₀_le_s)]
      linarith
    exact hsT.2.2 (hδ_sub hdist)
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_nonneg ?_
    intro h0
    have : seg s₀ = u_in := by rw [← h0]; simp [seg]
    exact hseg_s₀_not_G (this ▸ hu_in_G)
  have hseg_s₀_cl : seg s₀ ∈ closure G := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont_at := Metric.continuousAt_iff.1 (hseg_cont.continuousAt (x := s₀)) ε hε
    rcases hcont_at with ⟨δ, hδ_pos, hδ⟩
    let s := max 0 (s₀ - min (δ / 2) (s₀ / 2))
    have hs_nonneg : 0 ≤ s := le_max_left _ _
    have hs_lt : s < s₀ := by
      dsimp [s]
      exact max_lt hs₀_pos (by linarith [lt_min (half_pos hδ_pos) (half_pos hs₀_pos)])
    have hs_le_one : s ≤ 1 := hs_lt.le.trans hs₀_le_one
    have hs_not_T : s ∉ T := notMem_of_lt_csInf hs_lt hT_bdd
    have hs_G : seg s ∈ G := by
      by_contra hnot
      exact hs_not_T ⟨hs_nonneg, hs_le_one, hnot⟩
    have hdist_s : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
      have hge : s₀ - min (δ / 2) (s₀ / 2) ≤ s := le_max_right _ _
      linarith [min_le_left (δ / 2) (s₀ / 2)]
    exact ⟨seg s, hs_G, by rw [dist_comm]; exact hδ hdist_s⟩
  refine ⟨seg s₀, ⟨hseg_s₀_cl, ?_⟩, hseg_sq s₀ ⟨hs₀_nonneg, hs₀_le_one⟩⟩
  rw [hG_open.interior_eq]
  exact hseg_s₀_not_G

private theorem hasDerivAt_poly_circle (a : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a.eval (Complex.exp ((s : ℂ) * Complex.I)))
      (a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I))) t := by
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hcomp := (a.hasDerivAt (Complex.exp ((t : ℂ) * Complex.I))).scomp t hexp
  change HasDerivAt (fun s : ℝ => a.eval (Complex.exp ((s : ℂ) * Complex.I))) _ t at hcomp
  refine hcomp.congr_deriv ?_
  rw [smul_eq_mul]
  ring

private theorem intervalIntegrable_indicator_of_continuous {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (s.indicator g) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  exact ((hg.continuousOn.integrableOn_compact isCompact_uIcc).mono_set
    Set.uIoc_subset_uIcc).indicator hs

/-- Fundamental single-edge bound: if `edge` is a horizontal or vertical segment of length `h`
contained in `gridSq q`, `q_pt ∈ a(𝕊¹) ∩ gridSq q`, and `F` is uniformly continuous within `ε` on
a `δ₁`-thickening of `a(𝕊¹)`, then the norm of the integral of `F` along `edge` is bounded by the
`box3 q`-localized arc-length integral of `‖F‖ + ε` over `[0, 2π]`. -/
private theorem edge_norm_le_box3_integral
    (a : Polynomial ℂ) (F : ℂ → ℂ)
    {x₀ y₀ h δ₀ δ₁ η ε : ℝ} (hh : 0 < h) (h_lt_δ₀ : h < δ₀) (h4_lt_δ₁ : 4 * h < δ₁)
    (h4_lt_η : 4 * h < η)
    (hdiam : ∀ q_pt : ℂ, ∃ p ∈ a.eval '' Metric.sphere (0 : ℂ) 1, 2 * δ₀ ≤ ‖p - q_pt‖)
    (hF_cont : ContinuousOn F {w : ℂ | ∃ u ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖w - u‖ ≤ δ₁})
    (hF_uc : ∀ u v : ℂ,
      (∃ s ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖u - s‖ ≤ δ₁) →
      (∃ s ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖v - s‖ ≤ δ₁) →
      ‖u - v‖ < η → ‖F u‖ ≤ ‖F v‖ + ε)
    {q : ℤ × ℤ} {q_pt : ℂ} (hq_pt_S : q_pt ∈ a.eval '' Metric.sphere (0 : ℂ) 1)
    (hq_pt_sq : q_pt ∈ gridSq x₀ y₀ h q)
    {seg : ℝ → ℂ} {s₁ s₂ : ℝ} (hlen : s₂ - s₁ = h)
    (hseg_cont : Continuous seg)
    (hseg_sq : ∀ s ∈ Set.Icc s₁ s₂, seg s ∈ gridSq x₀ y₀ h q) :
    ‖∫ s in s₁..s₂, F (seg s)‖ ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (a.eval (Complex.exp ((t : ℂ) * Complex.I))) *
          ((‖F (a.eval (Complex.exp ((t : ℂ) * Complex.I)))‖ + ε) *
            ‖a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
              (Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖) := by
  let γa : ℝ → ℂ := fun t => a.eval (Complex.exp ((t : ℂ) * Complex.I))
  let γa' : ℝ → ℂ := fun t =>
    a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
  have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith
  -- Maximize `‖F (seg s)‖` over `s ∈ [s₁, s₂]`.
  have hseg_N : ∀ s ∈ Set.Icc s₁ s₂,
      ∃ u ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖seg s - u‖ ≤ δ₁ := by
    intro s hs
    refine ⟨q_pt, hq_pt_S, ?_⟩
    have h2 := norm_sub_le_two_mul_h_of_mem_gridSq hh (hseg_sq s hs) hq_pt_sq
    linarith
  have hFseg_cont : ContinuousOn (fun s => ‖F (seg s)‖) (Set.Icc s₁ s₂) := by
    have h1 : ContinuousOn (fun s => F (seg s)) (Set.Icc s₁ s₂) :=
      hF_cont.comp hseg_cont.continuousOn (fun s hs => hseg_N s hs)
    exact continuous_norm.comp_continuousOn h1
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hs₁_le_s₂) hFseg_cont
  let w_e : ℂ := seg s_max
  have hw_e_sq : w_e ∈ gridSq x₀ y₀ h q := hseg_sq s_max hs_max_mem
  have hw_e_N : ∃ u ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖w_e - u‖ ≤ δ₁ := hseg_N s_max hs_max_mem
  have hedge_le : ‖∫ s in s₁..s₂, F (seg s)‖ ≤ h * ‖F w_e‖ := by
    calc
      ‖∫ s in s₁..s₂, F (seg s)‖ ≤ ∫ s in s₁..s₂, ‖F (seg s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs₁_le_s₂
      _ ≤ ∫ _s in s₁..s₂, ‖F w_e‖ := by
        refine intervalIntegral.integral_mono_on hs₁_le_s₂
          (hFseg_cont.intervalIntegrable_of_Icc hs₁_le_s₂)
          intervalIntegrable_const fun s hs => ?_
        exact hs_max hs
      _ = h * ‖F w_e‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  -- Parameterize `q_pt = γa t₀` and a far point `p_far = γa t_far` with `t_far ∈ [t₀, t₀ + 2π]`.
  rcases hq_pt_S with ⟨z₀, hz₀_sph, hz₀_eq⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz₀_sph
  let t₀ : ℝ := z₀.arg
  have hγ_t₀ : γa t₀ = q_pt := by
    dsimp [γa, t₀]
    have hexp : Complex.exp ((z₀.arg : ℂ) * Complex.I) = z₀ := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z₀
      rw [hz₀_sph] at h1
      simpa using h1
    rw [hexp]
    exact hz₀_eq
  obtain ⟨p_far, hp_far_S, hp_far_dist⟩ := hdiam q_pt
  rcases hp_far_S with ⟨z_far, hz_far_sph, hz_far_eq⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz_far_sph
  let k_shift : ℤ := ⌈(t₀ - z_far.arg) / (2 * Real.pi)⌉
  let t_far : ℝ := z_far.arg + (k_shift : ℝ) * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht₀_le_tfar : t₀ ≤ t_far := by
    have hceil : (t₀ - z_far.arg) / (2 * Real.pi) ≤ (k_shift : ℝ) := Int.le_ceil _
    have := (div_le_iff₀ h2pi_pos).1 hceil
    dsimp [t_far]; linarith
  have htfar_le : t_far ≤ t₀ + 2 * Real.pi := by
    have hlt : (k_shift : ℝ) < (t₀ - z_far.arg) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hmul : (k_shift : ℝ) * (2 * Real.pi) < ((t₀ - z_far.arg) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hlt h2pi_pos
    have hsimp : ((t₀ - z_far.arg) / (2 * Real.pi) + 1) * (2 * Real.pi) =
        t₀ - z_far.arg + 2 * Real.pi := by field_simp [h2pi_pos.ne']
    dsimp [t_far]; linarith
  have hγ_tfar : γa t_far = p_far := by
    dsimp [γa, t_far]
    have hexp1 : Complex.exp ((z_far.arg : ℂ) * Complex.I) = z_far := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z_far
      rw [hz_far_sph] at h1
      simpa using h1
    have hexp2 : Complex.exp (((z_far.arg + (k_shift : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        z_far := by
      have hsplit : (((z_far.arg + (k_shift : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (z_far.arg : ℂ) * Complex.I + (k_shift : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, hexp1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp2]
    exact hz_far_eq
  -- First exit time `t₁` from `closedBall q_pt h`.
  let E : Set ℝ := {t : ℝ | t₀ ≤ t ∧ t ≤ t_far ∧ h ≤ ‖γa t - q_pt‖}
  have hγ_cont : Continuous γa := by
    dsimp [γa]; fun_prop
  have hγ'_cont : Continuous γa' := by
    dsimp [γa']; fun_prop
  have htfar_E : t_far ∈ E := ⟨ht₀_le_tfar, le_rfl, by rw [hγ_tfar]; linarith⟩
  have hE_ne : E.Nonempty := ⟨t_far, htfar_E⟩
  have hE_bdd : BddBelow E := ⟨t₀, fun t ht => ht.1⟩
  have hE_closed : IsClosed E :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter
        (isClosed_le continuous_const (hγ_cont.sub continuous_const).norm))
  let t₁ : ℝ := sInf E
  have ht₁_E : t₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have ht₀_le_t₁ : t₀ ≤ t₁ := ht₁_E.1
  have ht₁_le_tfar : t₁ ≤ t_far := ht₁_E.2.1
  have ht₁_le_end : t₁ ≤ t₀ + 2 * Real.pi := ht₁_le_tfar.trans htfar_le
  have hdist_t₁_ge : h ≤ ‖γa t₁ - q_pt‖ := ht₁_E.2.2
  have hdist_le_h : ∀ t ∈ Set.Icc t₀ t₁, ‖γa t - q_pt‖ ≤ h := by
    intro t ht
    by_cases heq : t = t₁
    · subst heq
      by_contra hgt
      push Not at hgt
      have ht₀_lt_t₁ : t₀ < t₁ := by
        refine lt_of_le_of_ne ht₀_le_t₁ ?_
        intro h0
        rw [← h0, hγ_t₀, sub_self, norm_zero] at hdist_t₁_ge
        linarith
      have hcont_at : ContinuousAt (fun s : ℝ => ‖γa s - q_pt‖) t₁ :=
        (hγ_cont.sub continuous_const).norm.continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont_at (‖γa t₁ - q_pt‖ - h) (by linarith)
      let s := max t₀ (t₁ - min (δ / 2) ((t₁ - t₀) / 2))
      have hs_ge : t₀ ≤ s := le_max_left _ _
      have hs_lt : s < t₁ := max_lt ht₀_lt_t₁
        (by linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.2 ht₀_lt_t₁))])
      have hdist_s : dist s t₁ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
        have hge : t₁ - min (δ / 2) ((t₁ - t₀) / 2) ≤ s := le_max_right _ _
        linarith [min_le_left (δ / 2) ((t₁ - t₀) / 2)]
      have hval := hδ hdist_s
      rw [Real.dist_eq, abs_lt] at hval
      have hs_E : s ∈ E := ⟨hs_ge, hs_lt.le.trans ht₁_le_tfar, by linarith⟩
      exact (not_le_of_gt hs_lt) (csInf_le hE_bdd hs_E)
    · have ht_lt : t < t₁ := lt_of_le_of_ne ht.2 heq
      have ht_not_E : t ∉ E := notMem_of_lt_csInf ht_lt hE_bdd
      by_contra hgt
      push Not at hgt
      exact ht_not_E ⟨ht.1, ht.2.trans ht₁_le_tfar, hgt.le⟩
  -- Arc-length lower bound `h ≤ ∫_{t₀}^{t₁} ‖γa' t‖`.
  have hh_le_arc : h ≤ ∫ t in t₀..t₁, ‖γa' t‖ := by
    have hftc : ∫ t in t₀..t₁, γa' t = γa t₁ - γa t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_poly_circle a t) (hγ'_cont.intervalIntegrable t₀ t₁)
    calc
      h ≤ ‖γa t₁ - q_pt‖ := hdist_t₁_ge
      _ = ‖∫ t in t₀..t₁, γa' t‖ := by rw [hftc, hγ_t₀]
      _ ≤ ∫ t in t₀..t₁, ‖γa' t‖ := intervalIntegral.norm_integral_le_integral_norm ht₀_le_t₁
  -- Build the periodic localized integrand `ψ`.
  let g : ℝ → ℝ := fun t => (‖F (γa t)‖ + ε) * ‖γa' t‖
  let ψ : ℝ → ℝ := fun t => (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * g t
  have hγ_S : ∀ t : ℝ, γa t ∈ a.eval '' Metric.sphere (0 : ℂ) 1 := fun t => by
    refine ⟨Complex.exp ((t : ℂ) * Complex.I), ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact Complex.norm_exp_ofReal_mul_I t
  have hg_cont : Continuous g := by
    have hFγ : Continuous (fun t => F (γa t)) := by
      refine hF_cont.comp_continuous hγ_cont fun t => ?_
      exact ⟨γa t, hγ_S t, by rw [sub_self, norm_zero]; linarith⟩
    exact (hFγ.norm.add continuous_const).mul hγ'_cont.norm
  have hψ_eq_ind : ψ = (γa ⁻¹' box3 x₀ y₀ h q).indicator g := by
    ext t
    dsimp [ψ]
    by_cases hmem : γa t ∈ box3 x₀ y₀ h q <;> simp [hmem]
  have hmeas_pre : MeasurableSet (γa ⁻¹' box3 x₀ y₀ h q) :=
    ((isClosed_box3 x₀ y₀ h q).preimage hγ_cont).measurableSet
  have hψ_int : ∀ u v : ℝ, IntervalIntegrable ψ MeasureTheory.volume u v := fun u v => by
    rw [hψ_eq_ind]
    exact intervalIntegrable_indicator_of_continuous hmeas_pre hg_cont u v
  have hε_nn : 0 ≤ ε := by
    have hself := hF_uc (γa 0) (γa 0) ⟨γa 0, hγ_S 0, by simp; linarith⟩
      ⟨γa 0, hγ_S 0, by simp; linarith⟩ (by rw [sub_self, norm_zero]; linarith)
    linarith
  have hψ_nonneg : ∀ t : ℝ, 0 ≤ ψ t := by
    intro t
    rw [hψ_eq_ind]
    refine Set.indicator_nonneg (fun s _ => ?_) t
    exact mul_nonneg (add_nonneg (norm_nonneg _) hε_nn) (norm_nonneg _)
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := by
    intro t
    have hexp_per : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      have hsplit : ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only [ψ, g, γa, γa']
    rw [hexp_per]
  -- Compare `h * ‖F w_e‖` to `∫_{t₀}^{t₁} ψ`, extend to `[t₀, t₀ + 2π]`, and shift to `[0, 2π]`.
  have hpointwise : ∀ t ∈ Set.Icc t₀ t₁, ‖F w_e‖ * ‖γa' t‖ ≤ ψ t := by
    intro t ht
    have hdist_q : ‖γa t - q_pt‖ ≤ h := hdist_le_h t ht
    have hbox : γa t ∈ box3 x₀ y₀ h q := mem_box3_of_norm_sub_le_h hq_pt_sq hdist_q
    have hγ_N : ∃ u ∈ a.eval '' Metric.sphere (0 : ℂ) 1, ‖γa t - u‖ ≤ δ₁ :=
      ⟨γa t, hγ_S t, by rw [sub_self, norm_zero]; linarith⟩
    have hdist_we : ‖w_e - γa t‖ < η := by
      have h1 := norm_sub_le_two_mul_h_of_mem_gridSq hh hw_e_sq hq_pt_sq
      have h2 : ‖w_e - γa t‖ ≤ ‖w_e - q_pt‖ + ‖q_pt - γa t‖ := by
        calc ‖w_e - γa t‖ = ‖(w_e - q_pt) + (q_pt - γa t)‖ := by ring_nf
          _ ≤ ‖w_e - q_pt‖ + ‖q_pt - γa t‖ := norm_add_le _ _
      rw [norm_sub_rev q_pt (γa t)] at h2
      linarith
    have hF_le : ‖F w_e‖ ≤ ‖F (γa t)‖ + ε := hF_uc w_e (γa t) hw_e_N hγ_N hdist_we
    dsimp [ψ, g]
    rw [Set.indicator_of_mem hbox, one_mul]
    exact mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)
  calc
    ‖∫ s in s₁..s₂, F (seg s)‖ ≤ h * ‖F w_e‖ := hedge_le
    _ = ‖F w_e‖ * h := mul_comm _ _
    _ ≤ ‖F w_e‖ * ∫ t in t₀..t₁, ‖γa' t‖ :=
      mul_le_mul_of_nonneg_left hh_le_arc (norm_nonneg _)
    _ = ∫ t in t₀..t₁, ‖F w_e‖ * ‖γa' t‖ := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in t₀..t₁, ψ t :=
      intervalIntegral.integral_mono_on ht₀_le_t₁
        ((continuous_const.mul hγ'_cont.norm).intervalIntegrable t₀ t₁) (hψ_int t₀ t₁) hpointwise
    _ ≤ ∫ t in t₀..(t₀ + 2 * Real.pi), ψ t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_int t₀ t₁)
        (hψ_int t₁ (t₀ + 2 * Real.pi))]
      have htail : 0 ≤ ∫ t in t₁..(t₀ + 2 * Real.pi), ψ t :=
        intervalIntegral.integral_nonneg ht₁_le_end fun t _ => hψ_nonneg t
      linarith
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t := by
      have hshift := hψ_per.intervalIntegral_add_eq t₀ 0
      simpa using hshift

open Classical in
/-- **Rectangular-grid Cauchy estimate**: for any finite linear combination of simple poles
`F(w) = ∑_{j ∈ s} c_j (w - λ_j)⁻¹` with all `λ_j ∈ (σ(a(S)))ᶜ` and any bounded resolvent
component `G = connectedComponentIn (σ(a(S)))ᶜ lam₀`,
`2π ‖∑_{λ_j ∈ G} c_j‖ ≤ 64 ∫₀^{2π} ‖F(a(e^{it}))‖ · ‖(d/dt) a(e^{it})‖ dt`. -/
private theorem norm_sum_mem_component_le_integral
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℂ)
    (a : Polynomial ℂ) {lam₀ : ℂ} (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀))
    (hlam : ∀ j ∈ s, lam j ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ) :
    2 * Real.pi * ‖∑ j ∈ s with lam j ∈ connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀, c j‖ ≤
      64 * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j ∈ s, c j * (a.eval (Complex.exp ((t : ℂ) * Complex.I)) - lam j)⁻¹‖ *
          ‖a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖ := by
  set K := spectrum ℂ (toeplitzPolyOp a)
  set G := connectedComponentIn Kᶜ lam₀
  have hG_open : IsOpen G := isOpen_resolvent_component _ lam₀
  set S : Set ℂ := a.eval '' Metric.sphere (0 : ℂ) 1
  have hS_compact : IsCompact S := (isCompact_sphere (0 : ℂ) 1).image a.continuous
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hS_sub_K : S ⊆ K := by
    change S ⊆ spectrum ℂ (toeplitzPolyOp a)
    rw [spectrum_toeplitzPolyOp]
    exact Set.image_mono Metric.sphere_subset_closedBall
  let F : ℂ → ℂ := fun w => ∑ j ∈ s, c j * (w - lam j)⁻¹
  let γa : ℝ → ℂ := fun t => a.eval (Complex.exp ((t : ℂ) * Complex.I))
  let γa' : ℝ → ℂ := fun t =>
    a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
  have hγ_cont : Continuous γa := by dsimp [γa]; fun_prop
  have hγ'_cont : Continuous γa' := by dsimp [γa']; fun_prop
  have hγ_S : ∀ t : ℝ, γa t ∈ S := fun t => by
    refine ⟨Complex.exp ((t : ℂ) * Complex.I), ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact Complex.norm_exp_ofReal_mul_I t
  have hFγ_cont : Continuous (fun t => F (γa t)) := by
    refine continuous_finsetSum s fun j hj => continuous_const.mul ?_
    refine Continuous.inv₀ (hγ_cont.sub continuous_const) fun t h0 => ?_
    exact hlam j hj (sub_eq_zero.1 h0 ▸ hS_sub_K (hγ_S t))
  -- Step 1: reduce to proving `2π ‖...‖ ≤ 64 ∫₀^{2π} (‖F(γa t)‖ + ε) ‖γa' t‖ dt` for every `ε > 0`.
  have hMlen_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖γa' t‖ :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => norm_nonneg _
  refine le_of_forall_pos_le_add fun ε_tot hε_tot => ?_
  let Mlen : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖γa' t‖
  let ε : ℝ := ε_tot / (64 * (Mlen + 1))
  have hε_pos : 0 < ε := by positivity
  suffices hε_bound :
      2 * Real.pi * ‖∑ j ∈ s with lam j ∈ G, c j‖ ≤
        64 * ∫ t in (0 : ℝ)..(2 * Real.pi), (‖F (γa t)‖ + ε) * ‖γa' t‖ by
    have hsplit :
        ∫ t in (0 : ℝ)..(2 * Real.pi), (‖F (γa t)‖ + ε) * ‖γa' t‖ =
          (∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (γa t)‖ * ‖γa' t‖) + ε * Mlen := by
      have hcongr : (fun t => (‖F (γa t)‖ + ε) * ‖γa' t‖) =
          fun t => ‖F (γa t)‖ * ‖γa' t‖ + ε * ‖γa' t‖ := by ext t; ring
      have hint1 : IntervalIntegrable (fun t => ‖F (γa t)‖ * ‖γa' t‖) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hFγ_cont.norm.mul hγ'_cont.norm).intervalIntegrable 0 (2 * Real.pi)
      have hint2 : IntervalIntegrable (fun t => ε * ‖γa' t‖) MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul hγ'_cont.norm).intervalIntegrable 0 (2 * Real.pi)
      rw [hcongr, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul]
    rw [hsplit] at hε_bound
    have h64_eps : 64 * (ε * Mlen) ≤ ε_tot := by
      have hdenom : (0 : ℝ) < 64 * (Mlen + 1) := by positivity
      calc
        64 * (ε * Mlen) = ε_tot * (Mlen / (Mlen + 1)) := by
          dsimp [ε]; field_simp [hdenom.ne']
        _ ≤ ε_tot * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε_tot.le
          rw [div_le_one (by linarith)]
          linarith
        _ = ε_tot := mul_one _
    linarith
  -- Step 2: collect uniform separation constants `δ₀, δ₁, η, r_in`.
  obtain ⟨δ₀, hδ₀_pos, hdiam⟩ := exists_diam_frontier_ge a hlam₀ hG_bdd
  -- Separation `δ₁` of `S` from `{lam j | j ∈ s}`.
  have hexists_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ j ∈ s, ∀ w : ℂ, (∃ u ∈ S, ‖w - u‖ ≤ δ₁) → w ≠ lam j := by
    have hper : ∀ j ∈ s, ∃ d : ℝ, 0 < d ∧ Metric.ball (lam j) d ⊆ Sᶜ := by
      intro j hj
      have hnotS : lam j ∈ Sᶜ := fun hmem => hlam j hj (hS_sub_K hmem)
      exact Metric.isOpen_iff.1 hS_closed.isOpen_compl (lam j) hnotS
    choose d hd_pos hd_sub using hper
    let ds : Finset ℝ := s.attach.image fun j => d j.1 j.2 / 2
    by_cases hs_empty : s = ∅
    · subst hs_empty; exact ⟨1, one_pos, fun _ hj => by simp at hj⟩
    · have hds_ne : ds.Nonempty := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hs_empty
        exact ⟨d j hj / 2, Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
      let δ₁ := ds.min' hds_ne
      have hδ₁_pos : 0 < δ₁ := by
        have hmem := Finset.min'_mem ds hds_ne
        rcases Finset.mem_image.1 hmem with ⟨⟨j, hj⟩, _, hEq⟩
        change 0 < ds.min' hds_ne
        rw [← hEq]; exact half_pos (hd_pos j hj)
      refine ⟨δ₁, hδ₁_pos, fun j hj w ⟨u, huS, hwu⟩ hEq => ?_⟩
      subst hEq
      have hle : δ₁ ≤ d j hj / 2 :=
        Finset.min'_le ds _ (Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩)
      have hdist : dist u (lam j) < d j hj := by
        rw [dist_eq_norm, norm_sub_rev]
        linarith [hd_pos j hj]
      exact hd_sub j hj hdist huS
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sep⟩ := hexists_δ₁
  let N : Set ℂ := {w : ℂ | ∃ u ∈ S, ‖w - u‖ ≤ δ₁}
  have hN_eq : N = (fun p : ℂ × ℂ => p.1 + p.2) '' (S ×ˢ Metric.closedBall (0 : ℂ) δ₁) := by
    ext w
    constructor
    · rintro ⟨u, huS, hwu⟩
      refine ⟨(u, w - u), ⟨huS, ?_⟩, by ring⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hwu
    · rintro ⟨⟨u, v⟩, ⟨huS, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      exact ⟨u, huS, by simpa using hv⟩
  have hN_compact : IsCompact N := by
    rw [hN_eq]
    exact (hS_compact.prod (isCompact_closedBall (0 : ℂ) δ₁)).image continuous_add
  have hF_cont_N : ContinuousOn F N := by
    refine continuousOn_finsetSum s fun j hj => continuousOn_const.mul ?_
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw h0 => ?_
    exact hδ₁_sep j hj w hw (sub_eq_zero.1 h0)
  have hF_uc := Metric.uniformContinuousOn_iff.1
    (hN_compact.uniformContinuousOn_of_continuous (continuous_norm.comp_continuousOn hF_cont_N))
    ε hε_pos
  obtain ⟨η, hη_pos, hη_uc⟩ := hF_uc
  have hF_uc_le : ∀ u v : ℂ, u ∈ N → v ∈ N → ‖u - v‖ < η → ‖F u‖ ≤ ‖F v‖ + ε := by
    intro u v hu hv hlt
    have h := hη_uc u hu v hv (by rwa [dist_eq_norm])
    rw [Real.dist_eq, abs_lt] at h
    dsimp only [Function.comp_apply] at h
    linarith
  -- Distance from poles in `G` to `Gᶜ`.
  have hexists_rin : ∃ r_in : ℝ, 0 < r_in ∧ ∀ j ∈ s, lam j ∈ G → Metric.ball (lam j) r_in ⊆ G := by
    let sG := s.filter fun j => lam j ∈ G
    have hper : ∀ j ∈ sG, ∃ r : ℝ, 0 < r ∧ Metric.ball (lam j) r ⊆ G := fun j hj =>
      Metric.isOpen_iff.1 hG_open (lam j) (Finset.mem_filter.1 hj).2
    choose r hr_pos hr_sub using hper
    by_cases hne : sG.Nonempty
    · let rs : Finset ℝ := sG.attach.image fun j => r j.1 j.2
      have hrs_ne : rs.Nonempty := by
        obtain ⟨j, hj⟩ := hne
        exact ⟨r j hj, Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
      let r_in := rs.min' hrs_ne
      have hr_in_pos : 0 < r_in := by
        rcases Finset.mem_image.1 (Finset.min'_mem rs hrs_ne) with ⟨⟨j, hj⟩, _, hEq⟩
        change 0 < rs.min' hrs_ne
        rw [← hEq]; exact hr_pos j hj
      refine ⟨r_in, hr_in_pos, fun j hj hjG => ?_⟩
      have hj_sG : j ∈ sG := Finset.mem_filter.2 ⟨hj, hjG⟩
      have hle : r_in ≤ r j hj_sG :=
        Finset.min'_le rs _ (Finset.mem_image.2 ⟨⟨j, hj_sG⟩, Finset.mem_attach _ _, rfl⟩)
      exact (Metric.ball_subset_ball hle).trans (hr_sub j hj_sG)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun j hj hjG => ?_⟩
      have : j ∈ sG := Finset.mem_filter.2 ⟨hj, hjG⟩
      simp [hne] at this
  obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := hexists_rin
  -- Step 3: choose mesh size `h` and generic offsets `(x₀, y₀) ∈ (0, h)²` avoiding all poles.
  let h : ℝ := min (min (δ₀ / 2) (r_in / 3)) (min (δ₁ / 5) (η / 5))
  have hh_pos : 0 < h := by
    dsimp [h]
    exact lt_min (lt_min (half_pos hδ₀_pos) (by linarith)) (lt_min (by linarith) (by linarith))
  have hh_lt_δ₀ : h < δ₀ := by
    have : h ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2h_lt_rin : 2 * h < r_in := by
    have : h ≤ r_in / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h4h_lt_δ₁ : 4 * h < δ₁ := by
    have : h ≤ δ₁ / 5 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h4h_lt_η : 4 * h < η := by
    have : h ≤ η / 5 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- Pick `x₀, y₀ ∈ (0, h)` avoiding all `re - k * h` and `im - l * h` for `j ∈ s`, `k, l ∈ ℤ`.
  have hchoose_offset : ∀ (coord : ι → ℝ),
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) h, ∀ j ∈ s, ∀ k : ℤ, coord j ≠ t₀ + (k : ℝ) * h := by
    intro coord
    let bad : Set ℝ := ⋃ (j : s) (k : ℤ), ({coord j.1 - (k : ℝ) * h} : Set ℝ)
    have hbad_ct : bad.Countable :=
      Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _
    have hIoo_un : ¬ (Set.Ioo (0 : ℝ) h).Countable := by
      intro hc
      exact not_le_of_gt (Cardinal.mk_Ioo_real hh_pos ▸ Cardinal.aleph0_lt_continuum)
        (Cardinal.le_aleph0_iff_set_countable.2 hc)
    have hne : (Set.Ioo (0 : ℝ) h \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoo_un (hbad_ct.mono hempty)
    obtain ⟨t₀, ht₀_Ioo, ht₀_not⟩ := hne
    refine ⟨t₀, ht₀_Ioo, fun j hj k hEq => ht₀_not ?_⟩
    refine Set.mem_iUnion.2 ⟨⟨j, hj⟩, Set.mem_iUnion.2 ⟨k, ?_⟩⟩
    rw [Set.mem_singleton_iff]
    linarith
  obtain ⟨x₀, hx₀_Ioo, hx₀_avoid⟩ := hchoose_offset (fun j => (lam j).re)
  obtain ⟨y₀, hy₀_Ioo, hy₀_avoid⟩ := hchoose_offset (fun j => (lam j).im)
  -- Step 4: finite bounding box `bbox` and interior grid cells `𝒜`.
  obtain ⟨R_G, hR_G_sub⟩ := hG_bdd.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R_G 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right _ _
  have hG_norm : ∀ z ∈ G, ‖z‖ ≤ R₀ := fun z hz => by
    have := hR_G_sub hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  let M : ℤ := ⌈R₀ / h⌉ + 3
  let bbox : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  classical
  let 𝒜 : Finset (ℤ × ℤ) := bbox.filter fun p => gridSq x₀ y₀ h p ⊆ G
  -- Every cell in `𝒜` sits strictly inside `bbox` (margin `≥ 1`), so all 4 neighbors lie in `bbox`.
  have h𝒜_margin : ∀ p ∈ 𝒜, -(M - 1) ≤ p.1 ∧ p.1 ≤ M - 1 ∧ -(M - 1) ≤ p.2 ∧ p.2 ≤ M - 1 := by
    intro p hp
    have hsub : gridSq x₀ y₀ h p ⊆ G := (Finset.mem_filter.1 hp).2
    let z_bl : ℂ := (x₀ + (p.1 : ℝ) * h : ℝ) + ((y₀ + (p.2 : ℝ) * h : ℝ) : ℂ) * Complex.I
    have hz_bl_sq : z_bl ∈ gridSq x₀ y₀ h p := by
      refine ⟨by simp [z_bl], ?_, by simp [z_bl], ?_⟩ <;> (simp [z_bl]; linarith)
    have hnorm := hG_norm z_bl (hsub hz_bl_sq)
    have hre : |x₀ + (p.1 : ℝ) * h| ≤ R₀ := by
      have := (Complex.abs_re_le_norm z_bl).trans hnorm
      simpa [z_bl] using this
    have him : |y₀ + (p.2 : ℝ) * h| ≤ R₀ := by
      have := (Complex.abs_im_le_norm z_bl).trans hnorm
      simpa [z_bl] using this
    rw [abs_le] at hre him
    have hceil : R₀ / h ≤ (⌈R₀ / h⌉ : ℝ) := Int.le_ceil _
    have hR₀_le : R₀ ≤ (⌈R₀ / h⌉ : ℝ) * h := (div_le_iff₀ hh_pos).1 hceil
    have hx₀_pos := hx₀_Ioo.1; have hx₀_lt := hx₀_Ioo.2
    have hy₀_pos := hy₀_Ioo.1; have hy₀_lt := hy₀_Ioo.2
    have hp1_hi : p.1 ≤ M - 1 := by
      have h1 : (p.1 : ℝ) * h < ((M - 1 : ℤ) : ℝ) * h := by
        dsimp [M]; push_cast; linarith
      have h2 : (p.1 : ℝ) < ((M - 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 hh_pos.le
      exact le_of_lt (by exact_mod_cast h2)
    have hp1_lo : -(M - 1) ≤ p.1 := by
      have h1 : ((-(M - 1) : ℤ) : ℝ) * h < (p.1 : ℝ) * h := by
        dsimp [M]; push_cast; linarith
      have h2 : ((-(M - 1) : ℤ) : ℝ) < (p.1 : ℝ) := lt_of_mul_lt_mul_right h1 hh_pos.le
      exact le_of_lt (by exact_mod_cast h2)
    have hp2_hi : p.2 ≤ M - 1 := by
      have h1 : (p.2 : ℝ) * h < ((M - 1 : ℤ) : ℝ) * h := by
        dsimp [M]; push_cast; linarith
      have h2 : (p.2 : ℝ) < ((M - 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 hh_pos.le
      exact le_of_lt (by exact_mod_cast h2)
    have hp2_lo : -(M - 1) ≤ p.2 := by
      have h1 : ((-(M - 1) : ℤ) : ℝ) * h < (p.2 : ℝ) * h := by
        dsimp [M]; push_cast; linarith
      have h2 : ((-(M - 1) : ℤ) : ℝ) < (p.2 : ℝ) := lt_of_mul_lt_mul_right h1 hh_pos.le
      exact le_of_lt (by exact_mod_cast h2)
    exact ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩
  -- Step 5: compute `∑ p ∈ 𝒜, rectInt F (square p) = 2πi ∑_{j ∈ s, lam j ∈ G} c j`.
  have hcell_rect_sum :
      ∀ p : ℤ × ℤ,
        rectInt F (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
          (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) =
        ∑ j ∈ s, c j *
          rectInt (fun w => (w - lam j)⁻¹) (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
            (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) := by
    intro p
    have hint_horiz : ∀ (l : ℤ) (j : ι), j ∈ s →
        IntervalIntegrable
          (fun x : ℝ => c j * (((x : ℂ) + ((y₀ + (l : ℝ) * h : ℝ) : ℂ) * Complex.I) - lam j)⁻¹)
          MeasureTheory.volume (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h) := by
      intro l j hj
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      have hne : ((x : ℂ) + ((y₀ + (l : ℝ) * h : ℝ) : ℂ) * Complex.I) - lam j ≠ 0 := by
        intro h0
        have him := congrArg Complex.im (sub_eq_zero.1 h0)
        simp at him
        exact hy₀_avoid j hj l him.symm
      exact (continuousAt_const.mul (ContinuousAt.inv₀
        ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const)
        hne)).continuousWithinAt
    have hint_vert : ∀ (k : ℤ) (j : ι), j ∈ s →
        IntervalIntegrable
          (fun y : ℝ => c j * ((((x₀ + (k : ℝ) * h : ℝ) : ℂ) + (y : ℂ) * Complex.I) - lam j)⁻¹)
          MeasureTheory.volume (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) := by
      intro k j hj
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hne : (((x₀ + (k : ℝ) * h : ℝ) : ℂ) + (y : ℂ) * Complex.I) - lam j ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re (sub_eq_zero.1 h0)
        simp at hre
        exact hx₀_avoid j hj k hre.symm
      exact (continuousAt_const.mul (ContinuousAt.inv₀
        ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const) hne)).continuousWithinAt
    unfold rectInt
    dsimp [F]
    rw [intervalIntegral.integral_finsetSum (fun j hj => hint_horiz p.2 j hj),
        intervalIntegral.integral_finsetSum (fun j hj => hint_horiz (p.2 + 1) j hj),
        intervalIntegral.integral_finsetSum (fun j hj => hint_vert (p.1 + 1) j hj),
        intervalIntegral.integral_finsetSum (fun j hj => hint_vert p.1 j hj)]
    simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hLHS :
      ∑ p ∈ 𝒜,
        rectInt F (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
          (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) =
      2 * Real.pi * Complex.I * ∑ j ∈ s with lam j ∈ G, c j := by
    simp_rw [hcell_rect_sum]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum]
    by_cases hjG : lam j ∈ G
    · simp only [hjG, ↓reduceIte]
      let p₀ : ℤ × ℤ := (⌊((lam j).re - x₀) / h⌋, ⌊((lam j).im - y₀) / h⌋)
      have hp₀_lt_re : x₀ + (p₀.1 : ℝ) * h < (lam j).re := by
        have hle : (p₀.1 : ℝ) ≤ ((lam j).re - x₀) / h := Int.floor_le _
        have hmul : (p₀.1 : ℝ) * h ≤ (lam j).re - x₀ := (le_div_iff₀ hh_pos).1 hle
        refine lt_of_le_of_ne (by linarith) ?_
        intro hEq
        exact hx₀_avoid j hj p₀.1 hEq.symm
      have hp₀_gt_re : (lam j).re < x₀ + ((p₀.1 + 1 : ℤ) : ℝ) * h := by
        have hlt : ((lam j).re - x₀) / h < (p₀.1 : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : (lam j).re - x₀ < ((p₀.1 : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).1 hlt
        push_cast; linarith
      have hp₀_lt_im : y₀ + (p₀.2 : ℝ) * h < (lam j).im := by
        have hle : (p₀.2 : ℝ) ≤ ((lam j).im - y₀) / h := Int.floor_le _
        have hmul : (p₀.2 : ℝ) * h ≤ (lam j).im - y₀ := (le_div_iff₀ hh_pos).1 hle
        refine lt_of_le_of_ne (by linarith) ?_
        intro hEq
        exact hy₀_avoid j hj p₀.2 hEq.symm
      have hp₀_gt_im : (lam j).im < y₀ + ((p₀.2 + 1 : ℤ) : ℝ) * h := by
        have hlt : ((lam j).im - y₀) / h < (p₀.2 : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : (lam j).im - y₀ < ((p₀.2 : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).1 hlt
        push_cast; linarith
      have hlam_sq : lam j ∈ gridSq x₀ y₀ h p₀ :=
        ⟨hp₀_lt_re.le, hp₀_gt_re.le, hp₀_lt_im.le, hp₀_gt_im.le⟩
      have hp₀_sub_G : gridSq x₀ y₀ h p₀ ⊆ G := by
        intro w hw
        have hdist : dist w (lam j) < r_in := by
          rw [dist_eq_norm]
          exact lt_of_le_of_lt (norm_sub_le_two_mul_h_of_mem_gridSq hh_pos hw hlam_sq) h2h_lt_rin
        exact hr_in_sub j hj hjG hdist
      have hp₀_bbox : p₀ ∈ bbox := by
        have hnorm := hG_norm (lam j) hjG
        have hre : |(lam j).re| ≤ R₀ := (Complex.abs_re_le_norm _).trans hnorm
        have him : |(lam j).im| ≤ R₀ := (Complex.abs_im_le_norm _).trans hnorm
        rw [abs_le] at hre him
        have hR₀_le : R₀ ≤ (⌈R₀ / h⌉ : ℝ) * h := (div_le_iff₀ hh_pos).1 (Int.le_ceil _)
        have hx₀_pos := hx₀_Ioo.1; have hx₀_lt := hx₀_Ioo.2
        have hy₀_pos := hy₀_Ioo.1; have hy₀_lt := hy₀_Ioo.2
        have h1_lo : -M ≤ p₀.1 := by
          have : ((-M : ℤ) : ℝ) * h < (p₀.1 : ℝ) * h := by
            dsimp [M]; push_cast at hp₀_gt_re ⊢; linarith
          exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right this hh_pos.le)
        have h1_hi : p₀.1 ≤ M := by
          have : (p₀.1 : ℝ) * h < (M : ℝ) * h := by
            dsimp [M]; push_cast; linarith
          exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right this hh_pos.le)
        have h2_lo : -M ≤ p₀.2 := by
          have : ((-M : ℤ) : ℝ) * h < (p₀.2 : ℝ) * h := by
            dsimp [M]; push_cast at hp₀_gt_im ⊢; linarith
          exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right this hh_pos.le)
        have h2_hi : p₀.2 ≤ M := by
          have : (p₀.2 : ℝ) * h < (M : ℝ) * h := by
            dsimp [M]; push_cast; linarith
          exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right this hh_pos.le)
        exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1_lo, h1_hi⟩, Finset.mem_Icc.2 ⟨h2_lo, h2_hi⟩⟩
      have hp₀_mem : p₀ ∈ 𝒜 := Finset.mem_filter.2 ⟨hp₀_bbox, hp₀_sub_G⟩
      rw [Finset.sum_eq_single p₀]
      · rw [rectInt_inv_sub_eq_two_pi_I hp₀_lt_re hp₀_gt_re hp₀_lt_im hp₀_gt_im]
        ring
      · intro p _ hp_ne
        refine rectInt_inv_sub_eq_zero_of_notMem (by push_cast; linarith) (by push_cast; linarith) ?_
        intro hmem
        apply hp_ne
        have hp1 : p.1 = p₀.1 := by
          have h1 : (p.1 : ℝ) * h < ((p₀.1 + 1 : ℤ) : ℝ) * h := by linarith [hmem.1, hp₀_gt_re]
          have h2 : (p₀.1 : ℝ) * h < ((p.1 + 1 : ℤ) : ℝ) * h := by linarith [hmem.2.1, hp₀_lt_re]
          have h1' : p.1 < p₀.1 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hh_pos.le
          have h2' : p₀.1 < p.1 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hh_pos.le
          omega
        have hp2 : p.2 = p₀.2 := by
          have h1 : (p.2 : ℝ) * h < ((p₀.2 + 1 : ℤ) : ℝ) * h := by linarith [hmem.2.2.1, hp₀_gt_im]
          have h2 : (p₀.2 : ℝ) * h < ((p.2 + 1 : ℤ) : ℝ) * h := by linarith [hmem.2.2.2, hp₀_lt_im]
          have h1' : p.2 < p₀.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hh_pos.le
          have h2' : p₀.2 < p.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hh_pos.le
          omega
        exact Prod.ext hp1 hp2
      · intro hnot; exact absurd hp₀_mem hnot
    · simp only [hjG, ↓reduceIte]
      have hzero : ∑ p ∈ 𝒜,
          rectInt (fun w => (w - lam j)⁻¹) (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
            (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        refine rectInt_inv_sub_eq_zero_of_notMem (by push_cast; linarith) (by push_cast; linarith) ?_
        intro hmem
        exact hjG ((Finset.mem_filter.1 hp).2 hmem)
      rw [hzero, mul_zero]
  -- Step 6: telescope interior edges of `∑ p ∈ 𝒜, rectInt F (square p)` into 4 boundary sums.
  let horizEdge : ℤ → ℤ → ℂ := fun k l =>
    ∫ x in (x₀ + (k : ℝ) * h)..(x₀ + ((k + 1 : ℤ) : ℝ) * h),
      F ((x : ℂ) + ((y₀ + (l : ℝ) * h : ℝ) : ℂ) * Complex.I)
  let vertEdge : ℤ → ℤ → ℂ := fun k l =>
    ∫ y in (y₀ + (l : ℝ) * h)..(y₀ + ((l + 1 : ℤ) : ℝ) * h),
      F (((x₀ + (k : ℝ) * h : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have htel_grid :
      ∑ p ∈ 𝒜,
        rectInt F (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
          (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) =
      (∑ p ∈ 𝒜 with (p.1, p.2 - 1) ∉ 𝒜, horizEdge p.1 p.2) -
      (∑ p ∈ 𝒜 with (p.1, p.2 + 1) ∉ 𝒜, horizEdge p.1 (p.2 + 1)) +
      Complex.I * (∑ p ∈ 𝒜 with (p.1 + 1, p.2) ∉ 𝒜, vertEdge (p.1 + 1) p.2) -
      Complex.I * (∑ p ∈ 𝒜 with (p.1 - 1, p.2) ∉ 𝒜, vertEdge p.1 p.2) := by
    have hexpand :
        ∑ p ∈ 𝒜,
          rectInt F (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h)
            (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) =
        ((∑ p ∈ 𝒜, horizEdge p.1 p.2) - (∑ p ∈ 𝒜, horizEdge p.1 (p.2 + 1))) +
        Complex.I * ((∑ p ∈ 𝒜, vertEdge (p.1 + 1) p.2) - (∑ p ∈ 𝒜, vertEdge p.1 p.2)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [rectInt, horizEdge, vertEdge]
      ring
    have hH_cancel :
        ∑ p ∈ 𝒜 with (p.1, p.2 - 1) ∈ 𝒜, horizEdge p.1 p.2 =
          ∑ p ∈ 𝒜 with (p.1, p.2 + 1) ∈ 𝒜, horizEdge p.1 (p.2 + 1) := by
      refine Finset.sum_nbij (fun p => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpA, hdn⟩
        exact Finset.mem_filter.2 ⟨hdn, by simpa using hpA⟩
      · intro p₁ _ p₂ _ hEq
        dsimp at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext h1 (by omega)
      · intro q hq
        rcases Finset.mem_filter.1 hq with ⟨hqA, hup⟩
        refine ⟨(q.1, q.2 + 1), Finset.mem_filter.2 ⟨hup, by simpa using hqA⟩, ?_⟩
        dsimp
        exact Prod.ext rfl (by omega)
      · intro p _
        dsimp
        rw [sub_add_cancel]
    have hV_cancel :
        ∑ p ∈ 𝒜 with (p.1 + 1, p.2) ∈ 𝒜, vertEdge (p.1 + 1) p.2 =
          ∑ p ∈ 𝒜 with (p.1 - 1, p.2) ∈ 𝒜, vertEdge p.1 p.2 := by
      refine Finset.sum_nbij (fun p => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpA, hrt⟩
        exact Finset.mem_filter.2 ⟨hrt, by simpa using hpA⟩
      · intro p₁ _ p₂ _ hEq
        dsimp at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      · intro q hq
        rcases Finset.mem_filter.1 hq with ⟨hqA, hlt⟩
        refine ⟨(q.1 - 1, q.2), Finset.mem_filter.2 ⟨hlt, by simpa using hqA⟩, ?_⟩
        dsimp
        exact Prod.ext (by omega) rfl
      · intro p _; rfl
    have hH1 := (Finset.sum_filter_add_sum_filter_not 𝒜 (fun p => (p.1, p.2 - 1) ∈ 𝒜)
      (fun p => horizEdge p.1 p.2)).symm
    have hH2 := (Finset.sum_filter_add_sum_filter_not 𝒜 (fun p => (p.1, p.2 + 1) ∈ 𝒜)
      (fun p => horizEdge p.1 (p.2 + 1))).symm
    have hV1 := (Finset.sum_filter_add_sum_filter_not 𝒜 (fun p => (p.1 + 1, p.2) ∈ 𝒜)
      (fun p => vertEdge (p.1 + 1) p.2)).symm
    have hV2 := (Finset.sum_filter_add_sum_filter_not 𝒜 (fun p => (p.1 - 1, p.2) ∈ 𝒜)
      (fun p => vertEdge p.1 p.2)).symm
    rw [hexpand, hH1, hH2, hV1, hV2, hH_cancel, hV_cancel]
    ring
  -- Step 7: bound each of the 4 boundary sums by `16 * ∫₀^{2π} (‖F(γa t)‖ + ε) ‖γa' t‖ dt`.
  let baseInt : ℝ → ℝ := fun t => (‖F (γa t)‖ + ε) * ‖γa' t‖
  have hbase_cont : Continuous baseInt := (hFγ_cont.norm.add continuous_const).mul hγ'_cont.norm
  have hbase_nonneg : ∀ t : ℝ, 0 ≤ baseInt t := fun t =>
    mul_nonneg (add_nonneg (norm_nonneg _) hε_pos.le) (norm_nonneg _)
  have hsum_dir_bound :
      ∀ (B : Finset (ℤ × ℤ)) (edgeVal : ℤ × ℤ → ℂ),
        (∀ q ∈ B, ‖edgeVal q‖ ≤
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t) →
        ‖∑ q ∈ B, edgeVal q‖ ≤ 16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t := by
    intro B edgeVal hbd
    have hint_q : ∀ q ∈ B,
        IntervalIntegrable (fun t => (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t)
          MeasureTheory.volume 0 (2 * Real.pi) := by
      intro q _
      have heq : (fun t => (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t) =
          (γa ⁻¹' box3 x₀ y₀ h q).indicator baseInt := by
        ext t; by_cases hmem : γa t ∈ box3 x₀ y₀ h q <;> simp [hmem]
      rw [heq]
      exact intervalIntegrable_indicator_of_continuous
        ((isClosed_box3 x₀ y₀ h q).preimage hγ_cont).measurableSet hbase_cont 0 (2 * Real.pi)
    calc
      ‖∑ q ∈ B, edgeVal q‖ ≤ ∑ q ∈ B, ‖edgeVal q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ B, ∫ t in (0 : ℝ)..(2 * Real.pi),
            (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t :=
        Finset.sum_le_sum hbd
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi),
            ∑ q ∈ B, (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t :=
        (intervalIntegral.integral_finsetSum hint_q).symm
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (16 : ℝ) * baseInt t := by
        have hsum_int : IntervalIntegrable
            (fun t => ∑ q ∈ B, (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t)
            MeasureTheory.volume 0 (2 * Real.pi) := by
          have hfun_eq :
              (fun t => ∑ q ∈ B, (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t) =
                ∑ q ∈ B, fun t => (box3 x₀ y₀ h q).indicator (fun _ => (1 : ℝ)) (γa t) * baseInt t := by
            ext t
            simp
          rw [hfun_eq]
          exact IntervalIntegrable.sum B hint_q
        refine intervalIntegral.integral_mono_on (by positivity)
          hsum_int
          ((continuous_const.mul hbase_cont).intervalIntegrable 0 (2 * Real.pi)) fun t _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_indicator_box3_le_sixteen hh_pos B (γa t))
          (hbase_nonneg t)
      _ = 16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t :=
        intervalIntegral.integral_const_mul _ _
  -- Helper: any neighbor `q ∉ 𝒜` of `p ∈ 𝒜` satisfies `¬ gridSq q ⊆ G`.
  have hnot_sub_of_nbr : ∀ {p q : ℤ × ℤ}, p ∈ 𝒜 → q ∉ 𝒜 →
      |q.1 - p.1| ≤ 1 → |q.2 - p.2| ≤ 1 → ¬ gridSq x₀ y₀ h q ⊆ G := by
    intro p q hp hq h1 h2 hsub
    have hm := h𝒜_margin p hp
    have hq_bbox : q ∈ bbox := by
      refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
      all_goals (rw [abs_le] at h1 h2; omega)
    exact hq (Finset.mem_filter.2 ⟨hq_bbox, hsub⟩)
  -- Direction 1: bottom edges of `𝒜` (top edges of `q = (p.1, p.2 - 1) ∉ 𝒜`).
  have hB1 : ‖∑ p ∈ 𝒜 with (p.1, p.2 - 1) ∉ 𝒜, horizEdge p.1 p.2‖ ≤
      16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t := by
    let B1 : Finset (ℤ × ℤ) := (𝒜.filter fun p => (p.1, p.2 - 1) ∉ 𝒜).image fun p => (p.1, p.2 - 1)
    have heq : ∑ p ∈ 𝒜 with (p.1, p.2 - 1) ∉ 𝒜, horizEdge p.1 p.2 =
        ∑ q ∈ B1, horizEdge q.1 (q.2 + 1) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => by simp
      · intro p₁ _ p₂ _ hEq
        dsimp at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext h1 (by omega)
    rw [heq]
    refine hsum_dir_bound B1 (fun q => horizEdge q.1 (q.2 + 1)) fun q hq => ?_
    rcases Finset.mem_image.1 hq with ⟨p, hp_flt, rfl⟩
    rcases Finset.mem_filter.1 hp_flt with ⟨hpA, hq_notA⟩
    have hq_not_sub : ¬ gridSq x₀ y₀ h (p.1, p.2 - 1) ⊆ G :=
      hnot_sub_of_nbr hpA hq_notA (by simp) (by norm_num)
    let seg : ℝ → ℂ := fun x => (x : ℂ) + ((y₀ + (p.2 : ℝ) * h : ℝ) : ℂ) * Complex.I
    have hseg_sq : ∀ x ∈ Set.Icc (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h),
        seg x ∈ gridSq x₀ y₀ h (p.1, p.2 - 1) := by
      intro x hx
      have him : (seg x).im = y₀ + (p.2 : ℝ) * h := by simp [seg]
      refine ⟨by simpa [seg] using hx.1, by simpa [seg] using hx.2, ?_, ?_⟩
      · rw [him]; push_cast; linarith
      · rw [him]; push_cast; linarith
    have hu_in_G : seg (x₀ + (p.1 : ℝ) * h) ∈ G := by
      apply (Finset.mem_filter.1 hpA).2
      refine ⟨by simp [seg], ?_, by simp [seg], ?_⟩ <;> (simp [seg]; linarith)
    obtain ⟨q_pt, hq_fr, hq_sq⟩ := exists_frontier_mem_gridSq hG_open
      (hseg_sq _ ⟨le_rfl, by push_cast; linarith⟩) hu_in_G hq_not_sub
    have hq_S : q_pt ∈ S := frontier_hole_subset_poly_sphere a hlam₀ hG_bdd hq_fr
    have hlen : (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h) - (x₀ + (p.1 : ℝ) * h) = h := by push_cast; ring
    have hres := edge_norm_le_box3_integral a F hh_pos hh_lt_δ₀ h4h_lt_δ₁ h4h_lt_η hdiam
      hF_cont_N hF_uc_le hq_S hq_sq hlen (Complex.continuous_ofReal.add continuous_const) hseg_sq
    simpa [horizEdge, seg, baseInt, γa, γa'] using hres
  -- Direction 2: top edges of `𝒜` (bottom edges of `q = (p.1, p.2 + 1) ∉ 𝒜`).
  have hB2 : ‖∑ p ∈ 𝒜 with (p.1, p.2 + 1) ∉ 𝒜, horizEdge p.1 (p.2 + 1)‖ ≤
      16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t := by
    let B2 : Finset (ℤ × ℤ) := (𝒜.filter fun p => (p.1, p.2 + 1) ∉ 𝒜).image fun p => (p.1, p.2 + 1)
    have heq : ∑ p ∈ 𝒜 with (p.1, p.2 + 1) ∉ 𝒜, horizEdge p.1 (p.2 + 1) =
        ∑ q ∈ B2, horizEdge q.1 q.2 := by
      rw [Finset.sum_image]
      intro p₁ _ p₂ _ hEq
      dsimp at hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext h1 (by omega)
    rw [heq]
    refine hsum_dir_bound B2 (fun q => horizEdge q.1 q.2) fun q hq => ?_
    rcases Finset.mem_image.1 hq with ⟨p, hp_flt, rfl⟩
    rcases Finset.mem_filter.1 hp_flt with ⟨hpA, hq_notA⟩
    have hq_not_sub : ¬ gridSq x₀ y₀ h (p.1, p.2 + 1) ⊆ G :=
      hnot_sub_of_nbr hpA hq_notA (by simp) (by norm_num)
    let seg : ℝ → ℂ := fun x => (x : ℂ) + ((y₀ + ((p.2 + 1 : ℤ) : ℝ) * h : ℝ) : ℂ) * Complex.I
    have hseg_sq : ∀ x ∈ Set.Icc (x₀ + (p.1 : ℝ) * h) (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h),
        seg x ∈ gridSq x₀ y₀ h (p.1, p.2 + 1) := by
      intro x hx
      have him : (seg x).im = y₀ + ((p.2 + 1 : ℤ) : ℝ) * h := by simp [seg]
      refine ⟨by simpa [seg] using hx.1, by simpa [seg] using hx.2, ?_, ?_⟩
      · rw [him]
      · rw [him]; push_cast; linarith
    have hu_in_G : seg (x₀ + (p.1 : ℝ) * h) ∈ G := by
      apply (Finset.mem_filter.1 hpA).2
      refine ⟨by simp [seg], ?_, ?_, by simp [seg]⟩ <;> (simp [seg]; linarith)
    obtain ⟨q_pt, hq_fr, hq_sq⟩ := exists_frontier_mem_gridSq hG_open
      (hseg_sq _ ⟨le_rfl, by push_cast; linarith⟩) hu_in_G hq_not_sub
    have hq_S : q_pt ∈ S := frontier_hole_subset_poly_sphere a hlam₀ hG_bdd hq_fr
    have hlen : (x₀ + ((p.1 + 1 : ℤ) : ℝ) * h) - (x₀ + (p.1 : ℝ) * h) = h := by push_cast; ring
    have hres := edge_norm_le_box3_integral a F hh_pos hh_lt_δ₀ h4h_lt_δ₁ h4h_lt_η hdiam
      hF_cont_N hF_uc_le hq_S hq_sq hlen (Complex.continuous_ofReal.add continuous_const) hseg_sq
    simpa [horizEdge, seg, baseInt, γa, γa'] using hres
  -- Direction 3: right edges of `𝒜` (left edges of `q = (p.1 + 1, p.2) ∉ 𝒜`).
  have hB3 : ‖∑ p ∈ 𝒜 with (p.1 + 1, p.2) ∉ 𝒜, vertEdge (p.1 + 1) p.2‖ ≤
      16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t := by
    let B3 : Finset (ℤ × ℤ) := (𝒜.filter fun p => (p.1 + 1, p.2) ∉ 𝒜).image fun p => (p.1 + 1, p.2)
    have heq : ∑ p ∈ 𝒜 with (p.1 + 1, p.2) ∉ 𝒜, vertEdge (p.1 + 1) p.2 =
        ∑ q ∈ B3, vertEdge q.1 q.2 := by
      rw [Finset.sum_image]
      intro p₁ _ p₂ _ hEq
      dsimp at hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    rw [heq]
    refine hsum_dir_bound B3 (fun q => vertEdge q.1 q.2) fun q hq => ?_
    rcases Finset.mem_image.1 hq with ⟨p, hp_flt, rfl⟩
    rcases Finset.mem_filter.1 hp_flt with ⟨hpA, hq_notA⟩
    have hq_not_sub : ¬ gridSq x₀ y₀ h (p.1 + 1, p.2) ⊆ G :=
      hnot_sub_of_nbr hpA hq_notA (by norm_num) (by simp)
    let seg : ℝ → ℂ := fun y => ((x₀ + ((p.1 + 1 : ℤ) : ℝ) * h : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hseg_sq : ∀ y ∈ Set.Icc (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h),
        seg y ∈ gridSq x₀ y₀ h (p.1 + 1, p.2) := by
      intro y hy
      refine ⟨?_, ?_, by simpa [seg] using hy.1, by simpa [seg] using hy.2⟩
      · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        push_cast; linarith
      · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        push_cast; linarith
    have hu_in_G : seg (y₀ + (p.2 : ℝ) * h) ∈ G := by
      apply (Finset.mem_filter.1 hpA).2
      refine ⟨?_, by simp [seg], by simp [seg], ?_⟩ <;> (simp [seg]; linarith)
    obtain ⟨q_pt, hq_fr, hq_sq⟩ := exists_frontier_mem_gridSq hG_open
      (hseg_sq _ ⟨le_rfl, by push_cast; linarith⟩) hu_in_G hq_not_sub
    have hq_S : q_pt ∈ S := frontier_hole_subset_poly_sphere a hlam₀ hG_bdd hq_fr
    have hlen : (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) - (y₀ + (p.2 : ℝ) * h) = h := by push_cast; ring
    have hres := edge_norm_le_box3_integral a F hh_pos hh_lt_δ₀ h4h_lt_δ₁ h4h_lt_η hdiam
      hF_cont_N hF_uc_le hq_S hq_sq hlen
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hseg_sq
    simpa [vertEdge, seg, baseInt, γa, γa'] using hres
  -- Direction 4: left edges of `𝒜` (right edges of `q = (p.1 - 1, p.2) ∉ 𝒜`).
  have hB4 : ‖∑ p ∈ 𝒜 with (p.1 - 1, p.2) ∉ 𝒜, vertEdge p.1 p.2‖ ≤
      16 * ∫ t in (0 : ℝ)..(2 * Real.pi), baseInt t := by
    let B4 : Finset (ℤ × ℤ) := (𝒜.filter fun p => (p.1 - 1, p.2) ∉ 𝒜).image fun p => (p.1 - 1, p.2)
    have heq : ∑ p ∈ 𝒜 with (p.1 - 1, p.2) ∉ 𝒜, vertEdge p.1 p.2 =
        ∑ q ∈ B4, vertEdge (q.1 + 1) q.2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => by simp
      · intro p₁ _ p₂ _ hEq
        dsimp at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
    rw [heq]
    refine hsum_dir_bound B4 (fun q => vertEdge (q.1 + 1) q.2) fun q hq => ?_
    rcases Finset.mem_image.1 hq with ⟨p, hp_flt, rfl⟩
    rcases Finset.mem_filter.1 hp_flt with ⟨hpA, hq_notA⟩
    have hq_not_sub : ¬ gridSq x₀ y₀ h (p.1 - 1, p.2) ⊆ G :=
      hnot_sub_of_nbr hpA hq_notA (by norm_num) (by simp)
    let seg : ℝ → ℂ := fun y => ((x₀ + (p.1 : ℝ) * h : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hseg_sq : ∀ y ∈ Set.Icc (y₀ + (p.2 : ℝ) * h) (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h),
        seg y ∈ gridSq x₀ y₀ h (p.1 - 1, p.2) := by
      intro y hy
      refine ⟨?_, ?_, by simpa [seg] using hy.1, by simpa [seg] using hy.2⟩
      · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        push_cast; linarith
      · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        push_cast; linarith
    have hu_in_G : seg (y₀ + (p.2 : ℝ) * h) ∈ G := by
      apply (Finset.mem_filter.1 hpA).2
      refine ⟨by simp [seg], ?_, by simp [seg], ?_⟩ <;> (simp [seg]; linarith)
    obtain ⟨q_pt, hq_fr, hq_sq⟩ := exists_frontier_mem_gridSq hG_open
      (hseg_sq _ ⟨le_rfl, by push_cast; linarith⟩) hu_in_G hq_not_sub
    have hq_S : q_pt ∈ S := frontier_hole_subset_poly_sphere a hlam₀ hG_bdd hq_fr
    have hlen : (y₀ + ((p.2 + 1 : ℤ) : ℝ) * h) - (y₀ + (p.2 : ℝ) * h) = h := by push_cast; ring
    have hres := edge_norm_le_box3_integral a F hh_pos hh_lt_δ₀ h4h_lt_δ₁ h4h_lt_η hdiam
      hF_cont_N hF_uc_le hq_S hq_sq hlen
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hseg_sq
    simpa [vertEdge, seg, baseInt, γa, γa'] using hres
  -- Step 8: combine the 4 directions via the triangle inequality.
  have hnorm_lhs :
      ‖2 * Real.pi * Complex.I * ∑ j ∈ s with lam j ∈ G, c j‖ =
        2 * Real.pi * ‖∑ j ∈ s with lam j ∈ G, c j‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [← hnorm_lhs, ← hLHS, htel_grid]
  set S1 := ∑ p ∈ 𝒜 with (p.1, p.2 - 1) ∉ 𝒜, horizEdge p.1 p.2
  set S2 := ∑ p ∈ 𝒜 with (p.1, p.2 + 1) ∉ 𝒜, horizEdge p.1 (p.2 + 1)
  set S3 := ∑ p ∈ 𝒜 with (p.1 + 1, p.2) ∉ 𝒜, vertEdge (p.1 + 1) p.2
  set S4 := ∑ p ∈ 𝒜 with (p.1 - 1, p.2) ∉ 𝒜, vertEdge p.1 p.2
  have htri : ‖S1 - S2 + Complex.I * S3 - Complex.I * S4‖ ≤ ‖S1‖ + ‖S2‖ + ‖S3‖ + ‖S4‖ := by
    have h1 : ‖S1 - S2 + Complex.I * S3 - Complex.I * S4‖ ≤
        ‖S1 - S2 + Complex.I * S3‖ + ‖Complex.I * S4‖ := norm_sub_le _ _
    have h2 : ‖S1 - S2 + Complex.I * S3‖ ≤ ‖S1 - S2‖ + ‖Complex.I * S3‖ := norm_add_le _ _
    have h3 : ‖S1 - S2‖ ≤ ‖S1‖ + ‖S2‖ := norm_sub_le _ _
    have hI3 : ‖Complex.I * S3‖ = ‖S3‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hI4 : ‖Complex.I * S4‖ = ‖S4‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  linarith [htri, hB1, hB2, hB3, hB4]

end RectangularGrid

/-! ## Part 3: `ℓ¹` resolvent regularity, radial boundary limits, and Parseval -/

section L1Parseval

/-- An `ℓ²(ℕ)` sequence is `ℓ¹`-summable. -/
private def IsL1 (f : Ell2Nat) : Prop :=
  Summable fun n : ℕ => ‖f n‖

private theorem isL1_zero : IsL1 0 := by
  simp [IsL1]

private theorem isL1_e0 : IsL1 e0 := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  simp [e0_apply_succ]

private theorem IsL1.add {f g : Ell2Nat} (hf : IsL1 f) (hg : IsL1 g) : IsL1 (f + g) := by
  refine (Summable.add hf hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  exact norm_add_le (f n) (g n)

private theorem IsL1.smul (c : ℂ) {f : Ell2Nat} (hf : IsL1 f) : IsL1 (c • f) := by
  refine (hf.mul_left ‖c‖).congr fun n => ?_
  simp

private theorem IsL1.sum {ι : Type*} (s : Finset ι) {f : ι → Ell2Nat}
    (hf : ∀ i ∈ s, IsL1 (f i)) : IsL1 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL1_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Explicit `ℓ¹` inversion of `S - rI` when `1 < ‖r‖`. -/
private theorem exists_isL1_shiftOp_sub_smul {r : ℂ} (hr : 1 < ‖r‖) {x : Ell2Nat} (hx : IsL1 x) :
    ∃ y : Ell2Nat, IsL1 y ∧ (shiftOp - algebraMap ℂ _ r) y = x := by
  have hr_ne : r ≠ 0 := fun h => by rw [h, norm_zero] at hr; linarith
  let yfn : ℕ → ℂ := fun n => -∑ k ∈ Finset.range (n + 1), r⁻¹ ^ (k + 1) * x (n - k)
  let q : ℝ := ‖r‖⁻¹
  have hq_nonneg : 0 ≤ q := inv_nonneg.2 (norm_nonneg r)
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ hr
  have hq_sum : Summable fun k : ℕ => q ^ (k + 1) := by
    have := (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left q
    exact this.congr fun k => by rw [pow_succ']
  have hy_l1 : Summable fun n : ℕ => ‖yfn n‖ := by
    refine summable_of_sum_range_le (c := (∑' k : ℕ, q ^ (k + 1)) * (∑' m : ℕ, ‖x m‖))
      (fun _ => norm_nonneg _) fun N => ?_
    have hstep1 : ∑ n ∈ Finset.range N, ‖yfn n‖ ≤
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) * ‖x (n - k)‖ := by
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp [yfn]
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_pow, norm_inv]
    let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range N).sigma fun n => Finset.range (n + 1)
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hφ_inj : Set.InjOn φ (T : Set (Σ _ : ℕ, ℕ)) := by
      intro p hp p' hp' hEq
      have hp1 : p.2 ≤ p.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).2)
      have hp2 : p'.2 ≤ p'.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp').2)
      have h2 : p.2 = p'.2 := congrArg Prod.fst hEq
      have hsub : p.1 - p.2 = p'.1 - p'.2 := congrArg Prod.snd hEq
      have h1 : p.1 = p'.1 := by omega
      cases p; cases p'
      dsimp at h1 h2
      subst h1; subst h2; rfl
    have hφ_sub : T.image φ ⊆ Finset.range N ×ˢ Finset.range N := by
      intro ab hab
      rcases Finset.mem_image.1 hab with ⟨p, hp, rfl⟩
      rcases Finset.mem_sigma.1 hp with ⟨hp1, hp2⟩
      rw [Finset.mem_range] at hp1 hp2
      dsimp [φ]
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    have hsigma :
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) * ‖x (n - k)‖ =
          ∑ ab ∈ T.image φ, q ^ (ab.1 + 1) * ‖x ab.2‖ := by
      rw [Finset.sum_image hφ_inj, Finset.sum_sigma]
    have hle_prod :
        ∑ ab ∈ T.image φ, q ^ (ab.1 + 1) * ‖x ab.2‖ ≤
          ∑ ab ∈ Finset.range N ×ˢ Finset.range N, q ^ (ab.1 + 1) * ‖x ab.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ =>
        mul_nonneg (pow_nonneg hq_nonneg _) (norm_nonneg _)
    have hprod_eq :
        ∑ ab ∈ Finset.range N ×ˢ Finset.range N, q ^ (ab.1 + 1) * ‖x ab.2‖ =
          (∑ k ∈ Finset.range N, q ^ (k + 1)) * (∑ m ∈ Finset.range N, ‖x m‖) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hle_tsum :
        (∑ k ∈ Finset.range N, q ^ (k + 1)) * (∑ m ∈ Finset.range N, ‖x m‖) ≤
          (∑' k : ℕ, q ^ (k + 1)) * (∑' m : ℕ, ‖x m‖) :=
      mul_le_mul
        (hq_sum.sum_le_tsum (Finset.range N) fun _ _ => pow_nonneg hq_nonneg _)
        (hx.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (tsum_nonneg fun _ => pow_nonneg hq_nonneg _)
    linarith
  have hy_l2 : Memℓp yfn 2 := by
    rw [memℓp_two_iff]
    refine (hy_l1.mul_left (∑' k : ℕ, ‖yfn k‖)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hy_l1.le_tsum n fun k _ => norm_nonneg _) (norm_nonneg _)
  let y : Ell2Nat := ⟨yfn, hy_l2⟩
  refine ⟨y, hy_l1, ?_⟩
  ext n
  cases n with
  | zero =>
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftOp_apply_zero, zero_sub]
    change -(r * yfn 0) = x 0
    dsimp [yfn]
    simp [mul_inv_cancel_left₀ hr_ne]
  | succ n =>
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftOp_apply_succ]
    change yfn n - r * yfn (n + 1) = x (n + 1)
    have hsplit : yfn (n + 1) = r⁻¹ * yfn n - r⁻¹ * x (n + 1) := by
      dsimp [yfn]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hpull : ∑ k ∈ Finset.range (n + 1), r⁻¹ ^ (k + 1 + 1) * x (n - k) =
          r⁻¹ * ∑ k ∈ Finset.range (n + 1), r⁻¹ ^ (k + 1) * x (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', mul_assoc]
      rw [hpull]
      ring
    rw [hsplit]
    have hmul : r * (r⁻¹ * yfn n - r⁻¹ * x (n + 1)) = yfn n - x (n + 1) := by
      rw [mul_sub, mul_inv_cancel_left₀ hr_ne, mul_inv_cancel_left₀ hr_ne]
    rw [hmul]
    ring

/-- Polynomial `ℓ¹` inversion: if `p` has no root in `closedBall 0 1`, then `p(S)` maps `ℓ¹`
onto `ℓ¹`. -/
private theorem exists_isL1_toeplitzPolyOp (p : Polynomial ℂ)
    (hp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, p.eval z ≠ 0) :
    ∀ x : Ell2Nat, IsL1 x → ∃ y : Ell2Nat, IsL1 y ∧ toeplitzPolyOp p y = x := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    intro x hx
    by_cases hd0 : d = 0
    · have hp_eq : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hn.trans hd0)
      have hc0 : p.coeff 0 ≠ 0 := by
        have h0 := hp 0 (by simp)
        rw [hp_eq, Polynomial.eval_C] at h0
        exact h0
      refine ⟨(p.coeff 0)⁻¹ • x, hx.smul _, ?_⟩
      rw [hp_eq]
      simp [toeplitzPolyOp, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc0]
    · have hp_deg_ne : p.degree ≠ 0 := by
        intro h0
        exact hd0 (hn.symm.trans (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h0.le))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg_ne
      have hr_gt : 1 < ‖r‖ := by
        by_contra hle
        push Not at hle
        exact hp r (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle) hr
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.2 hr
      have hp_ne : p ≠ 0 := fun h0 => hp 0 (by simp) (by simp [h0])
      have hq_ne : q ≠ 0 := fun h0 => hp_ne (by simp [hq_eq, h0])
      have hX_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq_deg : q.natDegree < d := by
        have hmul := Polynomial.natDegree_mul hX_ne hq_ne
        rw [← hq_eq, Polynomial.natDegree_X_sub_C, hn] at hmul
        omega
      have hq_no_root : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q.eval z ≠ 0 := by
        intro z hz h0
        have := hp z hz
        rw [hq_eq, Polynomial.eval_mul, h0, mul_zero] at this
        exact this rfl
      obtain ⟨w, hw_l1, hw_eq⟩ := ih q.natDegree hq_deg q hq_no_root rfl x hx
      obtain ⟨y, hy_l1, hy_eq⟩ := exists_isL1_shiftOp_sub_smul hr_gt hw_l1
      refine ⟨y, hy_l1, ?_⟩
      have hfact : toeplitzPolyOp p = toeplitzPolyOp q * (shiftOp - algebraMap ℂ _ r) := by
        rw [hq_eq, mul_comm, toeplitzPolyOp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        rfl
      rw [hfact, mul_apply_eq_comp, hy_eq, hw_eq]

private theorem isL1_neg_resolvent_e0 (a : Polynomial ℂ) {lam : ℂ}
    (hlam : lam ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ) :
    IsL1 ((-resolvent (toeplitzPolyOp a) lam) e0) := by
  have hp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (a - Polynomial.C lam).eval z ≠ 0 := by
    intro z hz h0
    rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h0
    apply hlam
    rw [spectrum_toeplitzPolyOp]
    exact ⟨z, hz, h0⟩
  obtain ⟨y, hy_l1, hy_eq⟩ := exists_isL1_toeplitzPolyOp (a - Polynomial.C lam) hp e0 isL1_e0
  have hop : toeplitzPolyOp (a - Polynomial.C lam) = toeplitzPolyOp a - algebraMap ℂ _ lam := by
    simp [toeplitzPolyOp, map_sub, Polynomial.aeval_C]
  rw [hop] at hy_eq
  have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp a) := not_not.1 hlam
  have hmul : (-resolvent (toeplitzPolyOp a) lam) * (toeplitzPolyOp a - algebraMap ℂ _ lam) = 1 := by
    have h1 := Resolvent.resolvent_mul_eq_one hres
    calc
      (-resolvent (toeplitzPolyOp a) lam) * (toeplitzPolyOp a - algebraMap ℂ _ lam)
          = (-resolvent (toeplitzPolyOp a) lam) * (-(algebraMap ℂ _ lam - toeplitzPolyOp a)) := by
              rw [neg_sub]
      _ = resolvent (toeplitzPolyOp a) lam * (algebraMap ℂ _ lam - toeplitzPolyOp a) := by
              ext f n
              simp [sub_eq_add_neg, add_comm]
      _ = 1 := h1
  have hy_id : (-resolvent (toeplitzPolyOp a) lam) e0 = y := by
    calc
      (-resolvent (toeplitzPolyOp a) lam) e0
          = ((-resolvent (toeplitzPolyOp a) lam) * (toeplitzPolyOp a - algebraMap ℂ _ lam)) y := by
              rw [mul_apply_eq_comp, hy_eq]
      _ = y := by rw [hmul]; rfl
  rwa [hy_id]

/-- Radial limit `r → 1⁻` identifies the boundary Fourier series of a finite linear combination
of resolvent columns `(-resolvent (a(S)) λ_j) e₀` with `∑ c_j (a(e^{it}) - λ_j)⁻¹`. -/
private theorem boundary_tsum_eq_sum_inv
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℂ) (a : Polynomial ℂ)
    (hlam : ∀ j ∈ s, lam j ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ) (t : ℝ) :
    ∑' n : ℕ,
      (∑ j ∈ s, c j • (-resolvent (toeplitzPolyOp a) (lam j)) e0) n *
        Complex.exp ((t : ℂ) * Complex.I) ^ n =
      ∑ j ∈ s, c j * (a.eval (Complex.exp ((t : ℂ) * Complex.I)) - lam j)⁻¹ := by
  let g : Ell2Nat := ∑ j ∈ s, c j • (-resolvent (toeplitzPolyOp a) (lam j)) e0
  have hg_l1 : IsL1 g := IsL1.sum s fun j hj => (isL1_neg_resolvent_e0 a (hlam j hj)).smul (c j)
  let ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  -- LHS continuous on `[0, 1]` by Weierstrass M-test (`continuousOn_tsum`).
  have hL_cont : ContinuousOn (fun r : ℝ => ∑' n : ℕ, g n * ((r : ℂ) * ζ) ^ n) (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun n => ‖g n‖) ?_ hg_l1 ?_
    · intro n
      fun_prop
    · intro n r hr
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, hζ_norm,
        mul_one]
      have hrn : r ^ n ≤ 1 := pow_le_one₀ hr.1 hr.2
      nlinarith [norm_nonneg (g n)]
  -- RHS continuous at `r = 1`.
  have hR_cont : ContinuousAt
      (fun r : ℝ => ∑ j ∈ s, c j * (a.eval ((r : ℂ) * ζ) - lam j)⁻¹) 1 := by
    have hterm : ∀ j ∈ s, ContinuousAt
        (fun r : ℝ => c j * (a.eval ((r : ℂ) * ζ) - lam j)⁻¹) 1 := by
      intro j hj
      refine continuousAt_const.mul (ContinuousAt.inv₀ ?_ ?_)
      · exact (a.continuous.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub continuousAt_const
      · intro h0
        simp only [Complex.ofReal_one, one_mul] at h0
        apply hlam j hj
        rw [spectrum_toeplitzPolyOp]
        refine ⟨ζ, ?_, sub_eq_zero.1 h0⟩
        rw [Metric.mem_closedBall, dist_zero_right, hζ_norm]
    have hsum_cont : ∀ t : Finset ι,
        (∀ j ∈ t, ContinuousAt (fun r : ℝ => c j * (a.eval ((r : ℂ) * ζ) - lam j)⁻¹) 1) →
        ContinuousAt (fun r : ℝ => ∑ j ∈ t, c j * (a.eval ((r : ℂ) * ζ) - lam j)⁻¹) 1 := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simpa using continuousAt_const
      | @insert j t' hj ih =>
        intro ht
        have hfn : (fun r : ℝ => ∑ i ∈ insert j t', c i * (a.eval ((r : ℂ) * ζ) - lam i)⁻¹) =
            fun r : ℝ => c j * (a.eval ((r : ℂ) * ζ) - lam j)⁻¹ +
              ∑ i ∈ t', c i * (a.eval ((r : ℂ) * ζ) - lam i)⁻¹ := by
          ext r; exact Finset.sum_insert hj
        rw [hfn]
        exact (ht j (Finset.mem_insert_self j t')).add
          (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
    exact hsum_cont s hterm
  -- Evaluate along `r_k = 1 - 1 / (k + 2) → 1`.
  let seq : ℕ → ℝ := fun k => 1 - ((k : ℝ) + 2)⁻¹
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.2 (by linarith)
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
  have hseq_lt : ∀ k : ℕ, seq k < 1 := by
    intro k
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.2 (by positivity)
    dsimp [seq]; linarith
  have hseq_within : Filter.Tendsto seq Filter.atTop (nhdsWithin 1 (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
      (Filter.Eventually.of_forall hseq_mem)
  have hL_lim : Filter.Tendsto (fun k => ∑' n : ℕ, g n * ((seq k : ℂ) * ζ) ^ n) Filter.atTop
      (nhds (∑' n : ℕ, g n * ζ ^ n)) := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      (hL_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp hseq_within
  have hR_lim : Filter.Tendsto
      (fun k => ∑ j ∈ s, c j * (a.eval ((seq k : ℂ) * ζ) - lam j)⁻¹) Filter.atTop
      (nhds (∑ j ∈ s, c j * (a.eval ζ - lam j)⁻¹)) := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      hR_cont.tendsto.comp hseq_tendsto
  have hagree : ∀ k : ℕ,
      ∑' n : ℕ, g n * ((seq k : ℂ) * ζ) ^ n =
        ∑ j ∈ s, c j * (a.eval ((seq k : ℂ) * ζ) - lam j)⁻¹ := by
    intro k
    let z : ℂ := (seq k : ℂ) * ζ
    have hz : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hseq_mem k).1, hζ_norm, mul_one]
      exact hseq_lt k
    change evalH2 g z = ∑ j ∈ s, c j * (a.eval z - lam j)⁻¹
    have heval_sum : ∀ (u : Finset ι) (F : ι → Ell2Nat),
        evalH2 (∑ j ∈ u, F j) z = ∑ j ∈ u, evalH2 (F j) z := by
      intro u F
      classical
      induction u using Finset.induction_on with
      | empty => simp [evalH2]
      | @insert j u hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, evalH2_add _ _ hz, ih]
    dsimp [g]
    rw [heval_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [evalH2_smul _ _ hz, evalH2_neg_resolvent_e0 a (not_not.1 (hlam j hj)) hz]
  exact tendsto_nhds_unique hL_lim (by simpa [hagree] using hR_lim)

private theorem trig_ortho (n m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((t : ℂ) * Complex.I) ^ n * star (Complex.exp ((t : ℂ) * Complex.I) ^ m) =
      if n = m then (2 * Real.pi : ℂ) else 0 := by
  have hstar : ∀ t : ℝ,
      Complex.exp ((t : ℂ) * Complex.I) ^ n * star (Complex.exp ((t : ℂ) * Complex.I) ^ m) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((t : ℂ) * Complex.I)) := by
    intro t
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hstar]
  by_cases hnm : n = m
  · subst hnm
    simp [intervalIntegral.integral_const]
  · simp only [hnm, ↓reduceIte]
    let k : ℤ := (n : ℤ) - (m : ℤ)
    have hk0 : (k : ℂ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by dsimp [k]; omega)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => ((k : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((k : ℂ) * ((s : ℂ) * Complex.I)))
          (Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (k : ℂ) * ((s : ℂ) * Complex.I)) ((k : ℂ) * Complex.I) t := by
        simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_mul (k : ℂ)
      have h2 := h1.cexp.const_mul ((k : ℂ) * Complex.I)⁻¹
      have hsimp : ((k : ℂ) * Complex.I)⁻¹ *
          (Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)) * ((k : ℂ) * Complex.I)) =
          Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)) := by
        field_simp [hk0, Complex.I_ne_zero]
      rwa [hsimp] at h2
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      have : (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi]
    simp

/-- Parseval's identity on `[0, 2π]` for every `ℓ¹`-summable sequence `g : Ell2Nat`. -/
private theorem parseval_isL1 (g : Ell2Nat) (hg : IsL1 g) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖∑' n : ℕ, g n * Complex.exp ((t : ℂ) * Complex.I) ^ n‖ ^ 2 =
      2 * Real.pi * ‖g‖ ^ 2 := by
  let S : ℝ → ℂ := fun t => ∑' n : ℕ, g n * Complex.exp ((t : ℂ) * Complex.I) ^ n
  let SN : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.range N, g n * Complex.exp ((t : ℂ) * Complex.I) ^ n
  -- Finite Parseval identity for `SN N`.
  have hfin : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖SN N t‖ ^ 2 =
        2 * Real.pi * ∑ n ∈ Finset.range N, ‖g n‖ ^ 2 := by
    intro N
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hsq_eq : ∀ t : ℝ, ((‖SN N t‖ ^ 2 : ℝ) : ℂ) = SN N t * star (SN N t) := by
      intro t
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsq_eq]
    have hexpand : ∀ t : ℝ, SN N t * star (SN N t) =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (g n * star (g m)) *
            (Complex.exp ((t : ℂ) * Complex.I) ^ n * star (Complex.exp ((t : ℂ) * Complex.I) ^ m)) := by
      intro t
      dsimp [SN]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ n ∈ Finset.range N,
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ∑ m ∈ Finset.range N, (g n * star (g m)) *
              (Complex.exp ((t : ℂ) * Complex.I) ^ n *
                star (Complex.exp ((t : ℂ) * Complex.I) ^ m)) =
            (2 * Real.pi : ℂ) * ((‖g n‖ ^ 2 : ℝ) : ℂ) := by
        intro n hn
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [intervalIntegral.integral_const_mul, trig_ortho]
          rw [Finset.sum_eq_single n]
          · simp only [↓reduceIte]
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            ring
          · intro m _ hmn
            simp [Ne.symm hmn]
          · intro hnot; exact absurd hn hnot
        · intro m _
          refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
          fun_prop
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      push_cast
      rfl
    · intro n _
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      fun_prop
  -- Continuity of `S` on `ℝ` via `continuous_tsum`.
  have hS_cont : Continuous S := by
    refine continuous_tsum (u := fun n => ‖g n‖) (fun n => by fun_prop) hg fun n t => ?_
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  -- Pass `N → ∞`: RHS tends to `2π ‖g‖²` and LHS tends to `∫₀^{2π} ‖S t‖² dt`.
  have hRHS_lim : Filter.Tendsto (fun N => 2 * Real.pi * ∑ n ∈ Finset.range N, ‖g n‖ ^ 2)
      Filter.atTop (nhds (2 * Real.pi * ‖g‖ ^ 2)) := by
    rw [norm_sq_eq_tsum]
    have hsum2 : Summable fun n : ℕ => ‖g n‖ ^ 2 := (memℓp_two_iff _).1 g.2
    exact hsum2.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
  have hLHS_lim : Filter.Tendsto (fun N => ∫ t in (0 : ℝ)..(2 * Real.pi), ‖SN N t‖ ^ 2)
      Filter.atTop (nhds (∫ t in (0 : ℝ)..(2 * Real.pi), ‖S t‖ ^ 2)) := by
    let M₁ : ℝ := ∑' n : ℕ, ‖g n‖
    have hM₁_nonneg : 0 ≤ M₁ := tsum_nonneg fun _ => norm_nonneg _
    let tail : ℕ → ℝ := fun N => M₁ - ∑ n ∈ Finset.range N, ‖g n‖
    have htail_lim : Filter.Tendsto tail Filter.atTop (nhds 0) := by
      have h1 := hg.hasSum.tendsto_sum_nat
      simpa [tail, M₁, sub_self] using (tendsto_const_nhds (x := M₁)).sub h1
    have hbound : ∀ N : ℕ,
        |(∫ t in (0 : ℝ)..(2 * Real.pi), ‖SN N t‖ ^ 2) -
          (∫ t in (0 : ℝ)..(2 * Real.pi), ‖S t‖ ^ 2)| ≤ 2 * Real.pi * (2 * M₁ * tail N) := by
      intro N
      have hSN_cont : Continuous (SN N) := continuous_finsetSum _ fun n _ => by fun_prop
      have hSN_int : IntervalIntegrable (fun t => ‖SN N t‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hSN_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have hS_int : IntervalIntegrable (fun t => ‖S t‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hS_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
      rw [← intervalIntegral.integral_sub hSN_int hS_int]
      have hpw : ∀ t : ℝ, |‖SN N t‖ ^ 2 - ‖S t‖ ^ 2| ≤ 2 * M₁ * tail N := by
        intro t
        have hsumm_t : Summable fun n : ℕ => g n * Complex.exp ((t : ℂ) * Complex.I) ^ n :=
          hg.of_norm_bounded fun n => by
            rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
        have hS_le : ‖S t‖ ≤ M₁ := by
          refine (norm_tsum_le_tsum_norm hsumm_t.norm).trans ?_
          exact le_of_eq (tsum_congr fun n => by
            rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one])
        have hSN_le : ‖SN N t‖ ≤ M₁ := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∑ n ∈ Finset.range N, ‖g n * Complex.exp ((t : ℂ) * Complex.I) ^ n‖ =
              ∑ n ∈ Finset.range N, ‖g n‖ := Finset.sum_congr rfl fun n _ => by
            rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
          rw [h1]
          exact hg.sum_le_tsum _ fun _ _ => norm_nonneg _
        have hdiff_le : ‖SN N t - S t‖ ≤ tail N := by
          have hshift := hsumm_t.sum_add_tsum_nat_add N
          have hsub_eq : SN N t - S t =
              -∑' k : ℕ, g (k + N) * Complex.exp ((t : ℂ) * Complex.I) ^ (k + N) := by
            dsimp [SN, S]
            rw [← hshift]
            ring
          rw [hsub_eq, norm_neg]
          have hsumm_shift : Summable fun k : ℕ =>
              ‖g (k + N) * Complex.exp ((t : ℂ) * Complex.I) ^ (k + N)‖ :=
            (hsumm_t.norm.comp_injective (add_left_injective N))
          refine (norm_tsum_le_tsum_norm hsumm_shift).trans ?_
          have h1 : ∑' k : ℕ, ‖g (k + N) * Complex.exp ((t : ℂ) * Complex.I) ^ (k + N)‖ =
              ∑' k : ℕ, ‖g (k + N)‖ := tsum_congr fun k => by
            rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
          rw [h1]
          have hg_shift := hg.sum_add_tsum_nat_add N
          dsimp [tail, M₁]
          linarith
        have hfact : |‖SN N t‖ ^ 2 - ‖S t‖ ^ 2| = |‖SN N t‖ - ‖S t‖| * (‖SN N t‖ + ‖S t‖) := by
          have : ‖SN N t‖ ^ 2 - ‖S t‖ ^ 2 = (‖SN N t‖ - ‖S t‖) * (‖SN N t‖ + ‖S t‖) := by ring
          rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hfact]
        calc
          |‖SN N t‖ - ‖S t‖| * (‖SN N t‖ + ‖S t‖)
              ≤ ‖SN N t - S t‖ * (2 * M₁) :=
            mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ tail N * (2 * M₁) := mul_le_mul_of_nonneg_right hdiff_le (by linarith)
          _ = 2 * M₁ * tail N := mul_comm _ _
      calc
        |∫ t in (0 : ℝ)..(2 * Real.pi), (‖SN N t‖ ^ 2 - ‖S t‖ ^ 2)|
            = ‖∫ t in (0 : ℝ)..(2 * Real.pi), (‖SN N t‖ ^ 2 - ‖S t‖ ^ 2)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖‖SN N t‖ ^ 2 - ‖S t‖ ^ 2‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ ≤ ∫ _t in (0 : ℝ)..(2 * Real.pi), (2 * M₁ * tail N) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((((hSN_cont.norm.pow 2).sub
              (hS_cont.norm.pow 2)).norm).intervalIntegrable 0 (2 * Real.pi))
            intervalIntegrable_const fun t _ => ?_
          rw [Real.norm_eq_abs]
          exact hpw t
        _ = 2 * Real.pi * (2 * M₁ * tail N) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim0 : Filter.Tendsto (fun N => 2 * Real.pi * (2 * M₁ * tail N)) Filter.atTop (nhds 0) := by
      simpa using (htail_lim.const_mul (2 * M₁)).const_mul (2 * Real.pi)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim0 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · rw [Real.dist_eq]
      exact lt_of_le_of_lt (hbound N) h1
    · have htail_nn : 0 ≤ tail N := by
        dsimp [tail, M₁]
        linarith [hg.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _]
      positivity
  exact tendsto_nhds_unique hLHS_lim (by simpa [hfin] using hRHS_lim)

end L1Parseval

/-! ## Part 4: Cauchy–Schwarz, bounded extension, hole selector, and exact criterion -/

section HoleSelection

private theorem sq_integral_le_two_pi_mul_integral_sq {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), φ t) ^ 2 ≤
      2 * Real.pi * ∫ t in (0 : ℝ)..(2 * Real.pi), (φ t) ^ 2 := by
  let I₁ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), φ t
  let I₂ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), (φ t) ^ 2
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let s : ℝ := I₁ / (2 * Real.pi)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (φ t - s) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le fun t _ => sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..(2 * Real.pi), (φ t - s) ^ 2 =
      I₂ - 2 * s * I₁ + 2 * Real.pi * s ^ 2 := by
    have hfun : (fun t => (φ t - s) ^ 2) = fun t => ((φ t) ^ 2 - (2 * s) * φ t) + s ^ 2 := by
      ext t; ring
    have hint_sq : IntervalIntegrable (fun t => φ t ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hφ.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hint_lin : IntervalIntegrable (fun t => (2 * s) * φ t) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hφ).intervalIntegrable 0 (2 * Real.pi)
    have hint_sub : IntervalIntegrable (fun t => φ t ^ 2 - (2 * s) * φ t) MeasureTheory.volume 0 (2 * Real.pi) :=
      hint_sq.sub hint_lin
    rw [hfun,
        intervalIntegral.integral_add hint_sub intervalIntegrable_const,
        intervalIntegral.integral_sub hint_sq hint_lin,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hexp] at hnn
  have hval : I₂ - 2 * s * I₁ + 2 * Real.pi * s ^ 2 = (2 * Real.pi * I₂ - I₁ ^ 2) / (2 * Real.pi) := by
    dsimp [s]
    field_simp [h2pi_pos.ne']
    ring
  rw [hval, div_nonneg_iff] at hnn
  rcases hnn with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith

open Classical in
/-- Uniform `ℓ²` bound for selecting poles in a bounded resolvent component `G`. -/
private theorem norm_sum_mem_component_le_const_mul_norm
    (a : Polynomial ℂ) {lam₀ : ℂ} (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    (hG_bdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℂ),
        (∀ j ∈ s, lam j ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ) →
        ‖∑ j ∈ s with lam j ∈ connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀, c j‖ ≤
          C * ‖∑ j ∈ s, c j • (-resolvent (toeplitzPolyOp a) (lam j)) e0‖ := by
  let Ma : ℝ := ∑ k ∈ Finset.range (a.derivative.natDegree + 1), ‖a.derivative.coeff k‖
  have hMa_nonneg : 0 ≤ Ma := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hγ'_le : ∀ t : ℝ,
      ‖a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ Ma := by
    intro t
    let ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hζ, mul_one, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_pow, hζ, one_pow, mul_one]
  refine ⟨64 * Ma, by positivity, fun {ι} s c lam hlam => ?_⟩
  let g : Ell2Nat := ∑ j ∈ s, c j • (-resolvent (toeplitzPolyOp a) (lam j)) e0
  have hg_l1 : IsL1 g := IsL1.sum s fun j hj => (isL1_neg_resolvent_e0 a (hlam j hj)).smul (c j)
  let φ : ℝ → ℝ := fun t =>
    ‖∑ j ∈ s, c j * (a.eval (Complex.exp ((t : ℂ) * Complex.I)) - lam j)⁻¹‖
  have hφ_cont : Continuous φ := by
    refine Continuous.norm ?_
    refine continuous_finsetSum s fun j hj => continuous_const.mul ?_
    refine Continuous.inv₀ (((a.continuous.comp (by fun_prop)).sub continuous_const)) fun t h0 => ?_
    apply hlam j hj
    rw [spectrum_toeplitzPolyOp]
    refine ⟨Complex.exp ((t : ℂ) * Complex.I), ?_, sub_eq_zero.1 h0⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have hparseval : ∫ t in (0 : ℝ)..(2 * Real.pi), (φ t) ^ 2 = 2 * Real.pi * ‖g‖ ^ 2 := by
    have hEq : (fun t : ℝ => (φ t) ^ 2) =
        fun t : ℝ => ‖∑' n : ℕ, g n * Complex.exp ((t : ℂ) * Complex.I) ^ n‖ ^ 2 := by
      ext t
      dsimp [φ, g]
      rw [boundary_tsum_eq_sum_inv s c lam a hlam t]
    rw [hEq]
    exact parseval_isL1 g hg_l1
  have hCS_sq : (∫ t in (0 : ℝ)..(2 * Real.pi), φ t) ^ 2 ≤ (2 * Real.pi * ‖g‖) ^ 2 := by
    have h1 := sq_integral_le_two_pi_mul_integral_sq hφ_cont
    rw [hparseval] at h1
    nlinarith
  have hI1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), φ t :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => norm_nonneg _
  have hI1_le : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t ≤ 2 * Real.pi * ‖g‖ := by
    have h2pi_g : 0 ≤ 2 * Real.pi * ‖g‖ := by positivity
    nlinarith
  have hgrid := norm_sum_mem_component_le_integral s c lam a hlam₀ hG_bdd hlam
  have hint_le :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        φ t * ‖a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖ ≤
      Ma * ∫ t in (0 : ℝ)..(2 * Real.pi), φ t := by
    have hγ'_cont : Continuous (fun t : ℝ =>
        a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I))) := by fun_prop
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((hφ_cont.mul hγ'_cont.norm).intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const.mul hφ_cont).intervalIntegrable 0 (2 * Real.pi)) fun t _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hγ'_le t) (norm_nonneg _)
  have hcomb :
      2 * Real.pi * ‖∑ j ∈ s with lam j ∈ connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀, c j‖ ≤
        2 * Real.pi * (64 * Ma * ‖g‖) := by
    have h1 : 2 * Real.pi *
        ‖∑ j ∈ s with lam j ∈ connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀, c j‖ ≤
        64 * (Ma * ∫ t in (0 : ℝ)..(2 * Real.pi), φ t) := by
      calc
        2 * Real.pi *
            ‖∑ j ∈ s with lam j ∈ connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀, c j‖
            ≤ 64 * ∫ t in (0 : ℝ)..(2 * Real.pi),
                φ t * ‖a.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
                  (Complex.I * Complex.exp ((t : ℂ) * Complex.I))‖ := hgrid
        _ ≤ 64 * (Ma * ∫ t in (0 : ℝ)..(2 * Real.pi), φ t) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
    have h2 : Ma * ∫ t in (0 : ℝ)..(2 * Real.pi), φ t ≤ Ma * (2 * Real.pi * ‖g‖) :=
      mul_le_mul_of_nonneg_left hI1_le hMa_nonneg
    nlinarith
  exact le_of_mul_le_mul_left hcomb (by positivity)

/-- **Hole-selection theorem for analytic polynomial Toeplitz operators**: for every polynomial
`a : Polynomial ℂ` and every bounded connected component `G` of `(σ(a(S)))ᶜ`, there exists a
continuous linear functional `L : Ell2Nat →L[ℂ] ℂ` such that the rank-one compact channels
`B = projE0` and `C = rankOneOp e0 L` satisfy
`C (a(S) - λI)⁻¹ B = 1_G(λ) • P_{e₀}` on `(σ(a(S)))ᶜ`. -/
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
  set A := toeplitzPolyOp a
  set K := spectrum ℂ A
  set G := connectedComponentIn Kᶜ lam₀
  obtain ⟨C₀, _hC₀_nn, hC₀⟩ := norm_sum_mem_component_le_const_mul_norm a hlam₀ hG_bdd
  let Idx := {lam : ℂ // lam ∈ Kᶜ}
  classical
  let val : Idx → ℂ := fun idx => G.indicator (fun _ => (1 : ℂ)) idx.1
  let v : Idx → Ell2Nat := fun idx => (-resolvent A idx.1) e0
  let f₀ : (Idx →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ val
  let e₀ : (Idx →₀ ℂ) →ₗ[ℂ] Ell2Nat := Finsupp.linearCombination ℂ v
  let W : Submodule ℂ Ell2Nat := LinearMap.range e₀
  let Wbar : Submodule ℂ Ell2Nat := W.topologicalClosure
  let e : (Idx →₀ ℂ) →ₗ[ℂ] Wbar :=
    e₀.codRestrict Wbar fun x => W.le_topologicalClosure (LinearMap.mem_range_self e₀ x)
  have he_dense : DenseRange e := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    rintro ⟨y, hy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hy_cl : y ∈ closure (W : Set Ell2Nat) := hy
    obtain ⟨w, hwW, hw_dist⟩ := Metric.mem_closure_iff.1 hy_cl ε hε
    rcases hwW with ⟨x, rfl⟩
    refine ⟨e x, ⟨x, rfl⟩, ?_⟩
    exact hw_dist
  have he_norm : ∀ x : Idx →₀ ℂ, ‖f₀ x‖ ≤ C₀ * ‖e x‖ := by
    intro x
    have hf₀_eq : f₀ x = ∑ idx ∈ x.support with idx.1 ∈ G, x idx := by
      dsimp [f₀]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp [val]
      by_cases hmem : idx.1 ∈ G <;> simp [hmem]
    have he_eq : (e x : Ell2Nat) = ∑ idx ∈ x.support, x idx • (-resolvent A idx.1) e0 := by
      dsimp [e, e₀, v]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hnorm_e : ‖e x‖ = ‖(e x : Ell2Nat)‖ := rfl
    rw [hf₀_eq, hnorm_e, he_eq]
    exact hC₀ x.support (fun idx => x idx) (fun idx => idx.1) (fun idx _ => idx.2)
  let L_Wbar : Wbar →L[ℂ] ℂ := f₀.extendOfNorm e
  have hcomp_Wbar : CompleteSpace Wbar := W.isClosed_topologicalClosure.completeSpace_coe
  have hproj_Wbar : Wbar.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace Wbar
  let L : Ell2Nat →L[ℂ] ℂ := L_Wbar.comp Wbar.orthogonalProjectionOnto
  refine ⟨L, isCompactOperator_projE0, isCompactOperator_rankOneOp e0 L, fun lam hlam => ?_⟩
  have hL_val : L ((-resolvent A lam) e0) = G.indicator (fun _ => (1 : ℂ)) lam := by
    let idx : Idx := ⟨lam, hlam⟩
    let x : Idx →₀ ℂ := Finsupp.single idx (1 : ℂ)
    have hex : (e x : Ell2Nat) = (-resolvent A lam) e0 := by
      dsimp [e, e₀, x, v, idx]
      simp
    have hproj_eq : Wbar.orthogonalProjectionOnto ((-resolvent A lam) e0) = e x := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hex,
        Submodule.starProjection_eq_self_iff.2 (e x).2]
    dsimp [L]
    rw [hproj_eq]
    have hext := LinearMap.extendOfNorm_eq he_dense ⟨C₀, he_norm⟩ x
    dsimp [L_Wbar]
    rw [hext]
    dsimp [f₀, x, val, idx]
    simp
  ext f n
  simp only [transferOp, ContinuousLinearMap.comp_apply, projE0_apply, rankOneOp_apply,
    map_smul, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hL_val]
  ring

/-- Any bounded resolvent hole selector violates Böttcher–Grudsky Conjecture 2.3. -/
theorem not_satisfiesBGConjecture23_of_hole_selector (a : Polynomial ℂ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ)
    {B C : Ell2Nat →L[ℂ] Ell2Nat}
    (hsel : ∀ lam ∈ (spectrum ℂ (toeplitzPolyOp a))ᶜ,
      transferOp (toeplitzPolyOp a) B C lam =
        (connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀).indicator (fun _ => (1 : ℂ)) lam •
          projE0) :
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp a) B C := by
  intro hBG
  set G := connectedComponentIn (spectrum ℂ (toeplitzPolyOp a))ᶜ lam₀
  have hG_open : IsOpen G := isOpen_resolvent_component _ lam₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hG_open lam₀ (mem_connectedComponentIn hlam₀)
  have hball_compl : Metric.ball lam₀ r ⊆ (spectrum ℂ (toeplitzPolyOp a))ᶜ :=
    hr_sub.trans (connectedComponentIn_subset _ _)
  have hconst : ∃ M : ℝ, ∀ lam ∈ Metric.ball lam₀ r,
      ‖transferOp (toeplitzPolyOp a) B C lam‖ = M := by
    refine ⟨‖projE0‖, fun lam hlam => ?_⟩
    rw [hsel lam (hball_compl hlam), Set.indicator_of_mem (hr_sub hlam), one_smul]
  have hzero := hBG lam₀ r hr_pos hball_compl hconst lam₀ (mem_connectedComponentIn hlam₀)
  rw [hsel lam₀ hlam₀, Set.indicator_of_mem (mem_connectedComponentIn hlam₀), one_smul] at hzero
  have he0 : projE0 e0 = 0 := by rw [hzero]; rfl
  rw [projE0_apply, e0_apply_zero, one_smul] at he0
  exact e0_ne_zero he0

/-- **Exact criterion for analytic polynomial Toeplitz operators**: compact channels violating
Böttcher–Grudsky Conjecture 2.3 exist for `a(S)` if and only if the resolvent set `(σ(a(S)))ᶜ` is
disconnected. -/
theorem exists_compact_counterexample_iff_not_isConnected_resolventSet (a : Polynomial ℂ) :
    (∃ B C : Ell2Nat →L[ℂ] Ell2Nat,
      (IsCompactOperator B ∨ IsCompactOperator C) ∧
      ¬ SatisfiesBGConjecture23 (toeplitzPolyOp a) B C) ↔
    ¬ IsConnected (spectrum ℂ (toeplitzPolyOp a))ᶜ := by
  constructor
  · rintro ⟨B, C, hcomp, hnotBG⟩ hconn
    exact hnotBG (satisfiesBGConjecture23_of_isConnected_resolventSet _ B C hcomp hconn)
  · intro hnot_conn
    set A := toeplitzPolyOp a
    set K := spectrum ℂ A
    let R : ℝ := ‖A‖ + 1
    have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg A]
    have hExt_sub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := by
      intro z hz hmem
      have hle := spectrum.subset_closedBall_norm A hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hle
      exact hz (by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith)
    let z_inf : ℂ := ((R + 1 : ℝ) : ℂ)
    have hz_inf_ext : z_inf ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
      intro hmem
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hmem
      linarith
    have hz_inf_K : z_inf ∈ Kᶜ := hExt_sub hz_inf_ext
    let U_inf : Set ℂ := connectedComponentIn Kᶜ z_inf
    have hExt_sub_U : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ U_inf :=
      (isConnected_compl_closedBall 0 R).isPreconnected.subset_connectedComponentIn hz_inf_ext hExt_sub
    have hexists_hole : ∃ lam₀ ∈ Kᶜ, lam₀ ∉ U_inf := by
      by_contra hall
      push Not at hall
      have hEq : U_inf = Kᶜ := Set.Subset.antisymm (connectedComponentIn_subset _ _) hall
      have hconn_U : IsConnected U_inf := isConnected_connectedComponentIn_iff.2 hz_inf_K
      exact hnot_conn (hEq ▸ hconn_U)
    obtain ⟨lam₀, hlam₀, hlam₀_not_U⟩ := hexists_hole
    have hG_bdd : Bornology.IsBounded (connectedComponentIn Kᶜ lam₀) := by
      refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R) |>.subset ?_
      intro z hz
      by_contra hz_ext
      have hz_U : z ∈ U_inf := hExt_sub_U hz_ext
      have hEq : U_inf = connectedComponentIn Kᶜ lam₀ :=
        (connectedComponentIn_eq hz_U).trans (connectedComponentIn_eq hz).symm
      exact hlam₀_not_U (hEq.symm ▸ mem_connectedComponentIn hlam₀)
    obtain ⟨L, hB_comp, hC_comp, hsel⟩ := exists_rankOne_compact_hole_selector a hlam₀ hG_bdd
    exact ⟨projE0, rankOneOp e0 L, Or.inl hB_comp,
      not_satisfiesBGConjecture23_of_hole_selector a hlam₀ hsel⟩

end HoleSelection

end ToeplitzSpectralValueJumps

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ToeplitzSpectralValueJumps.Resolvent
public import ToeplitzSpectralValueJumps.CubicLoop

/-!
# Cubic Counterexample to Böttcher–Grudsky Conjecture 2.3 and Exact Spectral Value Jump

This file formalizes the main cubic counterexample:

* The bounded complex-linear functional `cubicFunctional f = (2πi)⁻¹ ∫_{-1/2}^{1/2} f(γ(t)) g'(t) dt`
  on `Ell2Nat`, satisfying `cubicFunctional e₀ = 0`, `cubicFunctional (S e₀) = -1 / (16π) ≠ 0`, and
  `cubicFunctional ((A - λI)⁻¹ e₀) = 1_{D_J}(λ)` on `Kᶜ`.
* With rank-one (hence compact) channels `cubicB = projE0` and `cubicC = rankOneOp e0 cubicFunctional`,
  the transfer operator satisfies `C (A - λI)⁻¹ B = 1_{D_J}(λ) • projE0` and
  `‖C (A - λI)⁻¹ B‖ = 1_{D_J}(λ)` on `Kᶜ`, disproving Böttcher–Grudsky Conjecture 2.3.
* Exact computation of both open-ball and closed-ball structured spectral value sets `U_<(ε)` and
  `U_≤(ε)` for all `ε > 0`, showing the sudden jump from `K` to `K ∪ D_J` at `ε = 1` with
  Hausdorff distance at least `1 / 1000`.
* Realization by two rank-one orthogonal projections `B = projE0`, `C = projOnVec cubicRieszVec`
  (`cubicRieszVec ≠ 0`, `cubicRieszVec ⊥ e₀`), with transfer norm `1_{D_J}(λ) / ‖cubicRieszVec‖`
  and the exact same jump table at threshold `‖cubicRieszVec‖`.
-/

@[expose] public section

open scoped InnerProductSpace Real
open Filter MeasureTheory Topology

namespace ToeplitzSpectralValueJumps

/-! ## The bounded Hardy integral functional `L` -/

theorem continuousOn_evalH2_gammaSeg (f : Ell2Nat) :
    ContinuousOn (fun t : ℝ => evalH2 f (gammaSeg t)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  unfold evalH2
  refine continuousOn_tsum (u := fun n : ℕ => ‖f‖ * (99 / 100 : ℝ) ^ n) ?_ ?_ ?_
  · intro n
    exact continuousOn_const.mul ((continuous_gammaSeg.pow n).continuousOn)
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖f‖
  · intro n t ht
    rw [norm_mul, norm_pow]
    have hfn : ‖f n‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num) f n
    have hgt : ‖gammaSeg t‖ ≤ 99 / 100 := by
      have hsq := norm_sq_gammaSeg_le ht
      nlinarith [norm_nonneg (gammaSeg t)]
    have hpow : ‖gammaSeg t‖ ^ n ≤ (99 / 100 : ℝ) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hgt n
    exact mul_le_mul hfn hpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg f)

theorem intervalIntegrable_evalH2_gammaSeg (f : Ell2Nat) :
    IntervalIntegrable (fun t : ℝ => evalH2 f (gammaSeg t) * loopCurveDeriv t)
      volume (-1 / 2) (1 / 2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  exact (continuousOn_evalH2_gammaSeg f).mul continuous_loopCurveDeriv.continuousOn

/-- Underlying map of the output functional `L(f) = (2πi)⁻¹ ∫_{-1/2}^{1/2} f(γ(t)) g'(t) dt`. -/
noncomputable def cubicFunctionalFun (f : Ell2Nat) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t

private lemma norm_loopCurveDeriv_le_one {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖loopCurveDeriv t‖ ≤ 1 := by
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
  have hsq : ‖loopCurveDeriv t‖ ^ 2 ≤ 1 := by
    rw [loopCurveDeriv_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith
  nlinarith [norm_nonneg (loopCurveDeriv t)]

theorem norm_cubicFunctionalFun_le (f : Ell2Nat) :
    ‖cubicFunctionalFun f‖ ≤ 10 * ‖f‖ := by
  unfold cubicFunctionalFun
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    h2, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hint :
      ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t‖ ≤
        (10 * ‖f‖) * |(1 / 2 : ℝ) - (-1 / 2)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    have ht_icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
    have hlt : ‖gammaSeg t‖ < 1 := norm_gammaSeg_lt_one ht_icc
    have hsq := norm_sq_gammaSeg_le ht_icc
    have hsqrt_ge : (1 / 10 : ℝ) ≤ Real.sqrt (1 - ‖gammaSeg t‖ ^ 2) := by
      have h1 : (1 / 10 : ℝ) ^ 2 ≤ 1 - ‖gammaSeg t‖ ^ 2 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)] using h2
    have hev : ‖evalH2 f (gammaSeg t)‖ ≤ 10 * ‖f‖ := by
      calc
        ‖evalH2 f (gammaSeg t)‖ ≤ ‖f‖ / Real.sqrt (1 - ‖gammaSeg t‖ ^ 2) :=
          norm_evalH2_le f hlt
        _ ≤ ‖f‖ / (1 / 10) := div_le_div_of_nonneg_left (norm_nonneg f) (by norm_num) hsqrt_ge
        _ = 10 * ‖f‖ := by ring
    have hd : ‖loopCurveDeriv t‖ ≤ 1 := norm_loopCurveDeriv_le_one ht_icc
    rw [norm_mul]
    calc
      ‖evalH2 f (gammaSeg t)‖ * ‖loopCurveDeriv t‖ ≤ (10 * ‖f‖) * 1 :=
        mul_le_mul hev hd (norm_nonneg _) (by positivity)
      _ = 10 * ‖f‖ := mul_one _
  have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
  rw [hlen, mul_one] at hint
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t‖
        ≤ (2 * Real.pi)⁻¹ * (10 * ‖f‖) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ 1 * (10 * ‖f‖) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = 10 * ‖f‖ := one_mul _

/-- The bounded complex-linear output functional `L : ℓ²(ℕ) →L[ℂ] ℂ`. -/
noncomputable def cubicFunctional : Ell2Nat →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := cubicFunctionalFun
      map_add' := fun f g => by
        unfold cubicFunctionalFun
        rw [← mul_add]
        congr 1
        have hcongr :
            ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 (f + g) (gammaSeg t) * loopCurveDeriv t =
              ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (evalH2 f (gammaSeg t) * loopCurveDeriv t +
                  evalH2 g (gammaSeg t) * loopCurveDeriv t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
            rw [evalH2_add _ _ (norm_gammaSeg_lt_one ht), add_mul]
        rw [hcongr]
        exact intervalIntegral.integral_add
          (intervalIntegrable_evalH2_gammaSeg f) (intervalIntegrable_evalH2_gammaSeg g)
      map_smul' := fun c f => by
        unfold cubicFunctionalFun
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm]
        congr 1
        have hcongr :
            ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 (c • f) (gammaSeg t) * loopCurveDeriv t =
              ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                c * (evalH2 f (gammaSeg t) * loopCurveDeriv t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
            rw [evalH2_smul _ _ (norm_gammaSeg_lt_one ht), mul_assoc]
        rw [hcongr]
        exact intervalIntegral.integral_const_mul c _ }
    10 norm_cubicFunctionalFun_le

theorem cubicFunctional_apply (f : Ell2Nat) :
    cubicFunctional f =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t := rfl

/-- `L(e₀) = 0`. -/
theorem cubicFunctional_e0 : cubicFunctional e0 = 0 := by
  rw [cubicFunctional_apply]
  have hcongr :
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 e0 (gammaSeg t) * loopCurveDeriv t =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    rw [evalH2_e0 (norm_gammaSeg_lt_one ht), one_mul]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_loopCurve t)
    (continuous_loopCurveDeriv.intervalIntegrable (-1 / 2) (1 / 2))
  rw [hftc, loopCurve_pos_half, loopCurve_neg_half, sub_self, mul_zero]

/-- `L(S e₀) = -1 / (16 π)`, so `L ≠ 0`. -/
theorem cubicFunctional_shift_e0 :
    cubicFunctional (shiftOp e0) = -1 / (16 * (Real.pi : ℂ)) := by
  rw [cubicFunctional_apply]
  have hcongr :
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 (shiftOp e0) (gammaSeg t) * loopCurveDeriv t =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), gammaSeg t * loopCurveDeriv t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    rw [evalH2_shiftOp _ (norm_gammaSeg_lt_one ht), evalH2_e0 (norm_gammaSeg_lt_one ht), mul_one]
  rw [hcongr]
  -- Explicit primitive `Q(t) = γ(t) g(t) - i ∫ g(t) dt`.
  let P : ℝ → ℂ := fun t =>
    (1 / 32 : ℂ) * (t : ℂ) - (1 / 4 : ℂ) * (t : ℂ) ^ 3 +
      ((1 / 8 : ℂ) * (t : ℂ) ^ 2 - (1 / 4 : ℂ) * (t : ℂ) ^ 4) * Complex.I
  let Q : ℝ → ℂ := fun t => gammaSeg t * loopCurve t - Complex.I * P t
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (loopCurve t) t := by
    intro t
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hre : HasDerivAt (fun s : ℝ => (1 / 32 : ℂ) * (s : ℂ) - (1 / 4 : ℂ) * (s : ℂ) ^ 3)
        ((1 / 32 : ℂ) - (3 / 4 : ℂ) * (t : ℂ) ^ 2) t := by
      have h1 := ht.const_mul (1 / 32 : ℂ)
      have h2 := (ht.pow 3).const_mul (1 / 4 : ℂ)
      exact (h1.sub h2).congr_deriv (by norm_num; ring)
    have him : HasDerivAt
        (fun s : ℝ => ((1 / 8 : ℂ) * (s : ℂ) ^ 2 - (1 / 4 : ℂ) * (s : ℂ) ^ 4) * Complex.I)
        (((t : ℂ) * ((1 / 4 : ℂ) - (t : ℂ) ^ 2)) * Complex.I) t := by
      have h1 := (ht.pow 2).const_mul (1 / 8 : ℂ)
      have h2 := (ht.pow 4).const_mul (1 / 4 : ℂ)
      exact ((h1.sub h2).mul_const Complex.I).congr_deriv (by norm_num; ring)
    rw [loopCurve_eq]
    exact (hre.add him).congr_deriv (by push_cast; ring)
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (gammaSeg t * loopCurveDeriv t) t := by
    intro t
    have h1 := (hasDerivAt_gammaSeg t).mul (hasDerivAt_loopCurve t)
    have h2 := (hP_deriv t).const_mul Complex.I
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => gammaSeg t * loopCurveDeriv t) volume (-1 / 2) (1 / 2) :=
    (continuous_gammaSeg.mul continuous_loopCurveDeriv).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hQ_deriv t) hint]
  have hval : Q (1 / 2) - Q (-1 / 2) = -Complex.I / 8 := by
    simp only [Q, P, gammaSeg, loopCurve_pos_half, loopCurve_neg_half]
    push_cast
    ring
  rw [hval]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

theorem cubicFunctional_ne_zero : cubicFunctional ≠ 0 := by
  intro h
  have hv := cubicFunctional_shift_e0
  rw [h, zero_apply] at hv
  have hne : (-1 : ℂ) / (16 * (Real.pi : ℂ)) ≠ 0 := by
    refine div_ne_zero (by norm_num) ?_
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  exact hne hv.symm

/-- On the resolvent set `Kᶜ`, `L((A - λI)⁻¹ e₀) = 1_{D_J}(λ)`. -/
theorem cubicFunctional_neg_resolvent_e0 {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly)) :
    cubicFunctional ((-resolvent (toeplitzPolyOp cubicPoly) lam) e0) =
      Set.indicator loopInterior (fun _ => (1 : ℂ)) lam := by
  have hnotJ : lam ∉ loopSet := fun hJ => (loopSet_subset_cubicSpec hJ) hlam
  rw [← windingInt_eq_indicator hnotJ, cubicFunctional_apply, windingInt]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
  rw [evalH2_neg_resolvent_e0 cubicPoly hlam (norm_gammaSeg_lt_one ht), div_eq_inv_mul]
  rfl

/-! ## Rank-one channels and disproof of Böttcher–Grudsky Conjecture 2.3 -/

/-- Input channel `B = P_{e₀}` (`f ↦ f 0 • e₀`). -/
noncomputable def cubicB : Ell2Nat →L[ℂ] Ell2Nat := projE0

/-- Output channel `C f = L(f) • e₀`. -/
noncomputable def cubicC : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 cubicFunctional

theorem isCompactOperator_cubicB : IsCompactOperator cubicB := isCompactOperator_projE0

theorem isCompactOperator_cubicC : IsCompactOperator cubicC := isCompactOperator_rankOneOp _ _

/-- Exact transfer operator formula: `C (A - λI)⁻¹ B = 1_{D_J}(λ) • P_{e₀}` on `Kᶜ`. -/
theorem transferOp_cubic_eq {lam : ℂ} (hlam : lam ∈ cubicSpecᶜ) :
    transferOp (toeplitzPolyOp cubicPoly) cubicB cubicC lam =
      Set.indicator loopInterior (fun _ => (1 : ℂ)) lam • projE0 := by
  ext f n
  have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hlam
  simp only [transferOp, cubicB, cubicC, ContinuousLinearMap.comp_apply, projE0_apply,
    map_smul, rankOneOp_apply, smul_apply, cubicFunctional_neg_resolvent_e0 hres]
  simp [smul_smul, mul_comm]

theorem norm_projE0 : ‖projE0‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [projE0_apply, norm_smul, norm_e0, mul_one, one_mul]
    exact lp.norm_apply_le_norm (by norm_num) f 0
  · have h := projE0.le_opNorm e0
    simpa [projE0_apply, norm_e0] using h

/-- Exact transfer norm formula: `‖C (A - λI)⁻¹ B‖ = 1_{D_J}(λ)` on `Kᶜ`. -/
theorem norm_transferOp_cubic_eq {lam : ℂ} (hlam : lam ∈ cubicSpecᶜ) :
    ‖transferOp (toeplitzPolyOp cubicPoly) cubicB cubicC lam‖ =
      Set.indicator loopInterior (fun _ => (1 : ℝ)) lam := by
  rw [transferOp_cubic_eq hlam, norm_smul, norm_projE0, mul_one]
  by_cases hi : lam ∈ loopInterior
  · simp [hi]
  · simp [hi]

theorem ball_subset_loopInterior :
    Metric.ball (0 : ℂ) (1 / 1000) ⊆ loopInterior := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hre : |w.re| < 1 / 1000 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
  have him : |w.im| < 1 / 1000 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
  rcases abs_lt.1 hre with ⟨hre1, hre2⟩
  rcases abs_lt.1 him with ⟨him1, him2⟩
  refine ⟨by linarith, by linarith, ?_⟩
  unfold loopProfile
  set s := 4 / 3 * (1 / 32 - w.re)
  have hs1 : 1 / 25 ≤ s := by dsimp [s]; linarith
  have hs2 : s ≤ 1 / 20 := by dsimp [s]; linarith
  have hprof : (1 / 625 : ℝ) ≤ s * (1 / 4 - s) ^ 2 := by nlinarith
  have him_sq : w.im ^ 2 < 1 / 1000000 := by nlinarith
  linarith

/-- **Disproof of Böttcher–Grudsky Conjecture 2.3**: the cubic analytic Toeplitz operator
`A = toeplitzPolyOp cubicPoly` with compact (rank-one) channels `cubicB, cubicC` has transfer
norm identically `1` on the entire resolvent component containing `0` (and in particular on
`B(0, 1/1000)`), contradicting Conjecture 2.3. -/
theorem not_satisfiesBGConjecture23_cubic :
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicC := by
  intro hconj
  have hzero := hconj 0 (1 / 1000) (by norm_num) ball_subset_cubicSpec_compl
    ⟨1, fun lam hlam => by
      rw [norm_transferOp_cubic_eq (ball_subset_cubicSpec_compl hlam),
        Set.indicator_of_mem (ball_subset_loopInterior hlam)]⟩
    0 (mem_connectedComponentIn zero_mem_cubicSpec_compl)
  have h1 : transferOp (toeplitzPolyOp cubicPoly) cubicB cubicC 0 = projE0 := by
    rw [transferOp_cubic_eq zero_mem_cubicSpec_compl,
      Set.indicator_of_mem zero_mem_loopInterior, one_smul]
  rw [h1] at hzero
  have hnorm := norm_projE0
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-! ## General rank-one feedback characterization -/

section RankOneFeedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one perturbation spectral criterion off `σ(A)`:
for `λ ∈ ρ(A)`, `λ ∈ σ(A + k • uL)` iff `1 + k * L((A - λI)⁻¹ u) = 0`. -/
theorem mem_spectrum_add_rankOne_iff {A : H →L[ℂ] H} {u : H} {L : H →L[ℂ] ℂ} {k lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ A) :
    lam ∈ spectrum ℂ (A + k • rankOneOp u L) ↔
      1 + k * L ((-resolvent A lam) u) = 0 := by
  let R : H →L[ℂ] H := -resolvent A lam
  have hAR : (A - algebraMap ℂ _ lam) * R = 1 := by
    calc
      (A - algebraMap ℂ _ lam) * R
          = (-(algebraMap ℂ _ lam - A)) * (-resolvent A lam) := by rw [neg_sub]
      _ = (algebraMap ℂ _ lam - A) * resolvent A lam := by rw [neg_mul, mul_neg, neg_neg]
      _ = 1 := Resolvent.mul_resolvent_eq_one hlam
  have hRA : R * (A - algebraMap ℂ _ lam) = 1 := by
    calc
      R * (A - algebraMap ℂ _ lam)
          = (-resolvent A lam) * (-(algebraMap ℂ _ lam - A)) := by rw [neg_sub]
      _ = resolvent A lam * (algebraMap ℂ _ lam - A) := by rw [neg_mul, mul_neg, neg_neg]
      _ = 1 := Resolvent.resolvent_mul_eq_one hlam
  let w : H := R u
  have hfac : A + k • rankOneOp u L - algebraMap ℂ _ lam =
      (A - algebraMap ℂ _ lam) * (1 + k • rankOneOp w L) := by
    ext f
    have hARu : (A - algebraMap ℂ _ lam) w = u := by
      have := congrArg (fun T : H →L[ℂ] H => T u) hAR
      simpa [w, mul_apply_eq_comp] using this
    simp only [sub_apply, add_apply, smul_apply, rankOneOp_apply, mul_apply_eq_comp,
      one_apply_eq_self, map_add, map_smul, hARu]
    abel
  constructor
  · intro hspec
    by_contra hd
    apply hspec
    -- Construct an explicit two-sided inverse to `lam • 1 - (A + k • uL)`.
    let d : ℂ := 1 + k * L w
    have hd' : d ≠ 0 := hd
    let M : H →L[ℂ] H := 1 - (k / d) • rankOneOp w L
    have hLM1 : (1 + k • rankOneOp w L) * M = 1 := by
      ext f
      simp only [M, mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        rankOneOp_apply, map_sub, map_smul]
      have hcoeff : k * L f - (k / d * L f + k / d * L f * (k * L w)) = 0 := by
        field_simp [hd']
        dsimp [d]
        ring
      calc
        f + k • (L f • w) - (k / d) • (L f • (w + k • (L w • w)))
            = f + (k * L f - (k / d * L f + k / d * L f * (k * L w))) • w := by
              rw [smul_add, smul_add]
              simp only [smul_smul]
              rw [add_sub_assoc, ← add_smul, ← sub_smul]
              congr 2
              ring
        _ = f := by rw [hcoeff, zero_smul, add_zero]
    have hLM2 : M * (1 + k • rankOneOp w L) = 1 := by
      ext f
      simp only [M, mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        rankOneOp_apply, map_add, map_smul]
      have hcoeff : -(k / d * L f) + (k * L f - k * L f * (k / d * L w)) = 0 := by
        field_simp [hd']
        dsimp [d]
        ring
      calc
        f - (k / d) • (L f • w) + k • (L f • (w - (k / d) • (L w • w)))
            = f + (-(k / d * L f) + (k * L f - k * L f * (k / d * L w))) • w := by
              rw [smul_sub, smul_sub]
              simp only [smul_smul]
              rw [sub_eq_add_neg, ← neg_smul, add_assoc, ← sub_smul, ← add_smul]
              congr 2
              ring
        _ = f := by rw [hcoeff, zero_smul, add_zero]
    have hinv1 : (algebraMap ℂ _ lam - (A + k • rankOneOp u L)) * (-(M * R)) = 1 := by
      calc
        (algebraMap ℂ _ lam - (A + k • rankOneOp u L)) * (-(M * R))
            = (-(A + k • rankOneOp u L - algebraMap ℂ _ lam)) * (-(M * R)) := by rw [neg_sub]
        _ = (A + k • rankOneOp u L - algebraMap ℂ _ lam) * (M * R) := by
              rw [neg_mul, mul_neg, neg_neg]
        _ = (A - algebraMap ℂ _ lam) * ((1 + k • rankOneOp w L) * M) * R := by
              rw [hfac]; simp only [mul_assoc]
        _ = (A - algebraMap ℂ _ lam) * R := by rw [hLM1, mul_one]
        _ = 1 := hAR
    have hinv2 : (-(M * R)) * (algebraMap ℂ _ lam - (A + k • rankOneOp u L)) = 1 := by
      calc
        (-(M * R)) * (algebraMap ℂ _ lam - (A + k • rankOneOp u L))
            = (-(M * R)) * (-(A + k • rankOneOp u L - algebraMap ℂ _ lam)) := by rw [neg_sub]
        _ = (M * R) * (A + k • rankOneOp u L - algebraMap ℂ _ lam) := by
              rw [neg_mul, mul_neg, neg_neg]
        _ = M * (R * (A - algebraMap ℂ _ lam)) * (1 + k • rankOneOp w L) := by
              rw [hfac]; simp only [mul_assoc]
        _ = M * (1 + k • rankOneOp w L) := by rw [hRA, mul_one]
        _ = 1 := hLM2
    exact ⟨⟨algebraMap ℂ _ lam - (A + k • rankOneOp u L), -(M * R), hinv1, hinv2⟩, rfl⟩
  · intro hd
    have hw_ne : w ≠ 0 := by
      intro hw0
      change 1 + k * L w = 0 at hd
      rw [hw0, map_zero, mul_zero, add_zero] at hd
      exact one_ne_zero hd
    have heig_sub : (A + k • rankOneOp u L - algebraMap ℂ _ lam) w = 0 := by
      rw [hfac, mul_apply_eq_comp]
      have h1 : (1 + k • rankOneOp w L) w = 0 := by
        simp only [add_apply, one_apply_eq_self, smul_apply, rankOneOp_apply]
        calc
          w + k • (L w • w) = (1 + k * L w) • w := by rw [smul_smul, add_smul, one_smul]
          _ = 0 := by rw [hd, zero_smul]
      rw [h1, map_zero]
    have heig : (A + k • rankOneOp u L) w = lam • w := by
      have h := sub_eq_zero.1 heig_sub
      simpa [Algebra.algebraMap_eq_smul_one] using h
    exact Resolvent.mem_spectrum_of_eigenvector (A + k • rankOneOp u L) hw_ne heig

end RankOneFeedback

/-! ## Exact spectral value sets `U_<(ε)` and `U_≤(ε)` and Hausdorff jump -/

private lemma cubic_feedback_eq (Δ : Ell2Nat →L[ℂ] Ell2Nat) :
    cubicB.comp (Δ.comp cubicC) = ((Δ e0) 0) • rankOneOp e0 cubicFunctional := by
  ext f n
  simp [cubicB, cubicC, projE0_apply, rankOneOp_apply, map_smul, smul_smul, mul_comm]

theorem mem_spectralValueSetOpen_cubic_iff {ε : ℝ} (hε : 0 < ε) (lam : ℂ) :
    lam ∈ spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε ↔
      lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ 1 < ε) := by
  unfold spectralValueSetOpen
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨Δ, hΔ, hspec⟩
    by_cases hK : lam ∈ cubicSpec
    · exact Or.inl hK
    · right
      have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
      rw [cubic_feedback_eq, mem_spectrum_add_rankOne_iff hres,
        cubicFunctional_neg_resolvent_e0 hres] at hspec
      by_cases hi : lam ∈ loopInterior
      · rw [Set.indicator_of_mem hi, mul_one] at hspec
        have hk : (Δ e0) 0 = -1 := eq_neg_of_add_eq_zero_right hspec
        have hle : ‖(Δ e0) 0‖ ≤ ‖Δ‖ := by
          calc
            ‖(Δ e0) 0‖ ≤ ‖Δ e0‖ := lp.norm_apply_le_norm (by norm_num) (Δ e0) 0
            _ ≤ ‖Δ‖ * ‖e0‖ := Δ.le_opNorm e0
            _ = ‖Δ‖ := by rw [norm_e0, mul_one]
        rw [hk, norm_neg, norm_one] at hle
        exact ⟨hi, lt_of_le_of_lt hle hΔ⟩
      · rw [Set.indicator_of_notMem hi, mul_zero, add_zero] at hspec
        exact absurd hspec one_ne_zero
  · rintro (hK | ⟨hi, hgt⟩)
    · refine ⟨0, by simpa using hε, ?_⟩
      simpa [cubicSpec] using hK
    · by_cases hK : lam ∈ cubicSpec
      · refine ⟨0, by simpa using hε, ?_⟩
        simpa [cubicSpec] using hK
      · have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
        refine ⟨-projE0, ?_, ?_⟩
        · rw [norm_neg, norm_projE0]; exact hgt
        · rw [cubic_feedback_eq, mem_spectrum_add_rankOne_iff hres,
            cubicFunctional_neg_resolvent_e0 hres, Set.indicator_of_mem hi]
          simp

theorem mem_spectralValueSetClosed_cubic_iff {ε : ℝ} (hε : 0 < ε) (lam : ℂ) :
    lam ∈ spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε ↔
      lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ 1 ≤ ε) := by
  unfold spectralValueSetClosed
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨Δ, hΔ, hspec⟩
    by_cases hK : lam ∈ cubicSpec
    · exact Or.inl hK
    · right
      have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
      rw [cubic_feedback_eq, mem_spectrum_add_rankOne_iff hres,
        cubicFunctional_neg_resolvent_e0 hres] at hspec
      by_cases hi : lam ∈ loopInterior
      · rw [Set.indicator_of_mem hi, mul_one] at hspec
        have hk : (Δ e0) 0 = -1 := eq_neg_of_add_eq_zero_right hspec
        have hle : ‖(Δ e0) 0‖ ≤ ‖Δ‖ := by
          calc
            ‖(Δ e0) 0‖ ≤ ‖Δ e0‖ := lp.norm_apply_le_norm (by norm_num) (Δ e0) 0
            _ ≤ ‖Δ‖ * ‖e0‖ := Δ.le_opNorm e0
            _ = ‖Δ‖ := by rw [norm_e0, mul_one]
        rw [hk, norm_neg, norm_one] at hle
        exact ⟨hi, le_trans hle hΔ⟩
      · rw [Set.indicator_of_notMem hi, mul_zero, add_zero] at hspec
        exact absurd hspec one_ne_zero
  · rintro (hK | ⟨hi, hge⟩)
    · refine ⟨0, by simpa using hε.le, ?_⟩
      simpa [cubicSpec] using hK
    · by_cases hK : lam ∈ cubicSpec
      · refine ⟨0, by simpa using hε.le, ?_⟩
        simpa [cubicSpec] using hK
      · have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
        refine ⟨-projE0, ?_, ?_⟩
        · rw [norm_neg, norm_projE0]; exact hge
        · rw [cubic_feedback_eq, mem_spectrum_add_rankOne_iff hres,
            cubicFunctional_neg_resolvent_e0 hres, Set.indicator_of_mem hi]
          simp

/-- Exact table for `U_<(ε)` and `U_≤(ε)` of the cubic example:
- `0 < ε < 1`: both equal `K`;
- `ε = 1`: `U_<(1) = K` and `U_≤(1) = K ∪ D_J`;
- `1 < ε`: both equal `K ∪ D_J`. -/
theorem spectralValueSets_cubic_table :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε = cubicSpec) ∧
    (spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC 1 = cubicSpec ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC 1 =
        cubicSpec ∪ loopInterior) ∧
    (∀ ε : ℝ, 1 < ε →
      spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
        cubicSpec ∪ loopInterior ∧
      spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicC ε =
        cubicSpec ∪ loopInterior) := by
  refine ⟨fun ε hε0 hε1 => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun ε hε1 => ⟨?_, ?_⟩⟩
  · ext lam
    rw [mem_spectralValueSetOpen_cubic_iff hε0]
    exact ⟨fun h => h.elim id fun ⟨_, hgt⟩ => absurd hgt (not_lt.2 hε1.le), Or.inl⟩
  · ext lam
    rw [mem_spectralValueSetClosed_cubic_iff hε0]
    exact ⟨fun h => h.elim id fun ⟨_, hge⟩ => absurd hge (not_le.2 hε1), Or.inl⟩
  · ext lam
    rw [mem_spectralValueSetOpen_cubic_iff zero_lt_one]
    exact ⟨fun h => h.elim id fun ⟨_, hgt⟩ => absurd hgt (lt_irrefl _), Or.inl⟩
  · ext lam
    rw [mem_spectralValueSetClosed_cubic_iff zero_lt_one, Set.mem_union]
    exact ⟨fun h => h.elim Or.inl fun ⟨hi, _⟩ => Or.inr hi,
      fun h => h.elim Or.inl fun hi => Or.inr ⟨hi, le_rfl⟩⟩
  · ext lam
    rw [mem_spectralValueSetOpen_cubic_iff (by linarith), Set.mem_union]
    exact ⟨fun h => h.elim Or.inl fun ⟨hi, _⟩ => Or.inr hi,
      fun h => h.elim Or.inl fun hi => Or.inr ⟨hi, hε1⟩⟩
  · ext lam
    rw [mem_spectralValueSetClosed_cubic_iff (by linarith), Set.mem_union]
    exact ⟨fun h => h.elim Or.inl fun ⟨hi, _⟩ => Or.inr hi,
      fun h => h.elim Or.inl fun hi => Or.inr ⟨hi, hε1.le⟩⟩

theorem isCompact_cubicSpec : IsCompact cubicSpec := by
  rw [cubicSpec, spectrum_toeplitzPolyOp]
  exact (isCompact_closedBall (0 : ℂ) 1).image cubicPoly.continuous

theorem isCompact_cubicSpec_union_loopInterior : IsCompact (cubicSpec ∪ loopInterior) := by
  have heq : cubicSpec ∪ loopInterior = cubicSpec ∪ (loopInterior ∪ loopSet) := by
    ext w
    simp only [Set.mem_union]
    constructor
    · rintro (hK | hD)
      · exact Or.inl hK
      · exact Or.inr (Or.inl hD)
    · rintro (hK | hD | hJ)
      · exact Or.inl hK
      · exact Or.inr hD
      · exact Or.inl (loopSet_subset_cubicSpec hJ)
  rw [heq]
  exact isCompact_cubicSpec.union isCompact_loopInterior_union_loopSet

/-- The Hausdorff jump from `K` to `K ∪ D_J` is at least `1 / 1000`, witnessed by `0 ∈ D_J`. -/
theorem hausdorffDist_cubic_jump_ge :
    (1 / 1000 : ℝ) ≤ Metric.hausdorffDist cubicSpec (cubicSpec ∪ loopInterior) := by
  have hK_ne : cubicSpec.Nonempty := by
    rw [cubicSpec, spectrum_toeplitzPolyOp]
    exact ⟨cubicPoly.eval 0, 0, by simp, rfl⟩
  have hinf : (1 / 1000 : ℝ) ≤ Metric.infDist (0 : ℂ) cubicSpec := by
    rw [Metric.le_infDist hK_ne]
    intro w hw
    rw [cubicSpec, spectrum_toeplitzPolyOp] at hw
    rcases hw with ⟨z, hz, rfl⟩
    rw [dist_zero_left]
    exact norm_cubicPoly_eval_ge hz
  have hle : Metric.infDist (0 : ℂ) cubicSpec ≤
      Metric.hausdorffDist (cubicSpec ∪ loopInterior) cubicSpec :=
    Metric.infDist_le_hausdorffDist_of_mem (Or.inr zero_mem_loopInterior)
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (hK_ne.mono Set.subset_union_left) hK_ne
        isCompact_cubicSpec_union_loopInterior.isBounded isCompact_cubicSpec.isBounded)
  rw [Metric.hausdorffDist_comm]
  exact le_trans hinf hle

/-! ## Orthogonal-projection realization `B = P_{e₀}`, `C = P_v` -/

/-- The Riesz vector `v ∈ ℓ²(ℕ)` representing `cubicFunctional`: `⟪v, f⟫_ℂ = L(f)`. -/
noncomputable def cubicRieszVec : Ell2Nat :=
  (InnerProductSpace.toDual ℂ Ell2Nat).symm cubicFunctional

@[simp]
theorem inner_cubicRieszVec (f : Ell2Nat) :
    ⟪cubicRieszVec, f⟫_ℂ = cubicFunctional f := by
  change InnerProductSpace.toDual ℂ Ell2Nat cubicRieszVec f = cubicFunctional f
  simp [cubicRieszVec]

theorem cubicRieszVec_ne_zero : cubicRieszVec ≠ 0 := by
  intro h
  apply cubicFunctional_ne_zero
  ext f
  rw [← inner_cubicRieszVec, h, inner_zero_left]
  rfl

theorem norm_cubicRieszVec_pos : 0 < ‖cubicRieszVec‖ :=
  norm_pos_iff.2 cubicRieszVec_ne_zero

/-- `v ⊥ e₀`, matching `L(e₀) = 0`. -/
theorem inner_cubicRieszVec_e0 : ⟪cubicRieszVec, e0⟫_ℂ = 0 := by
  rw [inner_cubicRieszVec, cubicFunctional_e0]

/-- Orthogonal projection output channel `C_proj = P_v`. -/
noncomputable def cubicCProj : Ell2Nat →L[ℂ] Ell2Nat := projOnVec cubicRieszVec

theorem isCompactOperator_cubicCProj : IsCompactOperator cubicCProj :=
  isCompactOperator_projOnVec _

theorem norm_transferOp_cubicProj_eq {lam : ℂ} (hlam : lam ∈ cubicSpecᶜ) :
    ‖transferOp (toeplitzPolyOp cubicPoly) cubicB cubicCProj lam‖ =
      Set.indicator loopInterior (fun _ => (‖cubicRieszVec‖)⁻¹) lam := by
  have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hlam
  let c : ℂ := Set.indicator loopInterior (fun _ => (1 : ℂ)) lam * (‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹
  have hop : transferOp (toeplitzPolyOp cubicPoly) cubicB cubicCProj lam =
      rankOneOp (c • cubicRieszVec) (InnerProductSpace.toDual ℂ Ell2Nat e0) := by
    ext f n
    simp only [transferOp, cubicB, cubicCProj, ContinuousLinearMap.comp_apply, projE0_apply,
      map_smul, projOnVec_apply, inner_cubicRieszVec,
      cubicFunctional_neg_resolvent_e0 hres, rankOneOp_apply, InnerProductSpace.toDual_apply_apply,
      inner_e0_left, c]
    simp [smul_smul, mul_comm, mul_left_comm]
  rw [hop, norm_rankOneOp, LinearIsometryEquiv.norm_map, norm_e0, one_mul, norm_smul,
    norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hnv : ‖cubicRieszVec‖ ≠ 0 := norm_cubicRieszVec_pos.ne'
  by_cases hi : lam ∈ loopInterior
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, norm_one, one_mul]
    field_simp [hnv]
  · simp [hi]

private lemma cubicProj_feedback_eq (Δ : Ell2Nat →L[ℂ] Ell2Nat) :
    cubicB.comp (Δ.comp cubicCProj) =
      ((‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0) •
        rankOneOp e0 cubicFunctional := by
  ext f n
  simp only [cubicB, cubicCProj, ContinuousLinearMap.comp_apply, projOnVec_apply,
    inner_cubicRieszVec, map_smul, projE0_apply, smul_apply, rankOneOp_apply]
  simp [smul_smul, mul_comm, mul_assoc]

theorem mem_spectralValueSetOpen_cubicProj_iff {ε : ℝ} (hε : 0 < ε) (lam : ℂ) :
    lam ∈ spectralValueSetOpen (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
      lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ < ε) := by
  unfold spectralValueSetOpen
  simp only [Set.mem_iUnion]
  have hnv_pos : 0 < ‖cubicRieszVec‖ := norm_cubicRieszVec_pos
  have hnv : ‖cubicRieszVec‖ ≠ 0 := hnv_pos.ne'
  constructor
  · rintro ⟨Δ, hΔ, hspec⟩
    by_cases hK : lam ∈ cubicSpec
    · exact Or.inl hK
    · right
      have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
      rw [cubicProj_feedback_eq, mem_spectrum_add_rankOne_iff hres,
        cubicFunctional_neg_resolvent_e0 hres] at hspec
      by_cases hi : lam ∈ loopInterior
      · rw [Set.indicator_of_mem hi, mul_one] at hspec
        have hk : (‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0 = -1 :=
          eq_neg_of_add_eq_zero_right hspec
        have hnorm_k : ‖(‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0‖ = 1 := by
          rw [hk, norm_neg, norm_one]
        have hbound : ‖(‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0‖ ≤
            ‖Δ‖ / ‖cubicRieszVec‖ := by
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          have h1 : ‖(Δ cubicRieszVec) 0‖ ≤ ‖Δ‖ * ‖cubicRieszVec‖ :=
            le_trans (lp.norm_apply_le_norm (by norm_num) (Δ cubicRieszVec) 0)
              (Δ.le_opNorm cubicRieszVec)
          calc
            (‖cubicRieszVec‖ ^ 2)⁻¹ * ‖(Δ cubicRieszVec) 0‖
                ≤ (‖cubicRieszVec‖ ^ 2)⁻¹ * (‖Δ‖ * ‖cubicRieszVec‖) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ‖Δ‖ / ‖cubicRieszVec‖ := by field_simp [hnv]
        rw [hnorm_k] at hbound
        have hv_le : ‖cubicRieszVec‖ ≤ ‖Δ‖ := (one_le_div hnv_pos).1 hbound
        exact ⟨hi, lt_of_le_of_lt hv_le hΔ⟩
      · rw [Set.indicator_of_notMem hi, mul_zero, add_zero] at hspec
        exact absurd hspec one_ne_zero
  · rintro (hK | ⟨hi, hgt⟩)
    · refine ⟨0, by simpa using hε, ?_⟩
      simpa [cubicSpec] using hK
    · by_cases hK : lam ∈ cubicSpec
      · refine ⟨0, by simpa using hε, ?_⟩
        simpa [cubicSpec] using hK
      · let Δ : Ell2Nat →L[ℂ] Ell2Nat :=
          -rankOneOp e0 (InnerProductSpace.toDual ℂ Ell2Nat cubicRieszVec)
        have hΔ_norm : ‖Δ‖ = ‖cubicRieszVec‖ := by
          simp [Δ, norm_rankOneOp, norm_e0]
        have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
        refine ⟨Δ, by rw [hΔ_norm]; exact hgt, ?_⟩
        rw [cubicProj_feedback_eq, mem_spectrum_add_rankOne_iff hres,
          cubicFunctional_neg_resolvent_e0 hres, Set.indicator_of_mem hi, mul_one]
        have hΔv : (Δ cubicRieszVec) 0 = -(‖cubicRieszVec‖ ^ 2 : ℂ) := by
          have h1 : Δ cubicRieszVec = -((‖cubicRieszVec‖ ^ 2 : ℂ) • e0) := by
            simp [Δ, rankOneOp_apply, InnerProductSpace.toDual_apply_apply,
              inner_self_eq_norm_sq_to_K]
          rw [h1, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, e0_apply_zero,
            smul_eq_mul, mul_one]
        rw [hΔv]
        have hnvC : (‖cubicRieszVec‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnv
        field_simp [hnvC]
        ring

theorem mem_spectralValueSetClosed_cubicProj_iff {ε : ℝ} (hε : 0 < ε) (lam : ℂ) :
    lam ∈ spectralValueSetClosed (toeplitzPolyOp cubicPoly) cubicB cubicCProj ε ↔
      lam ∈ cubicSpec ∨ (lam ∈ loopInterior ∧ ‖cubicRieszVec‖ ≤ ε) := by
  unfold spectralValueSetClosed
  simp only [Set.mem_iUnion]
  have hnv_pos : 0 < ‖cubicRieszVec‖ := norm_cubicRieszVec_pos
  have hnv : ‖cubicRieszVec‖ ≠ 0 := hnv_pos.ne'
  constructor
  · rintro ⟨Δ, hΔ, hspec⟩
    by_cases hK : lam ∈ cubicSpec
    · exact Or.inl hK
    · right
      have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
      rw [cubicProj_feedback_eq, mem_spectrum_add_rankOne_iff hres,
        cubicFunctional_neg_resolvent_e0 hres] at hspec
      by_cases hi : lam ∈ loopInterior
      · rw [Set.indicator_of_mem hi, mul_one] at hspec
        have hk : (‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0 = -1 :=
          eq_neg_of_add_eq_zero_right hspec
        have hnorm_k : ‖(‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0‖ = 1 := by
          rw [hk, norm_neg, norm_one]
        have hbound : ‖(‖cubicRieszVec‖ ^ 2 : ℂ)⁻¹ * (Δ cubicRieszVec) 0‖ ≤
            ‖Δ‖ / ‖cubicRieszVec‖ := by
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          have h1 : ‖(Δ cubicRieszVec) 0‖ ≤ ‖Δ‖ * ‖cubicRieszVec‖ :=
            le_trans (lp.norm_apply_le_norm (by norm_num) (Δ cubicRieszVec) 0)
              (Δ.le_opNorm cubicRieszVec)
          calc
            (‖cubicRieszVec‖ ^ 2)⁻¹ * ‖(Δ cubicRieszVec) 0‖
                ≤ (‖cubicRieszVec‖ ^ 2)⁻¹ * (‖Δ‖ * ‖cubicRieszVec‖) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ‖Δ‖ / ‖cubicRieszVec‖ := by field_simp [hnv]
        rw [hnorm_k] at hbound
        have hv_le : ‖cubicRieszVec‖ ≤ ‖Δ‖ := (one_le_div hnv_pos).1 hbound
        exact ⟨hi, le_trans hv_le hΔ⟩
      · rw [Set.indicator_of_notMem hi, mul_zero, add_zero] at hspec
        exact absurd hspec one_ne_zero
  · rintro (hK | ⟨hi, hge⟩)
    · refine ⟨0, by simpa using hε.le, ?_⟩
      simpa [cubicSpec] using hK
    · by_cases hK : lam ∈ cubicSpec
      · refine ⟨0, by simpa using hε.le, ?_⟩
        simpa [cubicSpec] using hK
      · let Δ : Ell2Nat →L[ℂ] Ell2Nat :=
          -rankOneOp e0 (InnerProductSpace.toDual ℂ Ell2Nat cubicRieszVec)
        have hΔ_norm : ‖Δ‖ = ‖cubicRieszVec‖ := by
          simp [Δ, norm_rankOneOp, norm_e0]
        have hres : lam ∈ resolventSet ℂ (toeplitzPolyOp cubicPoly) := not_not.1 hK
        refine ⟨Δ, by rw [hΔ_norm]; exact hge, ?_⟩
        rw [cubicProj_feedback_eq, mem_spectrum_add_rankOne_iff hres,
          cubicFunctional_neg_resolvent_e0 hres, Set.indicator_of_mem hi, mul_one]
        have hΔv : (Δ cubicRieszVec) 0 = -(‖cubicRieszVec‖ ^ 2 : ℂ) := by
          have h1 : Δ cubicRieszVec = -((‖cubicRieszVec‖ ^ 2 : ℂ) • e0) := by
            simp [Δ, rankOneOp_apply, InnerProductSpace.toDual_apply_apply,
              inner_self_eq_norm_sq_to_K]
          rw [h1, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, e0_apply_zero,
            smul_eq_mul, mul_one]
        rw [hΔv]
        have hnvC : (‖cubicRieszVec‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnv
        field_simp [hnvC]
        ring

/-- Orthogonal-projection realization disproves Conjecture 2.3 as well. -/
theorem not_satisfiesBGConjecture23_cubicProj :
    ¬ SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) cubicB cubicCProj := by
  intro hconj
  have hzero := hconj 0 (1 / 1000) (by norm_num) ball_subset_cubicSpec_compl
    ⟨‖cubicRieszVec‖⁻¹, fun lam hlam => by
      rw [norm_transferOp_cubicProj_eq (ball_subset_cubicSpec_compl hlam),
        Set.indicator_of_mem (ball_subset_loopInterior hlam)]⟩
    0 (mem_connectedComponentIn zero_mem_cubicSpec_compl)
  have hnorm := norm_transferOp_cubicProj_eq zero_mem_cubicSpec_compl
  rw [hzero, norm_zero, Set.indicator_of_mem zero_mem_loopInterior] at hnorm
  exact (inv_pos.2 norm_cubicRieszVec_pos).ne hnorm

end ToeplitzSpectralValueJumps

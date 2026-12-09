module

public import ToeplitzSpectralValueJumps.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Connected.PathConnected

/-!
# Böttcher–Grudsky Theorem 2.1 and Sharpness of Band Span 3

This file proves:
1. Compact-operator norm attainment on any complex Hilbert space
   (`exists_unit_norm_eq_of_isCompactOperator`).
2. **Böttcher–Grudsky Theorem 2.1** (`satisfiesBGConjecture23_of_isConnected_resolventSet`): if
   `(σ(A))ᶜ` is connected and at least one of `B, C` is compact, then `‖C (A - λI)⁻¹ B‖` cannot be
   constant on a nonempty open disk in `(σ(A))ᶜ` unless `C (A - λI)⁻¹ B ≡ 0` on `(σ(A))ᶜ`.
3. **Sharpness of band span 3** (`isConnected_resolventSet_of_bandSpan_le_two`,
   `satisfiesBGConjecture23_of_bandSpan_le_two`): every banded half-line Toeplitz operator `T(a)`
   with Laurent symbol supported in `[-p, q]` of band span `p + q ≤ 2` has connected resolvent set,
   and therefore satisfies Böttcher–Grudsky Conjecture 2.3 for all compact-channel triples `(B, C)`.
-/

@[expose] public section

open scoped InnerProductSpace Topology Ring
open Filter Set Metric

namespace ToeplitzSpectralValueJumps

/-! ## Compact-operator norm attainment -/

/-- Every nonzero compact operator on a complex Hilbert space attains its operator norm on the unit
sphere. -/
theorem exists_unit_norm_eq_of_isCompactOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hT0 : T ≠ 0) :
    ∃ x : H, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have hpos : 0 < ‖T‖ := norm_pos_iff.2 hT0
  have hex : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ (1 - 1 / (n + 2 : ℝ)) * ‖T‖ < ‖T x‖ := by
    intro n
    have hcoeff_lt : (1 - 1 / (n + 2 : ℝ)) * ‖T‖ < ‖T‖ := by
      have hdiv : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      nlinarith
    have hcoeff_nonneg : 0 ≤ (1 - 1 / (n + 2 : ℝ)) * ‖T‖ := by
      have hle : 1 / (n + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    by_contra hall
    push Not at hall
    have hbound : ‖T‖ ≤ (1 - 1 / (n + 2 : ℝ)) * ‖T‖ := by
      refine ContinuousLinearMap.opNorm_le_bound T hcoeff_nonneg fun v => ?_
      by_cases hv : v = 0
      · subst hv; simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
        let u : H := ((‖v‖ : ℂ)⁻¹) • v
        have hu : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
        have hTu := hall u hu
        have hTu_eq : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
          simp [u, map_smul, norm_smul]
        rw [hTu_eq] at hTu
        have hmul := mul_le_mul_of_nonneg_left hTu hnv.le
        rw [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at hmul
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    linarith
  choose x hx_norm hx_lo using hex
  have hx_hi : ∀ n : ℕ, ‖T (x n)‖ ≤ ‖T‖ := fun n => by
    calc ‖T (x n)‖ ≤ ‖T‖ * ‖x n‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [hx_norm n, mul_one]
  have htend_norm : Tendsto (fun n : ℕ => ‖T (x n)‖) atTop (𝓝 ‖T‖) := by
    have hlo : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) * ‖T‖) atTop (𝓝 ‖T‖) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply, one_div]; push_cast; congr 1; ring
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const ‖T‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => (hx_lo n).le) hx_hi
  let S : H →L[ℂ] H := (ContinuousLinearMap.adjoint T).comp T
  have hS_norm : ‖S‖ ≤ ‖T‖ ^ 2 := by
    calc ‖S‖ ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖T‖ * ‖T‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖T‖ ^ 2 := (sq ‖T‖).symm
  have hdiff_sq : ∀ n : ℕ,
      ‖S (x n) - ((‖T‖ ^ 2 : ℝ) : ℂ) • x n‖ ^ 2 ≤
        2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (x n)‖ ^ 2) := by
    intro n
    have hre : RCLike.re ⟪S (x n), ((‖T‖ ^ 2 : ℝ) : ℂ) • x n⟫_ℂ =
        ‖T‖ ^ 2 * ‖T (x n)‖ ^ 2 := by
      have h1 : ⟪S (x n), ((‖T‖ ^ 2 : ℝ) : ℂ) • x n⟫_ℂ =
          ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪T (x n), T (x n)⟫_ℂ := by
        rw [inner_smul_right]
        congr 1
        exact ContinuousLinearMap.adjoint_inner_left T (x n) (T (x n))
      rw [h1, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hSn : ‖S (x n)‖ ≤ ‖T‖ ^ 2 := by
      calc ‖S (x n)‖ ≤ ‖S‖ * ‖x n‖ := S.le_opNorm _
        _ = ‖S‖ := by rw [hx_norm n, mul_one]
        _ ≤ ‖T‖ ^ 2 := hS_norm
    have hSn_sq : ‖S (x n)‖ ^ 2 ≤ (‖T‖ ^ 2) ^ 2 := by
      nlinarith [norm_nonneg (S (x n)), sq_nonneg ‖T‖]
    have hvn_sq : ‖((‖T‖ ^ 2 : ℝ) : ℂ) • x n‖ ^ 2 = (‖T‖ ^ 2) ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖T‖), hx_norm n, mul_one]
    have hsub := @norm_sub_sq ℂ H _ _ _ (S (x n)) (((‖T‖ ^ 2 : ℝ) : ℂ) • x n)
    rw [hre, hvn_sq] at hsub
    nlinarith
  have hdiff_tend : Tendsto (fun n : ℕ => S (x n) - ((‖T‖ ^ 2 : ℝ) : ℂ) • x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun n : ℕ => ‖S (x n) - ((‖T‖ ^ 2 : ℝ) : ℂ) • x n‖ ^ 2) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun n : ℕ => 2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (x n)‖ ^ 2)) atTop (𝓝 0) := by
        have h0 : 2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T‖ ^ 2) = 0 := by ring
        rw [← h0]
        exact (tendsto_const_nhds (x := 2 * ‖T‖ ^ 2)).mul
          ((tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (htend_norm.pow 2))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun n => sq_nonneg _) hdiff_sq
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (‖S (x n) - ((‖T‖ ^ 2 : ℝ) : ℂ) • x n‖ ^ 2))
        atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hS_comp : IsCompactOperator S := hT.clm_comp (ContinuousLinearMap.adjoint T)
  have hK : IsCompact (closure (S '' Metric.closedBall (0 : H) 1)) :=
    hS_comp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, S (x n) ∈ closure (S '' Metric.closedBall (0 : H) 1) := fun n =>
    subset_closure ⟨x n, by simp [hx_norm n], rfl⟩
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmem
  have hsmul_tend : Tendsto (fun n : ℕ => ((‖T‖ ^ 2 : ℝ) : ℂ) • x (φ n)) atTop (𝓝 w) := by
    have hsub_eq : (fun n : ℕ => ((‖T‖ ^ 2 : ℝ) : ℂ) • x (φ n)) =
        fun n => S (x (φ n)) - (S (x (φ n)) - ((‖T‖ ^ 2 : ℝ) : ℂ) • x (φ n)) := by
      funext n; abel
    rw [hsub_eq]
    simpa using hφ_tend.sub (hdiff_tend.comp hφ_mono.tendsto_atTop)
  have hT2_ne : ((‖T‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hpos 2).ne'
  let x₀ : H := (((‖T‖ ^ 2 : ℝ) : ℂ)⁻¹) • w
  have hx_tend : Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 x₀) := by
    have h1 := (continuous_const_smul (((‖T‖ ^ 2 : ℝ) : ℂ)⁻¹)).tendsto w |>.comp hsmul_tend
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ hT2_ne, one_smul]
  refine ⟨x₀, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => ‖x (φ n)‖) atTop (𝓝 ‖x₀‖) :=
      (continuous_norm.tendsto x₀).comp hx_tend
    have h2 : Tendsto (fun n : ℕ => ‖x (φ n)‖) atTop (𝓝 1) := by
      simp_rw [hx_norm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun n : ℕ => ‖T (x (φ n))‖) atTop (𝓝 ‖T x₀‖) :=
      ((continuous_norm.comp T.continuous).tendsto x₀).comp hx_tend
    have h2 : Tendsto (fun n : ℕ => ‖T (x (φ n))‖) atTop (𝓝 ‖T‖) :=
      htend_norm.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2

/-! ## Böttcher–Grudsky Theorem 2.1 -/

private theorem differentiableAt_resolvent_clm {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) {z : ℂ}
    (hz : z ∈ (spectrum ℂ A)ᶜ) :
    DifferentiableAt ℂ (resolvent A) z := by
  have hlin : DifferentiableAt ℂ (fun w : ℂ => algebraMap ℂ (H →L[ℂ] H) w - A) z := by
    have h1 : (fun w : ℂ => algebraMap ℂ (H →L[ℂ] H) w - A) =
        fun w : ℂ => w • (1 : H →L[ℂ] H) - A := by
      funext w; rw [Algebra.algebraMap_eq_smul_one]
    rw [h1]
    exact (differentiableAt_id.smul_const (1 : H →L[ℂ] H)).sub (differentiableAt_const A)
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := spectrum.notMem_iff.1 hz
  exact (differentiableAt_inverse hu).comp z hlin

private theorem analyticOnNhd_inner_transferOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B C : H →L[ℂ] H) (x y : H) :
    AnalyticOnNhd ℂ (fun z : ℂ => ⟪y, transferOp A B C z x⟫_ℂ) (spectrum ℂ A)ᶜ := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ⟪y, transferOp A B C z x⟫_ℂ) (spectrum ℂ A)ᶜ := by
    intro z hz
    have hR : DifferentiableAt ℂ (resolvent A) z := differentiableAt_resolvent_clm A hz
    have hRx : DifferentiableAt ℂ (fun w => resolvent A w (B x)) z :=
      (ContinuousLinearMap.apply ℂ H (B x)).differentiableAt.comp z hR
    have hT : DifferentiableAt ℂ (fun w => transferOp A B C w x) z := by
      have heq : (fun w => transferOp A B C w x) = fun w => C (-(resolvent A w (B x))) := by
        funext w; simp [transferOp]
      rw [heq]
      exact C.differentiableAt.comp z hRx.neg
    have hIn : DifferentiableAt ℂ (fun w => ⟪y, transferOp A B C w x⟫_ℂ) z :=
      (InnerProductSpace.toDual ℂ H y).differentiableAt.comp z hT
    exact hIn.differentiableWithinAt
  exact hdiff.analyticOnNhd (spectrum.isClosed A).isOpen_compl

private theorem isCompactOperator_transferOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B C : H →L[ℂ] H)
    (hcomp : IsCompactOperator B ∨ IsCompactOperator C) (lam : ℂ) :
    IsCompactOperator (transferOp A B C lam) := by
  unfold transferOp
  rcases hcomp with hB | hC
  · exact (hB.clm_comp (-resolvent A lam)).clm_comp C
  · exact hC.comp_clm ((-resolvent A lam).comp B)

/-- **Böttcher–Grudsky Theorem 2.1**: if the resolvent set `(σ(A))ᶜ` is connected and at least one
of `B, C` is compact, then `‖C (A - λI)⁻¹ B‖` cannot be constant on a nonempty open disk in
`(σ(A))ᶜ` unless `C (A - λI)⁻¹ B ≡ 0` on `(σ(A))ᶜ`. -/
theorem satisfiesBGConjecture23_of_isConnected_resolventSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B C : H →L[ℂ] H)
    (hcomp : IsCompactOperator B ∨ IsCompactOperator C)
    (hconn : IsConnected (spectrum ℂ A)ᶜ) :
    SatisfiesBGConjecture23 A B C := by
  intro lam₀ r hr hball ⟨M, hM⟩ lam hlam
  have hlam₀_mem : lam₀ ∈ (spectrum ℂ A)ᶜ := hball (Metric.mem_ball_self hr)
  have hM_eq : M = ‖transferOp A B C lam₀‖ := (hM lam₀ (Metric.mem_ball_self hr)).symm
  have hM_nonneg : 0 ≤ M := hM_eq ▸ norm_nonneg _
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · subst hM0
    have hlam_mem : lam ∈ (spectrum ℂ A)ᶜ :=
      connectedComponentIn_subset (spectrum ℂ A)ᶜ lam₀ hlam
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    have hφ := analyticOnNhd_inner_transferOp A B C x y
    have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (spectrum ℂ A)ᶜ := analyticOnNhd_const
    have hev : (fun z : ℂ => ⟪y, transferOp A B C z x⟫_ℂ) =ᶠ[𝓝 lam₀] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds lam₀ hr] with z hz
      have hz0 : transferOp A B C z = 0 := norm_eq_zero.1 (hM z hz)
      simp [hz0]
    have heq := hφ.eqOn_of_preconnected_of_eventuallyEq hzero hconn.isPreconnected hlam₀_mem hev
    simpa using heq hlam_mem
  · exfalso
    have hT0 : transferOp A B C lam₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hM_eq
      linarith
    obtain ⟨x, hx_norm, hx_att⟩ := exists_unit_norm_eq_of_isCompactOperator
      (isCompactOperator_transferOp A B C hcomp lam₀) hT0
    rw [← hM_eq] at hx_att
    let y : H := ((M⁻¹ : ℝ) : ℂ) • transferOp A B C lam₀ x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hMpos.le), hx_att,
        inv_mul_cancel₀ hMpos.ne']
    let φ : ℂ → ℂ := fun z => ⟪y, transferOp A B C z x⟫_ℂ
    have hφ_lam₀ : φ lam₀ = (M : ℂ) := by
      dsimp only [φ, y]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hx_att]
      simp only [Complex.coe_algebraMap, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hMpos.ne'
      field_simp [hMne]
    have hφ_max : IsMaxOn (norm ∘ φ) (Metric.ball lam₀ r) lam₀ := by
      intro z hz
      change ‖φ z‖ ≤ ‖φ lam₀‖
      rw [hφ_lam₀, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
      calc ‖⟪y, transferOp A B C z x⟫_ℂ‖
          ≤ ‖y‖ * ‖transferOp A B C z x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖transferOp A B C z‖ * ‖x‖) := by
            rw [hy_norm]
            exact mul_le_mul_of_nonneg_left ((transferOp A B C z).le_opNorm x) zero_le_one
        _ = M := by rw [hM z hz, hx_norm, mul_one, one_mul]
    have hφ_an : AnalyticOnNhd ℂ φ (spectrum ℂ A)ᶜ := analyticOnNhd_inner_transferOp A B C x y
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball lam₀ r) :=
      (hφ_an.differentiableOn).mono hball
    have hφ_ball : EqOn φ (Function.const ℂ (φ lam₀)) (Metric.ball lam₀ r) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball lam₀ r).isPreconnected
        Metric.isOpen_ball hφ_diff (Metric.mem_ball_self hr) hφ_max
    have hev : φ =ᶠ[𝓝 lam₀] fun _ => (M : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds lam₀ hr] with z hz
      simpa [hφ_lam₀] using hφ_ball hz
    have hφ_all : EqOn φ (fun _ => (M : ℂ)) (spectrum ℂ A)ᶜ :=
      hφ_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn.isPreconnected
        hlam₀_mem hev
    have : Nontrivial H := ⟨⟨x, 0, fun h => by rw [h, norm_zero] at hx_norm; norm_num at hx_norm⟩⟩
    let R : ℝ := ‖A‖ + (‖C‖ * ‖B‖ + 1) / M + 1
    have hR_gt : ‖A‖ < R := by
      have : (0 : ℝ) < (‖C‖ * ‖B‖ + 1) / M := by positivity
      linarith
    have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg A) hR_gt
    have hz_mem : (R : ℂ) ∈ (spectrum ℂ A)ᶜ := by
      intro hmem
      have hle := spectrum.subset_closedBall_norm A hmem
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le] at hle
      linarith
    have hres_bound : (R - ‖A‖) * ‖resolvent A (R : ℂ)‖ ≤ 1 := by
      have hmul := Resolvent.mul_resolvent_eq_one (spectrum.notMem_iff.1 hz_mem)
      have hsplit : (R : ℂ) • resolvent A (R : ℂ) = 1 + A * resolvent A (R : ℂ) := by
        have h1 : (R : ℂ) • resolvent A (R : ℂ) - A * resolvent A (R : ℂ) = 1 := by
          simpa [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hmul
        exact eq_add_of_sub_eq h1
      have hnorm : R * ‖resolvent A (R : ℂ)‖ ≤ 1 + ‖A‖ * ‖resolvent A (R : ℂ)‖ := by
        calc R * ‖resolvent A (R : ℂ)‖
            = ‖(R : ℂ) • resolvent A (R : ℂ)‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
          _ = ‖(1 : H →L[ℂ] H) + A * resolvent A (R : ℂ)‖ := by rw [hsplit]
          _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖A * resolvent A (R : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + ‖A‖ * ‖resolvent A (R : ℂ)‖ := by
                rw [norm_one]
                have hcomp : ‖A * resolvent A (R : ℂ)‖ ≤ ‖A‖ * ‖resolvent A (R : ℂ)‖ :=
                  ContinuousLinearMap.opNorm_comp_le A (resolvent A (R : ℂ))
                linarith
      linarith
    have hφ_R : M ≤ ‖C‖ * ‖resolvent A (R : ℂ)‖ * ‖B‖ := by
      have hval : ‖φ (R : ℂ)‖ = M := by
        rw [hφ_all hz_mem, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
      rw [← hval]
      calc ‖⟪y, transferOp A B C (R : ℂ) x⟫_ℂ‖
          ≤ ‖y‖ * ‖transferOp A B C (R : ℂ) x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖transferOp A B C (R : ℂ)‖ * ‖x‖) := by
            rw [hy_norm]
            exact mul_le_mul_of_nonneg_left ((transferOp A B C (R : ℂ)).le_opNorm x) zero_le_one
        _ = ‖C.comp ((resolvent A (R : ℂ)).comp B)‖ := by
            rw [hx_norm, mul_one, one_mul, norm_transferOp]
        _ ≤ ‖C‖ * ‖(resolvent A (R : ℂ)).comp B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖C‖ * (‖resolvent A (R : ℂ)‖ * ‖B‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg C)
        _ = ‖C‖ * ‖resolvent A (R : ℂ)‖ * ‖B‖ := by ring
    have hmul_ineq : (R - ‖A‖) * M ≤ ‖C‖ * ‖B‖ := by
      calc (R - ‖A‖) * M
          ≤ (R - ‖A‖) * (‖C‖ * ‖resolvent A (R : ℂ)‖ * ‖B‖) :=
              mul_le_mul_of_nonneg_left hφ_R (by linarith)
        _ = (‖C‖ * ‖B‖) * ((R - ‖A‖) * ‖resolvent A (R : ℂ)‖) := by ring
        _ ≤ (‖C‖ * ‖B‖) * 1 :=
              mul_le_mul_of_nonneg_left hres_bound (mul_nonneg (norm_nonneg C) (norm_nonneg B))
        _ = ‖C‖ * ‖B‖ := mul_one _
    have hR_sub : (R - ‖A‖) * M = ‖C‖ * ‖B‖ + 1 + M := by
      dsimp only [R]
      field_simp [hMpos.ne']
      ring
    linarith

/-! ## Connectedness of resolvent sets for Laurent symbols of band span ≤ 2 -/

/-- The complement of any closed disk in `ℂ` is connected. -/
theorem isConnected_compl_closedBall (c : ℂ) (r : ℝ) :
    IsConnected (Metric.closedBall c r)ᶜ := by
  by_cases hr : r < 0
  · have hEq : (Metric.closedBall c r)ᶜ = Set.univ := by
      ext z
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Set.mem_univ, iff_true, not_le]
      exact lt_of_lt_of_le hr dist_nonneg
    rw [hEq]
    exact isConnected_univ
  · push Not at hr
    let Φ : ℝ × ℝ → ℂ := fun p =>
      c + ((r + Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hcont : Continuous Φ := by fun_prop
    have hrange : Φ '' Set.univ = (Metric.closedBall c r)ᶜ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_compl_iff, Metric.mem_closedBall,
        not_le]
      constructor
      · rintro ⟨⟨s, t⟩, rfl⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [Real.exp_pos s]), Complex.norm_exp_ofReal_mul_I,
          mul_one]
        linarith [Real.exp_pos s]
      · intro hgt
        rw [dist_eq_norm] at hgt
        have hd_pos : 0 < ‖z - c‖ - r := by linarith
        refine ⟨(Real.log (‖z - c‖ - r), Complex.arg (z - c)), ?_⟩
        dsimp only [Φ]
        rw [Real.exp_log hd_pos, add_sub_cancel, Complex.norm_mul_exp_arg_mul_I,
          add_sub_cancel]
    rw [← hrange]
    exact isConnected_univ.image Φ hcont.continuousOn

private theorem resolventSet_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (z : ℂ) :
    z ∈ resolventSet ℂ (ContinuousLinearMap.adjoint A) ↔ star z ∈ resolventSet ℂ A := by
  change IsUnit (algebraMap ℂ _ z - ContinuousLinearMap.adjoint A) ↔
    IsUnit (algebraMap ℂ _ (star z) - A)
  have hstar : algebraMap ℂ (H →L[ℂ] H) z - ContinuousLinearMap.adjoint A =
      star (algebraMap ℂ (H →L[ℂ] H) (star z) - A) := by
    rw [star_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul,
      star_one, star_star, ContinuousLinearMap.star_eq_adjoint]
  rw [hstar]
  exact isUnit_star

private theorem isConnected_resolventSet_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    IsConnected (spectrum ℂ (ContinuousLinearMap.adjoint A))ᶜ ↔
      IsConnected (spectrum ℂ A)ᶜ := by
  have hEq : (spectrum ℂ (ContinuousLinearMap.adjoint A))ᶜ =
      (star : ℂ → ℂ) '' (spectrum ℂ A)ᶜ := by
    have hcompl : ∀ (B : H →L[ℂ] H) (w : ℂ), w ∈ (spectrum ℂ B)ᶜ ↔ w ∈ resolventSet ℂ B :=
      fun _ _ => not_not
    ext z
    simp only [Set.mem_image, hcompl, resolventSet_adjoint]
    constructor
    · intro h; exact ⟨star z, h, star_star z⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  have hEq' : (spectrum ℂ A)ᶜ = (star : ℂ → ℂ) '' (spectrum ℂ (ContinuousLinearMap.adjoint A))ᶜ := by
    rw [hEq, Set.image_image]
    simp
  constructor
  · intro h
    rw [hEq']
    exact h.image (star : ℂ → ℂ) continuous_star.continuousOn
  · intro h
    rw [hEq]
    exact h.image (star : ℂ → ℂ) continuous_star.continuousOn

private theorem isConnected_resolventSet_add_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : H →L[ℂ] H) (β : ℂ) :
    IsConnected (spectrum ℂ (A + β • 1))ᶜ ↔ IsConnected (spectrum ℂ A)ᶜ := by
  have hmem : ∀ z : ℂ, z ∈ (spectrum ℂ (A + β • 1))ᶜ ↔ z - β ∈ (spectrum ℂ A)ᶜ := by
    intro z
    rw [Set.mem_compl_iff, Set.mem_compl_iff, spectrum.notMem_iff, spectrum.notMem_iff]
    change IsUnit (algebraMap ℂ _ z - (A + β • 1)) ↔ IsUnit (algebraMap ℂ _ (z - β) - A)
    have heq : algebraMap ℂ (H →L[ℂ] H) z - (A + β • 1) =
        algebraMap ℂ (H →L[ℂ] H) (z - β) - A := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    rw [heq]
  have hEq : (spectrum ℂ (A + β • 1))ᶜ = (fun w : ℂ => w + β) '' (spectrum ℂ A)ᶜ := by
    ext z
    simp only [Set.mem_image, hmem]
    constructor
    · intro h; exact ⟨z - β, h, sub_add_cancel z β⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  have hEq' : (spectrum ℂ A)ᶜ = (fun w : ℂ => w - β) '' (spectrum ℂ (A + β • 1))ᶜ := by
    ext z
    simp only [Set.mem_image, hmem]
    constructor
    · intro h; exact ⟨z + β, by simpa using h, add_sub_cancel_right z β⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  constructor
  · intro h
    rw [hEq']
    exact h.image _ (continuous_id.sub continuous_const).continuousOn
  · intro h
    rw [hEq]
    exact h.image _ (continuous_id.add continuous_const).continuousOn

private theorem isConnected_resolventSet_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : H →L[ℂ] H) {η : ℂ} (hη : η ≠ 0) :
    IsConnected (spectrum ℂ (η • A))ᶜ ↔ IsConnected (spectrum ℂ A)ᶜ := by
  have hEq : (spectrum ℂ (η • A))ᶜ = (fun w : ℂ => η * w) '' (spectrum ℂ A)ᶜ := by
    have hcompl : ∀ (B : H →L[ℂ] H) (w : ℂ), w ∈ (spectrum ℂ B)ᶜ ↔ w ∈ resolventSet ℂ B :=
      fun _ _ => not_not
    ext z
    simp only [Set.mem_image, hcompl, Resolvent.mem_resolventSet_smul_iff hη]
    constructor
    · intro h; exact ⟨η⁻¹ * z, h, mul_inv_cancel_left₀ hη z⟩
    · rintro ⟨w, hw, rfl⟩; simpa [inv_mul_cancel_left₀ hη] using hw
  have hEq' : (spectrum ℂ A)ᶜ = (fun w : ℂ => η⁻¹ * w) '' (spectrum ℂ (η • A))ᶜ := by
    rw [hEq, Set.image_image]
    ext z
    simp [inv_mul_cancel_left₀ hη]
  constructor
  · intro h
    rw [hEq']
    exact h.image _ (continuous_const.mul continuous_id).continuousOn
  · intro h
    rw [hEq]
    exact h.image _ (continuous_const.mul continuous_id).continuousOn

/-- For any real `r ≥ 0`, the complement of `(· + r)^2 (closedBall 0 1)` in `ℂ` is connected. -/
private theorem isConnected_compl_sq_shift_real (r : ℝ) :
    IsConnected ((fun z : ℂ => (z + (r : ℂ)) ^ 2) '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
  let U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.im ∧ 1 < ‖ζ - (r : ℂ)‖ ∧ 1 < ‖ζ + (r : ℂ)‖}
  have hU_conn : IsConnected U := by
    have hbase : (2 : ℂ) * Complex.I ∈ U := by
      refine ⟨by simp, ?_, ?_⟩
      · have hsq : 1 < ‖(2 : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
            Complex.im_ofNat, Complex.I_im, Complex.ofReal_re, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_im]
          nlinarith
        nlinarith [norm_nonneg ((2 : ℂ) * Complex.I - (r : ℂ))]
      · have hsq : 1 < ‖(2 : ℂ) * Complex.I + (r : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
            Complex.im_ofNat, Complex.I_im, Complex.ofReal_re, Complex.add_im, Complex.mul_im,
            Complex.ofReal_im]
          nlinarith
        nlinarith [norm_nonneg ((2 : ℂ) * Complex.I + (r : ℂ))]
    have hpc : IsPathConnected U := by
      refine ⟨(2 : ℂ) * Complex.I, hbase, fun ζ hζ => ?_⟩
      -- Join `2 * I` to `ζ + 2 * I` inside `{w | 1 < w.im} ⊆ U`, then vertically down to `ζ`.
      let γ₁ : Path ((2 : ℂ) * Complex.I) (ζ + (2 : ℂ) * Complex.I) :=
        { toFun := fun t => (t : ℂ) * ζ + (2 : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ₂ : Path (ζ + (2 : ℂ) * Complex.I) ζ :=
        { toFun := fun t => ζ + ((2 * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      refine ⟨γ₁.trans γ₂, fun t => ?_⟩
      rcases (Path.trans_range γ₁ γ₂ ▸ Set.mem_range_self t) with
        ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]
        have hs0 : (0 : ℝ) ≤ s := s.2.1
        have him : 1 < (γ₁ s).im := by
          have : (γ₁ s).im = (s : ℝ) * ζ.im + 2 := by
            simp [γ₁]
          nlinarith [hζ.1]
        refine ⟨by linarith, ?_, ?_⟩
        · calc (1 : ℝ) < |(γ₁ s - (r : ℂ)).im| := by
                rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos (by linarith)]
                exact him
            _ ≤ ‖γ₁ s - (r : ℂ)‖ := Complex.abs_im_le_norm _
        · calc (1 : ℝ) < |(γ₁ s + (r : ℂ)).im| := by
                rw [Complex.add_im, Complex.ofReal_im, add_zero, abs_of_pos (by linarith)]
                exact him
            _ ≤ ‖γ₁ s + (r : ℂ)‖ := Complex.abs_im_le_norm _
      · rw [← hs]
        have hs1 : (0 : ℝ) ≤ 2 * (1 - (s : ℝ)) := by linarith [s.2.2]
        have him_eq : (γ₂ s).im = ζ.im + 2 * (1 - (s : ℝ)) := by
          simp [γ₂]
        have hre_eq : (γ₂ s).re = ζ.re := by
          simp [γ₂]
        refine ⟨by linarith [hζ.1], ?_, ?_⟩
        · have hsq : ‖ζ - (r : ℂ)‖ ^ 2 ≤ ‖γ₂ s - (r : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              sub_zero, hre_eq, him_eq]
            nlinarith [hζ.1]
          nlinarith [hζ.2.1, norm_nonneg (γ₂ s - (r : ℂ))]
        · have hsq : ‖ζ + (r : ℂ)‖ ^ 2 ≤ ‖γ₂ s + (r : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              add_zero, hre_eq, him_eq]
            nlinarith [hζ.1]
          nlinarith [hζ.2.2, norm_nonneg (γ₂ s + (r : ℂ))]
    exact hpc.isConnected
  have himg : (fun ζ : ℂ => ζ ^ 2) '' U =
      ((fun z : ℂ => (z + (r : ℂ)) ^ 2) '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext lam
    simp only [Set.mem_image, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩ ⟨z, hz, hEq⟩
      have hsq : (z + (r : ℂ)) = ζ ∨ (z + (r : ℂ)) = -ζ := sq_eq_sq_iff_eq_or_eq_neg.1 hEq
      rcases hsq with h | h
      · have : ‖ζ - (r : ℂ)‖ ≤ 1 := by
          have : ζ - (r : ℂ) = z := by linear_combination -h
          rw [this]; exact hz
        linarith [hζ.2.1]
      · have : ‖ζ + (r : ℂ)‖ ≤ 1 := by
          have : ζ + (r : ℂ) = -z := by linear_combination h
          rw [this, norm_neg]; exact hz
        linarith [hζ.2.2]
    · intro hnot
      obtain ⟨ζ₀, hζ₀⟩ := IsAlgClosed.exists_pow_nat_eq lam (by norm_num : 0 < 2)
      let ζ : ℂ := if 0 ≤ ζ₀.im then ζ₀ else -ζ₀
      have hζ_sq : ζ ^ 2 = lam := by
        dsimp only [ζ]
        split_ifs <;> simp [hζ₀]
      have hζ_im : 0 ≤ ζ.im := by
        dsimp only [ζ]
        split_ifs with h
        · exact h
        · simp; linarith
      refine ⟨ζ, ⟨hζ_im, ?_, ?_⟩, hζ_sq⟩
      · by_contra hle
        push Not at hle
        exact hnot ⟨ζ - (r : ℂ), hle, by simp [hζ_sq]⟩
      · by_contra hle
        push Not at hle
        refine hnot ⟨-(ζ + (r : ℂ)), by rw [norm_neg]; exact hle, ?_⟩
        calc (-(ζ + (r : ℂ)) + (r : ℂ)) ^ 2 = (-ζ) ^ 2 := by ring
          _ = ζ ^ 2 := by ring
          _ = lam := hζ_sq
  rw [← himg]
  exact hU_conn.image (fun ζ : ℂ => ζ ^ 2) (continuous_pow 2).continuousOn

/-- Every quadratic polynomial `p` of degree `≤ 2` has `ℂ \ p(closedBall 0 1)` connected. -/
theorem isConnected_resolventSet_poly_deg_le_two (p : Polynomial ℂ) (hp : p.natDegree ≤ 2) :
    IsConnected (spectrum ℂ (toeplitzPolyOp p))ᶜ := by
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · have hgt : p.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  set c₀ := p.coeff 0
  set c₁ := p.coeff 1
  set c₂ := p.coeff 2
  by_cases hc₂ : c₂ = 0
  · by_cases hc₁ : c₁ = 0
    · have hspec : spectrum ℂ (toeplitzPolyOp p) = Metric.closedBall c₀ 0 := by
        rw [spectrum_toeplitzPolyOp]
        ext w
        simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm,
          norm_le_zero_iff, sub_eq_zero]
        constructor
        · rintro ⟨z, _, rfl⟩
          rw [hp_eq, hc₁, hc₂]; simp
        · intro hw
          refine ⟨0, by simp, ?_⟩
          rw [hp_eq, hc₁, hc₂, hw]; simp
      rw [hspec]
      exact isConnected_compl_closedBall c₀ 0
    · have hspec : spectrum ℂ (toeplitzPolyOp p) = Metric.closedBall c₀ ‖c₁‖ := by
        rw [spectrum_toeplitzPolyOp]
        ext w
        simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hev : p.eval z = c₀ + c₁ * z := by rw [hp_eq, hc₂]; simp
          rw [dist_eq_norm, hev, add_sub_cancel_left, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg c₁) hz
        · intro hw
          rw [dist_eq_norm] at hw
          refine ⟨(w - c₀) / c₁, ?_, ?_⟩
          · rw [norm_div, div_le_one (norm_pos_iff.2 hc₁)]
            exact hw
          · rw [hp_eq, hc₂]
            simp [mul_div_cancel₀ _ hc₁]
      rw [hspec]
      exact isConnected_compl_closedBall c₀ ‖c₁‖
  · -- Non-degenerate quadratic: complete the square and rotate the shift center to `ℝ≥0`.
    let d : ℂ := c₁ / (2 * c₂)
    let k : ℂ := c₀ - c₂ * d ^ 2
    have hpeval : ∀ z : ℂ, p.eval z = c₂ * (z + d) ^ 2 + k := fun z => by
      rw [hp_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, d, k]
      field_simp [hc₂]
      ring
    by_cases hd : d = 0
    · have hEq : (spectrum ℂ (toeplitzPolyOp p))ᶜ =
          (fun w : ℂ => c₂ * w + k) ''
            ((fun z : ℂ => (z + (0 : ℂ)) ^ 2) '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
        ext w
        simp only [Set.mem_compl_iff, spectrum_toeplitzPolyOp, Set.mem_image]
        constructor
        · intro hw
          refine ⟨(w - k) / c₂, ?_, by field_simp [hc₂]; ring⟩
          rintro ⟨z, hz, hEqz⟩
          exact hw ⟨z, hz, by rw [hpeval, hd, hEqz]; field_simp [hc₂]; ring⟩
        · rintro ⟨u, hu, rfl⟩ ⟨z, hz, hEqz⟩
          rw [hpeval, hd] at hEqz
          have hu' : (z + 0) ^ 2 = u := by
            have : c₂ * (z + 0) ^ 2 = c₂ * u := by linear_combination hEqz
            exact mul_left_cancel₀ hc₂ this
          exact hu ⟨z, hz, hu'⟩
      rw [hEq]
      exact (isConnected_compl_sq_shift_real 0).image _
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    · let u : ℂ := (‖d‖ : ℂ) / d
      have hu_norm : ‖u‖ = 1 := by
        simp [u, div_self (norm_pos_iff.2 hd).ne']
      have hu_ne : u ≠ 0 := by
        intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
      have hud : u * d = (‖d‖ : ℂ) := by
        dsimp only [u]; exact div_mul_cancel₀ _ hd
      have hEq : (spectrum ℂ (toeplitzPolyOp p))ᶜ =
          (fun w : ℂ => (c₂ / u ^ 2) * w + k) ''
            ((fun z : ℂ => (z + (‖d‖ : ℂ)) ^ 2) '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
        have hcoeff_ne : c₂ / u ^ 2 ≠ 0 := div_ne_zero hc₂ (pow_ne_zero 2 hu_ne)
        ext w
        simp only [Set.mem_compl_iff, spectrum_toeplitzPolyOp, Set.mem_image,
          Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hw
          refine ⟨(w - k) / (c₂ / u ^ 2), ?_, by field_simp [hcoeff_ne]; ring⟩
          rintro ⟨z', hz', hEqz'⟩
          refine hw ⟨z' / u, ?_, ?_⟩
          · rw [norm_div, hu_norm, div_one]; exact hz'
          · rw [hpeval]
            have hfac : (z' / u + d) ^ 2 = (z' + (‖d‖ : ℂ)) ^ 2 / u ^ 2 := by
              rw [← hud]; field_simp [hu_ne]
            rw [hfac, hEqz']
            field_simp [hc₂, hu_ne]
            ring
        · rintro ⟨v, hv, rfl⟩ ⟨z, hz, hEqz⟩
          rw [hpeval] at hEqz
          refine hv ⟨u * z, by rw [norm_mul, hu_norm, one_mul]; exact hz, ?_⟩
          have hfac : (u * z + (‖d‖ : ℂ)) ^ 2 = u ^ 2 * (z + d) ^ 2 := by
            rw [← hud]; ring
          rw [hfac]
          have h1 : c₂ * (z + d) ^ 2 = (c₂ / u ^ 2) * v := by linear_combination hEqz
          have h2 : c₂ * (u ^ 2 * (z + d) ^ 2) = c₂ * v := by
            calc c₂ * (u ^ 2 * (z + d) ^ 2) = u ^ 2 * (c₂ * (z + d) ^ 2) := by ring
              _ = u ^ 2 * ((c₂ / u ^ 2) * v) := by rw [h1]
              _ = c₂ * v := by field_simp [hu_ne]
          exact mul_left_cancel₀ hc₂ h2
      rw [hEq]
      exact (isConnected_compl_sq_shift_real ‖d‖).image _
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn

/-- Every bounded self-adjoint operator on a nontrivial complex Hilbert space has real spectrum. -/
private theorem mem_resolventSet_of_im_ne_zero_of_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ContinuousLinearMap.adjoint A = A) {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ resolventSet ℂ A := by
  let T : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - A
  have hlower : ∀ (w : ℂ) (x : H), |w.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) w - A) x‖ := by
    intro w x
    by_cases hx : x = 0
    · subst hx; simp
    · have hAx_im : (⟪x, A x⟫_ℂ).im = 0 := by
        have hconj : starRingEnd ℂ ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
          rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hA]
        have him := congrArg Complex.im hconj
        simp only [Complex.conj_im] at him
        linarith
      have hin : ⟪x, (algebraMap ℂ (H →L[ℂ] H) w - A) x⟫_ℂ =
          w * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, A x⟫_ℂ := by
        simp [Algebra.algebraMap_eq_smul_one, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K]
      have him_eq : (⟪x, (algebraMap ℂ (H →L[ℂ] H) w - A) x⟫_ℂ).im = w.im * ‖x‖ ^ 2 := by
        rw [hin, Complex.sub_im, hAx_im, sub_zero, Complex.mul_im, Complex.ofReal_im,
          Complex.ofReal_re]
        ring
      have h1 : |w.im| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖(algebraMap ℂ (H →L[ℂ] H) w - A) x‖ := by
        calc |w.im| * ‖x‖ ^ 2 = |w.im * ‖x‖ ^ 2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
          _ = |(⟪x, (algebraMap ℂ (H →L[ℂ] H) w - A) x⟫_ℂ).im| := by rw [him_eq]
          _ ≤ ‖⟪x, (algebraMap ℂ (H →L[ℂ] H) w - A) x⟫_ℂ‖ := Complex.abs_im_le_norm _
          _ ≤ ‖x‖ * ‖(algebraMap ℂ (H →L[ℂ] H) w - A) x‖ := norm_inner_le_norm _ _
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      nlinarith
  have hpos : 0 < |z.im| := abs_pos.2 hz
  have hinj : Function.Injective T := by
    intro x₁ x₂ h
    have h0 : T (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hle := hlower z (x₁ - x₂)
    change |z.im| * ‖x₁ - x₂‖ ≤ ‖T (x₁ - x₂)‖ at hle
    rw [h0, norm_zero] at hle
    have : ‖x₁ - x₂‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu htend
    choose v hv using hu
    have hv' : ∀ n, T (v n) = u n := hv
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 htend.cauchySeq) (|z.im| * ε) (mul_pos hpos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hTmn : ‖T (v m - v n)‖ < |z.im| * ε := by
        rw [map_sub, hv' m, hv' n, ← dist_eq_norm]
        exact hN m hm n hn
      have hle := hlower z (v m - v n)
      change |z.im| * ‖v m - v n‖ ≤ ‖T (v m - v n)‖ at hle
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx : Tendsto (fun n => u n) atTop (𝓝 (T x)) := by
      have h1 := (T.continuous.tendsto x).comp hx
      exact h1.congr fun n => hv' n
    exact ⟨x, tendsto_nhds_unique hTx htend⟩
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hTadj : ContinuousLinearMap.adjoint T = algebraMap ℂ (H →L[ℂ] H) (star z) - A := by
      dsimp only [T]
      rw [map_sub, hA, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_smulₛₗ, starRingEnd_apply, ← ContinuousLinearMap.star_eq_adjoint, star_one]
    have hzero : ContinuousLinearMap.adjoint T y = 0 := by
      refine ext_inner_left ℂ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal _ y).1 hy (T x) ⟨x, rfl⟩
    rw [hTadj] at hzero
    have hle := hlower (star z) y
    rw [hzero, norm_zero] at hle
    have hsim : |(star z).im| = |z.im| := by simp
    rw [hsim] at hle
    have : ‖y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact norm_eq_zero.1 this
  have hsurj : Function.Surjective T := by
    have htop : LinearMap.range T.toLinearMap = ⊤ := by
      have : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
      have : (LinearMap.range T.toLinearMap).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace (K := LinearMap.range T.toLinearMap)
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range T.toLinearMap), horth,
        Submodule.bot_orthogonal_eq_top]
    intro y
    have : y ∈ LinearMap.range T.toLinearMap := htop ▸ Submodule.mem_top
    exact this
  let eLin : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let invCLM : H →L[ℂ] H :=
    LinearMap.mkContinuous eLin.symm.toLinearMap |z.im|⁻¹ fun y => by
      have hle := hlower z (eLin.symm y)
      change |z.im| * ‖eLin.symm y‖ ≤ ‖T (eLin.symm y)‖ at hle
      have hTe : T (eLin.symm y) = y := eLin.apply_symm_apply y
      rw [hTe] at hle
      calc ‖eLin.symm y‖ = |z.im|⁻¹ * (|z.im| * ‖eLin.symm y‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ |z.im|⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
  refine ⟨⟨T, invCLM, ?_, ?_⟩, rfl⟩
  · ext y
    change T (eLin.symm y) = y
    exact eLin.apply_symm_apply y
  · ext x
    change eLin.symm (T x) = x
    exact eLin.symm_apply_apply x

/-- Any bounded self-adjoint operator on a nontrivial complex Hilbert space has connected resolvent
set (since its spectrum is a bounded subset of `ℝ`). -/
private theorem isConnected_resolventSet_of_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A : H →L[ℂ] H}
    (hA : ContinuousLinearMap.adjoint A = A) :
    IsConnected (spectrum ℂ A)ᶜ := by
  let R : ℝ := ‖A‖ + 1
  have hR_pos : 0 < R := by linarith [norm_nonneg A]
  have hbase : (R : ℂ) ∈ (spectrum ℂ A)ᶜ := by
    intro hmem
    have hle := spectrum.subset_closedBall_norm A hmem
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le] at hle
    linarith
  have him_mem : ∀ w : ℂ, w.im ≠ 0 → w ∈ (spectrum ℂ A)ᶜ := fun _ hw =>
    not_not.2 (mem_resolventSet_of_im_ne_zero_of_selfAdjoint hA hw)
  have hre_mem : ∀ w : ℂ, ‖A‖ < w.re → w ∈ (spectrum ℂ A)ᶜ := by
    intro w hw hmem
    have hle := spectrum.subset_closedBall_norm A hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    have hre : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    linarith
  have hpc : IsPathConnected (spectrum ℂ A)ᶜ := by
    refine ⟨(R : ℂ), hbase, fun z hz => ?_⟩
    by_cases him : 0 ≤ z.im
    · -- Connect `R` → `R + I` → `z + I` → `z`.
      let γ₁ : Path (R : ℂ) ((R : ℂ) + Complex.I) :=
        { toFun := fun t => (R : ℂ) + (t : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ₂ : Path ((R : ℂ) + Complex.I) (z + Complex.I) :=
        { toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * z + Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ₃ : Path (z + Complex.I) z :=
        { toFun := fun t => z + ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      refine ⟨(γ₁.trans γ₂).trans γ₃, fun t => ?_⟩
      have hmem := Path.trans_range (γ₁.trans γ₂) γ₃ ▸ Set.mem_range_self t
      rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hmem12 := Path.trans_range γ₁ γ₂ ▸ Set.mem_range_self s
        rw [← hs]
        rcases hmem12 with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [← hu]
          exact hre_mem _ (by simp [γ₁, R])
        · rw [← hu]
          apply him_mem
          have : (γ₂ u).im = (u : ℝ) * z.im + 1 := by simp [γ₂]
          have hpos : 0 < (γ₂ u).im := by nlinarith [u.2.1]
          exact hpos.ne'
      · rw [← hs]
        by_cases h1 : (s : ℝ) = 1
        · have : γ₃ s = z := by simp [γ₃, h1]
          rw [this]; exact hz
        · apply him_mem
          have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
          have : (γ₃ s).im = z.im + (1 - (s : ℝ)) := by simp [γ₃]
          linarith
    · -- `z.im < 0`: connect `R` → `R - I` → `z - I` → `z`.
      push Not at him
      let γ₁ : Path (R : ℂ) ((R : ℂ) - Complex.I) :=
        { toFun := fun t => (R : ℂ) - (t : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ₂ : Path ((R : ℂ) - Complex.I) (z - Complex.I) :=
        { toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * z - Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ₃ : Path (z - Complex.I) z :=
        { toFun := fun t => z - ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      refine ⟨(γ₁.trans γ₂).trans γ₃, fun t => ?_⟩
      have hmem := Path.trans_range (γ₁.trans γ₂) γ₃ ▸ Set.mem_range_self t
      rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hmem12 := Path.trans_range γ₁ γ₂ ▸ Set.mem_range_self s
        rw [← hs]
        rcases hmem12 with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [← hu]
          exact hre_mem _ (by simp [γ₁, R])
        · rw [← hu]
          apply him_mem
          have : (γ₂ u).im = (u : ℝ) * z.im - 1 := by simp [γ₂]
          have hneg : (γ₂ u).im < 0 := by nlinarith [u.2.1]
          exact hneg.ne
      · rw [← hs]
        apply him_mem
        have : (γ₃ s).im = z.im - (1 - (s : ℝ)) := by simp [γ₃]
        have hneg : (γ₃ s).im < 0 := by linarith [s.2.2]
        exact hneg.ne
  exact hpc.isConnected

/-- Diagonal unitary `(U_ω f)(n) = ω^n f(n)` on `ℓ²(ℕ)` for `‖ω‖ = 1`. -/
private noncomputable def diagUnitary (ω : ℂ) (hω : ‖ω‖ = 1) : Ell2Nat ≃ₗᵢ[ℂ] Ell2Nat :=
  let hω_ne : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω; norm_num at hω
  let hω_inv : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  let mulDiag (u : ℂ) (hu : ‖u‖ = 1) (f : Ell2Nat) : Ell2Nat :=
    ⟨fun n => u ^ n * f n, by
      have hf := (memℓp_two_iff _).1 (lp.memℓp f)
      exact (memℓp_two_iff _).2 <| hf.congr fun n => by
        simp [hu]⟩
  { toFun := mulDiag ω hω
    invFun := mulDiag ω⁻¹ hω_inv
    map_add' := fun f g => lp.ext <| funext fun n => by
      change ω ^ n * (f n + g n) = ω ^ n * f n + ω ^ n * g n; ring
    map_smul' := fun c f => lp.ext <| funext fun n => by
      change ω ^ n * (c * f n) = c * (ω ^ n * f n); ring
    left_inv := fun f => lp.ext <| funext fun n => by
      change ω⁻¹ ^ n * (ω ^ n * f n) = f n
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hω_ne, one_pow, one_mul]
    right_inv := fun f => lp.ext <| funext fun n => by
      change ω ^ n * (ω⁻¹ ^ n * f n) = f n
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]
    norm_map' := fun f => by
      have hsq : ‖mulDiag ω hω f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        refine tsum_congr fun n => ?_
        change ‖ω ^ n * f n‖ ^ 2 = ‖f n‖ ^ 2
        simp [hω]
      change ‖mulDiag ω hω f‖ = ‖f‖
      nlinarith [norm_nonneg (mulDiag ω hω f), norm_nonneg f] }

private theorem conjIsometry_diagUnitary_shiftOp (ω : ℂ) (hω : ‖ω‖ = 1) :
    Resolvent.conjIsometry (diagUnitary ω hω) shiftOp = ω • shiftOp := by
  have hω_ne : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω; norm_num at hω
  ext f n
  cases n with
  | zero =>
    change ω ^ 0 * (shiftOp ((diagUnitary ω hω).symm f)) 0 = ω * (shiftOp f 0)
    simp [shiftOp_apply_zero]
  | succ n =>
    change ω ^ (n + 1) * (shiftOp ((diagUnitary ω hω).symm f)) (n + 1) = ω * (shiftOp f (n + 1))
    rw [shiftOp_apply_succ, shiftOp_apply_succ]
    change ω ^ (n + 1) * (ω⁻¹ ^ n * f n) = ω * f n
    rw [pow_succ', mul_assoc, ← mul_assoc (ω ^ n), ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow,
      one_mul]

private theorem conjIsometry_diagUnitary_backShiftOp (ω : ℂ) (hω : ‖ω‖ = 1) :
    Resolvent.conjIsometry (diagUnitary ω hω) backShiftOp = ω⁻¹ • backShiftOp := by
  have hω_ne : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω; norm_num at hω
  ext f n
  change ω ^ n * (backShiftOp ((diagUnitary ω hω).symm f)) n = ω⁻¹ * (backShiftOp f n)
  rw [backShiftOp_apply, backShiftOp_apply]
  change ω ^ n * (ω⁻¹ ^ (n + 1) * f (n + 1)) = ω⁻¹ * f (n + 1)
  rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]

/-- Wiener–Hopf factorization for the tridiagonal Toeplitz operator `T = α S† + γ S` when
`‖α‖ > ‖γ‖ > 0`: its resolvent set is the image of `{z | ‖z‖ > 1}` under `z ↦ α z + γ z⁻¹`. -/
private theorem resolventSet_tridiag_gt {α γ : ℂ} (hγ : γ ≠ 0) (hgt : ‖γ‖ < ‖α‖) :
    (spectrum ℂ (α • backShiftOp + γ • shiftOp))ᶜ =
      (fun z : ℂ => α * z + γ * z⁻¹) '' (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  have hα : α ≠ 0 := by
    intro h; rw [h, norm_zero] at hgt; linarith [norm_nonneg γ]
  let T : Ell2Nat →L[ℂ] Ell2Nat := α • backShiftOp + γ • shiftOp
  have hfac : ∀ r₁ r₂ : ℂ,
      α • ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp)) =
        α • backShiftOp - algebraMap ℂ _ (α * (r₁ + r₂)) + (α * (r₁ * r₂)) • shiftOp := by
    intro r₁ r₂
    ext f n
    simp only [FunLike.coe_smul, Pi.smul_apply, mul_apply_eq_comp,
      FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      Algebra.algebraMap_eq_smul_one, one_apply_eq_self]
    have hbs : backShiftOp (shiftOp f) = f := by
      simp
    have hmap : backShiftOp (f - r₂ • shiftOp f) = backShiftOp f - r₂ • f := by
      rw [map_sub, map_smul, hbs]
    rw [hmap]
    change α * ((backShiftOp f n - r₂ * f n) - r₁ * (f n - r₂ * shiftOp f n)) =
      (α * backShiftOp f n - α * (r₁ + r₂) * f n) + α * (r₁ * r₂) * shiftOp f n
    ring
  have hunit_shift : ∀ r₂ : ℂ, ‖r₂‖ < 1 → IsUnit ((1 : Ell2Nat →L[ℂ] Ell2Nat) - r₂ • shiftOp) := by
    intro r₂ hr₂
    by_cases h0 : r₂ = 0
    · subst h0
      have hz : (0 : ℂ) • shiftOp = 0 := by ext x; simp
      rw [hz, sub_zero]
      exact isUnit_one
    · rw [Resolvent.isUnit_one_sub_smul_iff h0]
      refine not_not.1 ?_
      change r₂⁻¹ ∉ spectrum ℂ shiftOp
      rw [spectrum_shiftOp, Metric.mem_closedBall, dist_zero_right, norm_inv]
      have hpos : 0 < ‖r₂‖ := norm_pos_iff.2 h0
      rw [not_le]
      exact (one_lt_inv₀ hpos).2 hr₂
  have hunit_back : ∀ r₁ : ℂ, 1 < ‖r₁‖ → IsUnit (backShiftOp - algebraMap ℂ _ r₁) := by
    intro r₁ hr₁
    have hmem : r₁ ∈ resolventSet ℂ backShiftOp := by
      refine not_not.1 fun hsp => ?_
      have hle := spectrum.subset_closedBall_norm backShiftOp hsp
      have hb := norm_backShiftOp_le
      rw [Metric.mem_closedBall, dist_zero_right] at hle
      linarith
    have hu : IsUnit (algebraMap ℂ _ r₁ - backShiftOp) := hmem
    have hneg : backShiftOp - algebraMap ℂ _ r₁ = -(algebraMap ℂ _ r₁ - backShiftOp) := by abel
    rw [hneg]
    exact hu.neg
  have hmem_spec_of_roots : ∀ (r₁ r₂ : ℂ), ‖r₁‖ < 1 → ‖r₂‖ < 1 → r₁ * r₂ = γ / α →
      α * (r₁ + r₂) ∈ spectrum ℂ T := by
    intro r₁ r₂ hr₁ hr₂ hprod
    have hsr : ‖star r₁‖ < 1 := by simpa using hr₁
    let k : Ell2Nat := szegoKernel (star r₁) hsr
    have hk_ne : k ≠ 0 := szegoKernel_ne_zero (star r₁) hsr
    have hk_eig : (backShiftOp - algebraMap ℂ _ r₁) k = 0 := by
      simp only [FunLike.coe_sub, Pi.sub_apply, Algebra.algebraMap_eq_smul_one,
        FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self]
      rw [backShiftOp_szegoKernel, star_star, sub_self]
    obtain ⟨u, hu⟩ := hunit_shift r₂ hr₂
    let v : Ell2Nat := (u⁻¹ : (Ell2Nat →L[ℂ] Ell2Nat)ˣ).1 k
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : (1 - r₂ • shiftOp) v = k := by
        rw [← hu]
        change ((u : Ell2Nat →L[ℂ] Ell2Nat) *
          ((u⁻¹ : (Ell2Nat →L[ℂ] Ell2Nat)ˣ) : Ell2Nat →L[ℂ] Ell2Nat)) k = k
        rw [Units.mul_inv]; rfl
      rw [hv0, map_zero] at h1
      exact hk_ne h1.symm
    have hTv : T v = (α * (r₁ + r₂)) • v := by
      have hfac' := hfac r₁ r₂
      rw [hprod, mul_div_cancel₀ _ hα] at hfac'
      have h0 : (α • backShiftOp - algebraMap ℂ _ (α * (r₁ + r₂)) + γ • shiftOp) v = 0 := by
        rw [← hfac']
        simp only [FunLike.coe_smul, Pi.smul_apply, mul_apply_eq_comp]
        have h1 : (1 - r₂ • shiftOp) v = k := by
          rw [← hu]
          change ((u : Ell2Nat →L[ℂ] Ell2Nat) *
            ((u⁻¹ : (Ell2Nat →L[ℂ] Ell2Nat)ˣ) : Ell2Nat →L[ℂ] Ell2Nat)) k = k
          rw [Units.mul_inv]; rfl
        rw [h1, hk_eig, smul_zero]
      have hsub : T v - (α * (r₁ + r₂)) • v = 0 := by
        have hEq : T - algebraMap ℂ _ (α * (r₁ + r₂)) =
            α • backShiftOp - algebraMap ℂ _ (α * (r₁ + r₂)) + γ • shiftOp := by
          dsimp only [T]; abel
        have h0' : (T - algebraMap ℂ _ (α * (r₁ + r₂))) v = 0 := by rwa [hEq]
        simpa [Algebra.algebraMap_eq_smul_one] using h0'
      exact sub_eq_zero.1 hsub
    exact Resolvent.mem_spectrum_of_eigenvector T hv_ne hTv
  ext lam
  simp only [Set.mem_image, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro hres
    -- Solve `r^2 - (lam / α) r + (γ / α) = 0` via quadratic formula in `ℂ`.
    let b : ℂ := lam / α
    let c : ℂ := γ / α
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * c) (by norm_num : 0 < 2)
    let s₁ : ℂ := (b + δ) / 2
    let s₂ : ℂ := (b - δ) / 2
    let r₁ : ℂ := if ‖s₂‖ ≤ ‖s₁‖ then s₁ else s₂
    let r₂ : ℂ := if ‖s₂‖ ≤ ‖s₁‖ then s₂ else s₁
    have hsum : r₁ + r₂ = b := by
      dsimp only [r₁, r₂, s₁, s₂]; split_ifs <;> ring
    have hprod : r₁ * r₂ = c := by
      have h12 : s₁ * s₂ = c := by
        dsimp only [s₁, s₂]
        have : (b + δ) * (b - δ) = b ^ 2 - δ ^ 2 := by ring
        rw [div_mul_div_comm, this, hδ]
        ring
      dsimp only [r₁, r₂]; split_ifs
      · exact h12
      · rw [mul_comm]; exact h12
    have hle_norm : ‖r₂‖ ≤ ‖r₁‖ := by
      dsimp only [r₁, r₂]; split_ifs with h
      · exact h
      · exact le_of_not_ge h
    have hr₂_lt : ‖r₂‖ < 1 := by
      have hprod_lt : ‖r₁‖ * ‖r₂‖ < 1 := by
        rw [← norm_mul, hprod, norm_div, div_lt_one (norm_pos_iff.2 hα)]
        exact hgt
      nlinarith [norm_nonneg r₂]
    have hr₁_gt : 1 < ‖r₁‖ := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hlt | heq
      · have hlam_eq : lam = α * (r₁ + r₂) := by rw [hsum]; exact (mul_div_cancel₀ _ hα).symm
        rw [hlam_eq] at hres
        exact hres (hmem_spec_of_roots r₁ r₂ hlt hr₂_lt hprod)
      · -- `‖r₁‖ = 1`: approximate radially from inside the unit circle.
        have hr₁_ne : r₁ ≠ 0 := fun h => by rw [h, norm_zero] at heq; norm_num at heq
        have hlam_eq : lam = α * r₁ + γ * r₁⁻¹ := by
          have hr₂_eq : r₂ = (γ / α) * r₁⁻¹ := by
            have hprod' : r₁ * r₂ = γ / α := hprod
            rw [← hprod']; field_simp [hr₁_ne]
          have : lam = α * (r₁ + r₂) := by rw [hsum]; exact (mul_div_cancel₀ _ hα).symm
          rw [this, hr₂_eq]; field_simp [hα, hr₁_ne]
        let ρ : ℕ → ℝ := fun n => 1 - 1 / (n + 2 : ℝ)
        have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              simp only [Function.comp_apply, one_div]; push_cast; congr 1; ring
          simpa [ρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        have hseq_tend : Tendsto (fun n : ℕ => α * ((ρ n : ℂ) * r₁) + γ * ((ρ n : ℂ) * r₁)⁻¹)
            atTop (𝓝 lam) := by
          rw [hlam_eq]
          have h1 : Tendsto (fun n : ℕ => (ρ n : ℂ) * r₁) atTop (𝓝 r₁) := by
            simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hρ_tend).mul_const r₁
          exact (h1.const_mul α).add ((h1.inv₀ hr₁_ne).const_mul γ)
        have hev_mem : ∀ᶠ n : ℕ in atTop,
            α * ((ρ n : ℂ) * r₁) + γ * ((ρ n : ℂ) * r₁)⁻¹ ∈ spectrum ℂ T := by
          have hgap : ‖γ‖ / ‖α‖ < 1 := (div_lt_one (norm_pos_iff.2 hα)).2 hgt
          filter_upwards [hρ_tend.eventually (Ioi_mem_nhds hgap)] with n hn
          have hρ_pos : 0 < ρ n := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (norm_nonneg _)) hn
          have hρ_lt : ρ n < 1 := by
            dsimp only [ρ]
            have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
            linarith
          let r₁' : ℂ := (ρ n : ℂ) * r₁
          let r₂' : ℂ := (γ / α) * r₁'⁻¹
          have hr₁'_norm : ‖r₁'‖ = ρ n := by
            simp [r₁', Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, heq]
          have hr₁'_ne : r₁' ≠ 0 := by
            rw [← norm_ne_zero_iff, hr₁'_norm]; exact hρ_pos.ne'
          have hr₂'_lt : ‖r₂'‖ < 1 := by
            rw [norm_mul, norm_div, norm_inv, hr₁'_norm, ← div_eq_mul_inv, div_lt_one hρ_pos]
            exact hn
          have hsum' : α * (r₁' + r₂') = α * r₁' + γ * r₁'⁻¹ := by
            dsimp only [r₂']; field_simp [hα, hr₁'_ne]
          rw [← hsum']
          exact hmem_spec_of_roots r₁' r₂' (hr₁'_norm.symm ▸ hρ_lt) hr₂'_lt (by
            dsimp only [r₂']; field_simp [hr₁'_ne])
        exact hres ((spectrum.isClosed T).mem_of_tendsto hseq_tend hev_mem)
    refine ⟨r₁, hr₁_gt, ?_⟩
    have hr₁_ne : r₁ ≠ 0 := by
      intro h; rw [h, norm_zero] at hr₁_gt; linarith
    have hr₂_eq : r₂ = (γ / α) * r₁⁻¹ := by
      have hprod' : r₁ * r₂ = γ / α := hprod
      rw [← hprod']; field_simp [hr₁_ne]
    have hlam_eq : lam = α * (r₁ + r₂) := by rw [hsum]; exact (mul_div_cancel₀ _ hα).symm
    rw [hlam_eq, hr₂_eq]
    field_simp [hα, hr₁_ne]
  · rintro ⟨r₁, hr₁, rfl⟩
    have hr₁_ne : r₁ ≠ 0 := by
      intro h; rw [h, norm_zero] at hr₁; linarith
    let r₂ : ℂ := (γ / α) * r₁⁻¹
    have hr₂_lt : ‖r₂‖ < 1 := by
      rw [norm_mul, norm_div, norm_inv, ← div_eq_mul_inv]
      have h1 : ‖γ‖ / ‖α‖ < 1 := (div_lt_one (norm_pos_iff.2 hα)).2 hgt
      calc ‖γ‖ / ‖α‖ / ‖r₁‖ < 1 / 1 := by
            rw [div_one]
            calc ‖γ‖ / ‖α‖ / ‖r₁‖ ≤ ‖γ‖ / ‖α‖ := by
                  rw [div_le_iff₀ (by linarith)]
                  nlinarith [div_nonneg (norm_nonneg γ) (norm_nonneg α)]
              _ < 1 := h1
        _ = 1 := div_one 1
    have hprod : r₁ * r₂ = γ / α := by dsimp only [r₂]; field_simp [hr₁_ne]
    have hsum : α * (r₁ + r₂) = α * r₁ + γ * r₁⁻¹ := by
      dsimp only [r₂]; field_simp [hα, hr₁_ne]
    have hfac' := hfac r₁ r₂
    rw [hprod, mul_div_cancel₀ _ hα, hsum] at hfac'
    have hEq : T - algebraMap ℂ _ (α * r₁ + γ * r₁⁻¹) =
        α • ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp)) := by
      rw [hfac']; dsimp only [T]; abel
    have hneg : algebraMap ℂ _ (α * r₁ + γ * r₁⁻¹) - T =
        -(α • ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp))) := by
      rw [← hEq]; abel
    rw [spectrum.notMem_iff]
    change IsUnit (algebraMap ℂ _ (α * r₁ + γ * r₁⁻¹) - T)
    have hprod_unit : IsUnit ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp)) :=
      (hunit_back r₁ hr₁).mul (hunit_shift r₂ hr₂_lt)
    have hsmul_eq : α • ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp)) =
        algebraMap ℂ (Ell2Nat →L[ℂ] Ell2Nat) α *
          ((backShiftOp - algebraMap ℂ _ r₁) * (1 - r₂ • shiftOp)) := by
      ext f
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hneg, hsmul_eq]
    exact (((Units.mk0 α hα).isUnit.map (algebraMap ℂ (Ell2Nat →L[ℂ] Ell2Nat))).mul hprod_unit).neg

/-- Every tridiagonal Toeplitz operator `α S† + γ S` has connected resolvent set. -/
private theorem isConnected_resolventSet_tridiag_zero (α γ : ℂ) :
    IsConnected (spectrum ℂ (α • backShiftOp + γ • shiftOp))ᶜ := by
  by_cases hα : α = 0
  · subst hα
    have heq : (0 : ℂ) • backShiftOp + γ • shiftOp =
        toeplitzPolyOp (Polynomial.C γ * Polynomial.X) := by
      ext f n
      simp [toeplitzPolyOp, Algebra.algebraMap_eq_smul_one]
    rw [heq]
    exact isConnected_resolventSet_poly_deg_le_two _ (by
      calc (Polynomial.C γ * Polynomial.X).natDegree
          ≤ (Polynomial.C γ).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ ≤ 2 := by norm_num)
  · by_cases hγ : γ = 0
    · subst hγ
      rw [← isConnected_resolventSet_adjoint]
      have hadj : ContinuousLinearMap.adjoint (α • backShiftOp + (0 : ℂ) • shiftOp) =
          toeplitzPolyOp (Polynomial.C (star α) * Polynomial.X) := by
        have h0s : (0 : ℂ) • shiftOp = 0 := by ext x; simp
        rw [h0s, add_zero, map_smulₛₗ, starRingEnd_apply, adjoint_backShiftOp]
        ext f n
        simp [toeplitzPolyOp, Algebra.algebraMap_eq_smul_one]
      rw [hadj]
      exact isConnected_resolventSet_poly_deg_le_two _ (by
        calc (Polynomial.C (star α) * Polynomial.X).natDegree
            ≤ (Polynomial.C (star α)).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ ≤ 2 := by norm_num)
    · rcases lt_trichotomy ‖γ‖ ‖α‖ with hgt | heq | hlt
      · rw [resolventSet_tridiag_gt hγ hgt]
        have hcont : ContinuousOn (fun z : ℂ => α * z + γ * z⁻¹)
            (Metric.closedBall (0 : ℂ) 1)ᶜ := by
          intro z hz
          have hz0 : z ≠ 0 := by
            intro h0; subst h0; exact hz (by simp)
          exact ((continuousAt_const.mul continuousAt_id).add
            (continuousAt_const.mul (continuousAt_inv₀ hz0))).continuousWithinAt
        exact (isConnected_compl_closedBall 0 1).image _ hcont
      · -- `‖α‖ = ‖γ‖ > 0`: diagonal unitary conjugation reduces to a scalar multiple of `S† + S`.
        obtain ⟨ω, hω_sq⟩ := IsAlgClosed.exists_pow_nat_eq (α / γ) (by norm_num : 0 < 2)
        have hω_norm : ‖ω‖ = 1 := by
          have hsq : ‖ω‖ ^ 2 = 1 := by
            rw [← norm_pow, hω_sq, norm_div, heq, div_self (norm_pos_iff.2 hα).ne']
          nlinarith [norm_nonneg ω]
        have hω_ne : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω_norm; norm_num at hω_norm
        have hconj :
            Resolvent.conjIsometry (diagUnitary ω hω_norm) (α • backShiftOp + γ • shiftOp) =
              (γ * ω) • (backShiftOp + shiftOp) := by
          rw [map_add, map_smul, map_smul, conjIsometry_diagUnitary_backShiftOp,
            conjIsometry_diagUnitary_shiftOp, smul_smul, smul_smul]
          have hcoeff : α * ω⁻¹ = γ * ω := by
            have h1 : α = γ * ω ^ 2 := by rw [hω_sq]; exact (mul_div_cancel₀ _ hγ).symm
            rw [h1]; field_simp [hω_ne]
          rw [hcoeff, smul_add]
        have hres_eq : (spectrum ℂ (α • backShiftOp + γ • shiftOp))ᶜ =
            (spectrum ℂ ((γ * ω) • (backShiftOp + shiftOp)))ᶜ := by
          ext z
          simp only [Set.mem_compl_iff, spectrum.notMem_iff]
          have hset := Resolvent.resolventSet_conjIsometry (diagUnitary ω hω_norm)
            (α • backShiftOp + γ • shiftOp)
          rw [hconj] at hset
          exact Set.ext_iff.1 hset.symm z
        rw [hres_eq, isConnected_resolventSet_smul _ (mul_ne_zero hγ hω_ne)]
        apply isConnected_resolventSet_of_selfAdjoint
        rw [map_add, adjoint_backShiftOp, adjoint_shiftOp, add_comm]
      · -- `‖α‖ < ‖γ‖`: take the adjoint to reduce to `‖star α‖ < ‖star γ‖`.
        rw [← isConnected_resolventSet_adjoint]
        have hadj : ContinuousLinearMap.adjoint (α • backShiftOp + γ • shiftOp) =
            star γ • backShiftOp + star α • shiftOp := by
          rw [map_add, map_smulₛₗ, map_smulₛₗ, starRingEnd_apply, starRingEnd_apply,
            adjoint_backShiftOp, adjoint_shiftOp, add_comm]
        rw [hadj]
        have hα' : star α ≠ 0 := by simpa using hα
        have hgt' : ‖star α‖ < ‖star γ‖ := by simpa using hlt
        rw [resolventSet_tridiag_gt hα' hgt']
        have hcont : ContinuousOn (fun z : ℂ => star γ * z + star α * z⁻¹)
            (Metric.closedBall (0 : ℂ) 1)ᶜ := by
          intro z hz
          have hz0 : z ≠ 0 := by
            intro h0; subst h0; exact hz (by simp)
          exact ((continuousAt_const.mul continuousAt_id).add
            (continuousAt_const.mul (continuousAt_inv₀ hz0))).continuousWithinAt
        exact (isConnected_compl_closedBall 0 1).image _ hcont

/-- Every Laurent symbol supported in `[0, 2]` equals `laurentOfPoly` of a degree `≤ 2` polynomial. -/
private theorem exists_poly_deg_le_two_of_bandBound {a : ℤ →₀ ℂ} {q : ℕ}
    (ha : laurentBandBound a 0 q) (hq : q ≤ 2) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2 ∧ toeplitzOp a = toeplitzPolyOp p := by
  let p : Polynomial ℂ :=
    Polynomial.C (a 0) + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2) * Polynomial.X ^ 2
  have hdeg : p.natDegree ≤ 2 := by
    have h0 : (Polynomial.C (a 0)).natDegree ≤ 2 := by simp
    have h1 : (Polynomial.C (a 1) * Polynomial.X).natDegree ≤ 2 := by
      calc (Polynomial.C (a 1) * Polynomial.X).natDegree
          ≤ (Polynomial.C (a 1)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ ≤ 2 := by norm_num
    have h2 : (Polynomial.C (a 2) * Polynomial.X ^ 2).natDegree ≤ 2 := by
      calc (Polynomial.C (a 2) * Polynomial.X ^ 2).natDegree
          ≤ (Polynomial.C (a 2)).natDegree + (Polynomial.X ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 2 := by simp
        _ = 2 := by norm_num
    exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le h0 h1) h2
  have ha_eq : a = laurentOfPoly p := by
    ext k
    rw [laurentOfPoly_apply]
    by_cases hk : k ∈ a.support
    · have hbd := ha k hk
      have h0 : (0 : ℤ) ≤ k := by omega
      have h2 : k ≤ 2 := by omega
      simp only [h0, ↓reduceIte]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [p]
    · have hak0 : a k = 0 := Finsupp.notMem_support_iff.1 hk
      rw [hak0]
      split_ifs with h0
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
        rcases hcases with rfl | rfl | rfl | h3
        · simp [p, hak0]
        · simp [p, hak0]
        · simp [p, hak0]
        · symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
  refine ⟨p, hdeg, ?_⟩
  rw [ha_eq, toeplitzOp_laurentOfPoly]

/-- **Sharpness of Laurent band span 3**: every banded half-line Toeplitz operator `T(a)` whose
Laurent symbol is supported in `[-p, q]` with band span `p + q ≤ 2` has connected resolvent set. -/
theorem isConnected_resolventSet_of_bandSpan_le_two {a : ℤ →₀ ℂ} {p q : ℕ}
    (ha : laurentBandBound a p q) (hpq : p + q ≤ 2) :
    IsConnected (spectrum ℂ (toeplitzOp a))ᶜ := by
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨P, hPdeg, hPeq⟩ := exists_poly_deg_le_two_of_bandBound ha (by omega)
    rw [hPeq]
    exact isConnected_resolventSet_poly_deg_le_two P hPdeg
  · by_cases hq0 : q = 0
    · subst hq0
      rw [← isConnected_resolventSet_adjoint, adjoint_toeplitzOp]
      have hstar := laurentBandBound_starLaurent ha
      obtain ⟨P, hPdeg, hPeq⟩ := exists_poly_deg_le_two_of_bandBound hstar (by omega)
      rw [hPeq]
      exact isConnected_resolventSet_poly_deg_le_two P hPdeg
    · have hp1 : p = 1 := by omega
      have hq1 : q = 1 := by omega
      subst hp1; subst hq1
      have ha_eq : toeplitzOp a = (a (-1) • backShiftOp + a 1 • shiftOp) + a 0 • 1 := by
        have hsub : a.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
          intro k hk
          have hbd := ha k hk
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        unfold toeplitzOp
        rw [Finsupp.sum_of_support_subset a hsub _ (fun _ _ => by ext x; simp)]
        simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
          Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
        have hm1 : shiftPow (-1) = backShiftOp := by
          simpa using shiftPow_neg_ofNat 1
        have h0 : shiftPow 0 = 1 := by
          simpa using shiftPow_ofNat 0
        have h1 : shiftPow 1 = shiftOp := by
          simpa using shiftPow_ofNat 1
        rw [hm1, h0, h1]
        abel
      rw [ha_eq, isConnected_resolventSet_add_smul]
      exact isConnected_resolventSet_tridiag_zero (a (-1)) (a 1)

/-- Combining Theorem 2.1 with `isConnected_resolventSet_of_bandSpan_le_two`: every Laurent
symbol of band span `p + q ≤ 2` satisfies Böttcher–Grudsky Conjecture 2.3 for all compact-channel
triples `(B, C)`. -/
theorem satisfiesBGConjecture23_of_bandSpan_le_two {a : ℤ →₀ ℂ} {p q : ℕ}
    (ha : laurentBandBound a p q) (hpq : p + q ≤ 2)
    (B C : Ell2Nat →L[ℂ] Ell2Nat) (hcomp : IsCompactOperator B ∨ IsCompactOperator C) :
    SatisfiesBGConjecture23 (toeplitzOp a) B C :=
  satisfiesBGConjecture23_of_isConnected_resolventSet (toeplitzOp a) B C hcomp
    (isConnected_resolventSet_of_bandSpan_le_two ha hpq)

end ToeplitzSpectralValueJumps

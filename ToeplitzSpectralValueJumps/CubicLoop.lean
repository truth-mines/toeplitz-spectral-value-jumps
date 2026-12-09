module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ToeplitzSpectralValueJumps.Defs

/-!
# The Cubic Toeplitz Symbol, Its Jordan Loop, and Exact Winding Number

This file constructs the cubic symbol
`a(z) = (z + 11 / 10)^3 + (z + 11 / 10) / 16`
together with the vertical segment
`γ(t) = -17 / 20 + i t` (`t ∈ [-1/2, 1/2]`) inside the open unit disk and its image curve
`g(t) = a(γ(t)) = (1/32 - 3 t²/4) + i t(1/4 - t²)`.

Without appealing to the general Jordan Curve Theorem, we give explicit algebraic descriptions of
the bounded interior `loopInterior` (`D_J`) and unbounded exterior `loopExterior` (`E_J`) of the
loop `loopSet = g([-1/2, 1/2])`, prove both are open and path-connected, and compute the winding
integral
`windingInt λ = (2πi)⁻¹ ∫_{-1/2}^{1/2} g'(t) / (g(t) - λ) dt`
exactly: `windingInt λ = 1` on `loopInterior` and `windingInt λ = 0` on `loopExterior`.
-/

@[expose] public section

open scoped Real
open Filter MeasureTheory Topology

namespace ToeplitzSpectralValueJumps

/-! ## The cubic polynomial and distance from the origin -/

theorem cubicPoly_eval (z : ℂ) :
    cubicPoly.eval z = (z + 11 / 10) ^ 3 + (z + 11 / 10) / 16 := by
  simp [cubicPoly]
  ring

theorem cubicPoly_eval_factor (z : ℂ) :
    cubicPoly.eval z =
      (z + 11 / 10) * (z + 11 / 10 - Complex.I / 4) * (z + 11 / 10 + Complex.I / 4) := by
  rw [cubicPoly_eval]
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination ((z + 11 / 10) / 16) * hI

theorem cubicPoly_deriv_eval (z : ℂ) :
    cubicPoly.derivative.eval z = 3 * (z + 11 / 10) ^ 2 + 1 / 16 := by
  unfold cubicPoly
  simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, add_zero, zero_add, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Nat.cast_ofNat]

theorem cubicPoly_natDegree_le : cubicPoly.natDegree ≤ 3 := by
  unfold cubicPoly
  have h1 : ((Polynomial.X + Polynomial.C (11 / 10 : ℂ)) ^ 3).natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have hx : (Polynomial.X + Polynomial.C (11 / 10 : ℂ)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    omega
  have h2 : (Polynomial.C (1 / 16 : ℂ) * (Polynomial.X + Polynomial.C (11 / 10 : ℂ))).natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hx : (Polynomial.X + Polynomial.C (11 / 10 : ℂ)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    simp only [Polynomial.natDegree_C, zero_add]
    omega
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)

theorem norm_cubicPoly_eval_ge {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 / 1000 : ℝ) ≤ ‖cubicPoly.eval z‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hre_ge : (-1 : ℝ) ≤ z.re := by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    linarith [(abs_le.1 h1).1]
  have hre : (1 / 10 : ℝ) ≤ (z + 11 / 10).re := by
    have h11 : ((11 / 10 : ℂ)).re = 11 / 10 := by norm_num
    rw [Complex.add_re, h11]
    linarith
  have h1 : (1 / 10 : ℝ) ≤ ‖z + 11 / 10‖ :=
    le_trans hre (Complex.re_le_norm _)
  have h2 : (1 / 10 : ℝ) ≤ ‖z + 11 / 10 - Complex.I / 4‖ := by
    have hre2 : (z + 11 / 10 - Complex.I / 4).re = (z + 11 / 10).re := by
      simp
    exact le_trans (hre2 ▸ hre) (Complex.re_le_norm _)
  have h3 : (1 / 10 : ℝ) ≤ ‖z + 11 / 10 + Complex.I / 4‖ := by
    have hre3 : (z + 11 / 10 + Complex.I / 4).re = (z + 11 / 10).re := by
      simp
    exact le_trans (hre3 ▸ hre) (Complex.re_le_norm _)
  rw [cubicPoly_eval_factor, norm_mul, norm_mul]
  have h12 : (1 / 100 : ℝ) ≤ ‖z + 11 / 10‖ * ‖z + 11 / 10 - Complex.I / 4‖ := by
    nlinarith [norm_nonneg (z + 11 / 10), norm_nonneg (z + 11 / 10 - Complex.I / 4)]
  nlinarith [norm_nonneg (z + 11 / 10 + Complex.I / 4)]

/-- The open ball `B(0, 1/1000)` lies inside the resolvent set of `a(S)`. -/
theorem ball_subset_cubicSpec_compl :
    Metric.ball (0 : ℂ) (1 / 1000) ⊆ cubicSpecᶜ := by
  intro w hw hmem
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [cubicSpec, spectrum_toeplitzPolyOp] at hmem
  rcases hmem with ⟨z, hz, rfl⟩
  have hge := norm_cubicPoly_eval_ge hz
  linarith

theorem zero_mem_cubicSpec_compl : (0 : ℂ) ∈ cubicSpecᶜ :=
  ball_subset_cubicSpec_compl (Metric.mem_ball_self (by norm_num))

/-! ## The interior segment `γ` and the Jordan loop `J = a(γ)` -/

/-- The vertical segment `γ(t) = -17/20 + i t` inside the open unit disk. -/
noncomputable def gammaSeg (t : ℝ) : ℂ :=
  (-17 / 20 : ℂ) + (t : ℂ) * Complex.I

theorem gammaSeg_re (t : ℝ) : (gammaSeg t).re = -17 / 20 := by
  simp [gammaSeg]

theorem gammaSeg_im (t : ℝ) : (gammaSeg t).im = t := by
  simp [gammaSeg]

theorem continuous_gammaSeg : Continuous gammaSeg := by
  unfold gammaSeg
  fun_prop

theorem norm_sq_gammaSeg_le {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖gammaSeg t‖ ^ 2 ≤ 389 / 400 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gammaSeg_re, gammaSeg_im]
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have h1 := ht.1
    have h2 := ht.2
    nlinarith
  nlinarith

theorem norm_gammaSeg_lt_one {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖gammaSeg t‖ < 1 := by
  have hsq := norm_sq_gammaSeg_le ht
  nlinarith [norm_nonneg (gammaSeg t)]

/-- The parametrized image loop `g(t) = a(γ(t))`. -/
noncomputable def loopCurve (t : ℝ) : ℂ :=
  cubicPoly.eval (gammaSeg t)

/-- The velocity `g'(t) = a'(γ(t)) * i`. -/
noncomputable def loopCurveDeriv (t : ℝ) : ℂ :=
  cubicPoly.derivative.eval (gammaSeg t) * Complex.I

/-- The image curve `J = g([-1/2, 1/2]) ⊆ K`. -/
def loopSet : Set ℂ :=
  loopCurve '' Set.Icc (-1 / 2 : ℝ) (1 / 2)

theorem loopCurve_eq (t : ℝ) :
    loopCurve t =
      ((1 / 32 - 3 / 4 * t ^ 2 : ℝ) : ℂ) + ((t * (1 / 4 - t ^ 2) : ℝ) : ℂ) * Complex.I := by
  unfold loopCurve
  rw [cubicPoly_eval, gammaSeg]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  push_cast
  linear_combination ((3 / 4 : ℂ) * (t : ℂ) ^ 2) * hI2 + ((t : ℂ) ^ 3) * hI3

theorem loopCurve_re (t : ℝ) : (loopCurve t).re = 1 / 32 - 3 / 4 * t ^ 2 := by
  rw [loopCurve_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im]
  ring

theorem loopCurve_im (t : ℝ) : (loopCurve t).im = t * (1 / 4 - t ^ 2) := by
  rw [loopCurve_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.I_re]
  ring

theorem loopCurve_factor (t : ℝ) :
    loopCurve t =
      ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      ((1 / 4 : ℂ) + ((t - 1 / 4 : ℝ) : ℂ) * Complex.I) *
      ((1 / 4 : ℂ) + ((t + 1 / 4 : ℝ) : ℂ) * Complex.I) := by
  unfold loopCurve
  rw [cubicPoly_eval_factor, gammaSeg]
  push_cast
  ring

theorem loopCurve_neg_half : loopCurve (-1 / 2) = (-5 / 32 : ℂ) := by
  rw [loopCurve_eq]
  norm_num

theorem loopCurve_pos_half : loopCurve (1 / 2) = (-5 / 32 : ℂ) := by
  rw [loopCurve_eq]
  norm_num

theorem loopCurveDeriv_eq (t : ℝ) :
    loopCurveDeriv t = ((-3 / 2 * t : ℝ) : ℂ) + ((1 / 4 - 3 * t ^ 2 : ℝ) : ℂ) * Complex.I := by
  unfold loopCurveDeriv
  rw [cubicPoly_deriv_eval, gammaSeg]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  push_cast
  linear_combination ((3 / 2 : ℂ) * (t : ℂ)) * hI2 + (3 * (t : ℂ) ^ 2) * hI3

theorem continuous_loopCurve : Continuous loopCurve := by
  unfold loopCurve
  exact cubicPoly.continuous.comp continuous_gammaSeg

theorem continuous_loopCurveDeriv : Continuous loopCurveDeriv := by
  unfold loopCurveDeriv
  exact (cubicPoly.derivative.continuous.comp continuous_gammaSeg).mul continuous_const

theorem hasDerivAt_gammaSeg (t : ℝ) : HasDerivAt gammaSeg Complex.I t := by
  unfold gammaSeg
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using h1.mul_const Complex.I
  exact h2.const_add (-17 / 20 : ℂ)

theorem hasDerivAt_loopCurve (t : ℝ) : HasDerivAt loopCurve (loopCurveDeriv t) t := by
  unfold loopCurve loopCurveDeriv
  have hp : HasDerivAt (fun z : ℂ => cubicPoly.eval z)
      (cubicPoly.derivative.eval (gammaSeg t)) (gammaSeg t) :=
    cubicPoly.hasDerivAt (gammaSeg t)
  exact hp.comp t (hasDerivAt_gammaSeg t)

theorem loopSet_subset_cubicSpec : loopSet ⊆ cubicSpec := by
  rintro w ⟨t, ht, rfl⟩
  rw [cubicSpec, spectrum_toeplitzPolyOp]
  refine ⟨gammaSeg t, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_gammaSeg_lt_one ht).le

theorem isCompact_loopSet : IsCompact loopSet :=
  isCompact_Icc.image continuous_loopCurve

/-! ## Explicit Jordan interior `D_J` and exterior `E_J` -/

theorem continuous_loopProfile : Continuous loopProfile := by
  unfold loopProfile
  fun_prop

theorem loopProfile_loopCurve_re (t : ℝ) :
    loopProfile (loopCurve t).re = (loopCurve t).im ^ 2 := by
  rw [loopCurve_re, loopCurve_im, loopProfile]
  ring

theorem loopProfile_pos {x : ℝ} (h1 : -5 / 32 < x) (h2 : x < 1 / 32) :
    0 < loopProfile x := by
  unfold loopProfile
  have hs1 : 0 < 4 / 3 * (1 / 32 - x) := by linarith
  have hs2 : 0 < 1 / 4 - 4 / 3 * (1 / 32 - x) := by linarith
  positivity

theorem loopProfile_nonneg {x : ℝ} (_h1 : -5 / 32 ≤ x) (h2 : x ≤ 1 / 32) :
    0 ≤ loopProfile x := by
  unfold loopProfile
  have hs1 : 0 ≤ 4 / 3 * (1 / 32 - x) := by linarith
  positivity

theorem loopProfile_le_one_sixtyfourth {x : ℝ} (h1 : -5 / 32 ≤ x) (h2 : x ≤ 1 / 32) :
    loopProfile x ≤ 1 / 64 := by
  unfold loopProfile
  set s := 4 / 3 * (1 / 32 - x)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 / 4 := by dsimp [s]; linarith
  have hsq : (1 / 4 - s) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
  nlinarith

/-- The unbounded exterior `E_J` of the loop `J`. -/
def loopExterior : Set ℂ :=
  (loopInterior ∪ loopSet)ᶜ

theorem zero_mem_loopInterior : (0 : ℂ) ∈ loopInterior := by
  simp only [loopInterior, Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [loopProfile]

theorem loopInterior_union_loopSet_eq :
    loopInterior ∪ loopSet =
      {w : ℂ | -5 / 32 ≤ w.re ∧ w.re ≤ 1 / 32 ∧ w.im ^ 2 ≤ loopProfile w.re} := by
  ext w
  constructor
  · rintro (hw | ⟨t, ht, rfl⟩)
    · exact ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
    · simp only [Set.mem_ofPred_eq]
      rw [loopProfile_loopCurve_re, loopCurve_re]
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      refine ⟨by nlinarith, by nlinarith [sq_nonneg t], le_rfl⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hstrict : -5 / 32 < w.re ∧ w.re < 1 / 32 ∧ w.im ^ 2 < loopProfile w.re
    · exact Or.inl hstrict
    · right
      set s := 4 / 3 * (1 / 32 - w.re)
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 / 4 := by dsimp [s]; linarith
      have him_eq : w.im ^ 2 = loopProfile w.re := by
        by_cases hre1 : w.re = -5 / 32
        · have hp0 : loopProfile w.re = 0 := by rw [hre1]; norm_num [loopProfile]
          rw [hp0] at h3 ⊢
          nlinarith [sq_nonneg w.im]
        · by_cases hre2 : w.re = 1 / 32
          · have hp0 : loopProfile w.re = 0 := by rw [hre2]; norm_num [loopProfile]
            rw [hp0] at h3 ⊢
            nlinarith [sq_nonneg w.im]
          · have hlt1 : -5 / 32 < w.re := lt_of_le_of_ne h1 (Ne.symm hre1)
            have hlt2 : w.re < 1 / 32 := lt_of_le_of_ne h2 hre2
            by_contra hne
            exact hstrict ⟨hlt1, hlt2, lt_of_le_of_ne h3 hne⟩
      set r := Real.sqrt s
      have hr0 : 0 ≤ r := Real.sqrt_nonneg s
      have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
      have hr_le : r ≤ 1 / 2 := by nlinarith
      have him_sq : w.im ^ 2 = (r * (1 / 4 - r ^ 2)) ^ 2 := by
        rw [him_eq, loopProfile, mul_pow, hr2]
      have hcases : w.im = r * (1 / 4 - r ^ 2) ∨ w.im = -(r * (1 / 4 - r ^ 2)) :=
        sq_eq_sq_iff_eq_or_eq_neg.1 him_sq
      rcases hcases with him | him
      · refine ⟨r, ⟨by linarith, hr_le⟩, Complex.ext ?_ ?_⟩
        · rw [loopCurve_re, hr2]; dsimp [s]; ring
        · rw [loopCurve_im]; exact him.symm
      · refine ⟨-r, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
        · rw [loopCurve_re, neg_sq, hr2]; dsimp [s]; ring
        · rw [loopCurve_im, neg_sq]; linarith

theorem disjoint_loopInterior_loopSet : Disjoint loopInterior loopSet := by
  rw [Set.disjoint_left]
  rintro w hw ⟨t, -, rfl⟩
  have h := hw.2.2
  rw [loopProfile_loopCurve_re] at h
  exact lt_irrefl _ h

theorem loopSet_compl_eq_union : loopSetᶜ = loopInterior ∪ loopExterior := by
  ext w
  simp only [Set.mem_compl_iff, Set.mem_union, loopExterior]
  constructor
  · intro hw
    by_cases hi : w ∈ loopInterior
    · exact Or.inl hi
    · exact Or.inr fun h => h.elim hi hw
  · rintro (hi | he) hJ
    · exact Set.disjoint_left.1 disjoint_loopInterior_loopSet hi hJ
    · exact he (Or.inr hJ)

theorem disjoint_loopInterior_loopExterior : Disjoint loopInterior loopExterior := by
  rw [Set.disjoint_left]
  intro w hi he
  exact he (Or.inl hi)

theorem isOpen_loopInterior : IsOpen loopInterior := by
  have h1 : IsOpen {w : ℂ | -5 / 32 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < 1 / 32} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | w.im ^ 2 < loopProfile w.re} :=
    isOpen_lt (Complex.continuous_im.pow 2) (continuous_loopProfile.comp Complex.continuous_re)
  exact h1.inter (h2.inter h3)

theorem isClosed_loopInterior_union_loopSet : IsClosed (loopInterior ∪ loopSet) := by
  rw [loopInterior_union_loopSet_eq]
  have h1 : IsClosed {w : ℂ | -5 / 32 ≤ w.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {w : ℂ | w.re ≤ 1 / 32} :=
    isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {w : ℂ | w.im ^ 2 ≤ loopProfile w.re} :=
    isClosed_le (Complex.continuous_im.pow 2) (continuous_loopProfile.comp Complex.continuous_re)
  exact h1.inter (h2.inter h3)

theorem isOpen_loopExterior : IsOpen loopExterior :=
  isClosed_loopInterior_union_loopSet.isOpen_compl

theorem isCompact_loopInterior_union_loopSet : IsCompact (loopInterior ∪ loopSet) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_loopInterior_union_loopSet ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨2, ?_⟩
  intro w hw
  rw [loopInterior_union_loopSet_eq] at hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hprof := loopProfile_le_one_sixtyfourth hw.1 hw.2.1
  have hsq : ‖w‖ ^ 2 ≤ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hw.1, hw.2.1, hw.2.2, hprof]
  nlinarith [norm_nonneg w]

theorem mem_loopExterior_of_re_gt {w : ℂ} (h : 1 / 32 < w.re) : w ∈ loopExterior := by
  intro hw
  rw [loopInterior_union_loopSet_eq] at hw
  linarith [hw.2.1]

theorem mem_loopExterior_of_re_lt {w : ℂ} (h : w.re < -5 / 32) : w ∈ loopExterior := by
  intro hw
  rw [loopInterior_union_loopSet_eq] at hw
  linarith [hw.1]

theorem mem_loopExterior_of_im_sq_gt {w : ℂ} (h : 1 / 64 < w.im ^ 2) : w ∈ loopExterior := by
  intro hw
  rw [loopInterior_union_loopSet_eq] at hw
  have hprof := loopProfile_le_one_sixtyfourth hw.1 hw.2.1
  linarith [hw.2.2]

/-- Helper: a straight line segment stays in `S` whenever all convex combinations belong to `S`. -/
private theorem joinedIn_segment {S : Set ℂ} {a b : ℂ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ S) :
    JoinedIn S a b := by
  refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }, ?_⟩
  intro t
  exact hseg t t.2.1 t.2.2

theorem isConnected_loopInterior : IsConnected loopInterior := by
  refine IsPathConnected.isConnected ⟨0, zero_mem_loopInterior, fun w hw => ?_⟩
  have hseg1 : JoinedIn loopInterior w (w.re : ℂ) := by
    refine joinedIn_segment fun t ht0 ht1 => ?_
    have hre : ((1 - t) • w + t • (w.re : ℂ)).re = w.re := by
      simp [Complex.real_smul]; ring
    have him : ((1 - t) • w + t • (w.re : ℂ)).im = (1 - t) * w.im := by
      simp [Complex.real_smul]
    refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1, ?_⟩
    rw [hre, him, mul_pow]
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have hle : (1 - t) ^ 2 * w.im ^ 2 ≤ w.im ^ 2 := by nlinarith [sq_nonneg w.im]
    exact lt_of_le_of_lt hle hw.2.2
  have hseg2 : JoinedIn loopInterior (w.re : ℂ) 0 := by
    refine joinedIn_segment fun t ht0 ht1 => ?_
    have hre : ((1 - t) • (w.re : ℂ) + t • (0 : ℂ)).re = (1 - t) * w.re := by
      simp [Complex.real_smul]
    have him : ((1 - t) • (w.re : ℂ) + t • (0 : ℂ)).im = 0 := by
      simp [Complex.real_smul]
    have h1 : -5 / 32 < (1 - t) * w.re := by nlinarith [hw.1, hw.2.1]
    have h2 : (1 - t) * w.re < 1 / 32 := by nlinarith [hw.1, hw.2.1]
    refine ⟨by rw [hre]; exact h1, by rw [hre]; exact h2, ?_⟩
    rw [hre, him]
    simpa using loopProfile_pos h1 h2
  exact (hseg1.trans hseg2).symm

theorem isConnected_loopExterior : IsConnected loopExterior := by
  have h1mem : (1 : ℂ) ∈ loopExterior := mem_loopExterior_of_re_gt (by norm_num)
  refine IsPathConnected.isConnected ⟨1, h1mem, fun w hw => ?_⟩
  have hpath : JoinedIn loopExterior w 1 := by
    by_cases hgt : 1 / 32 < w.re
    · refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_re_gt ?_
      have hre : ((1 - t) • w + t • (1 : ℂ)).re = (1 - t) * w.re + t := by
        simp [Complex.real_smul]
      rw [hre]
      have hnonneg : 0 ≤ (1 - t) * (w.re - 1 / 32) := mul_nonneg (by linarith) (by linarith)
      by_cases ht0' : t = 0
      · subst ht0'; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        nlinarith
    · by_cases hlt : w.re < -5 / 32
      · let p1 : ℂ := ⟨w.re, 1⟩
        let p2 : ℂ := ⟨1, 1⟩
        have h1 : JoinedIn loopExterior w p1 := by
          refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_re_lt ?_
          have hre : ((1 - t) • w + t • p1).re = w.re := by
            simp [p1, Complex.real_smul]; ring
          rw [hre]; exact hlt
        have h2 : JoinedIn loopExterior p1 p2 := by
          refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_im_sq_gt ?_
          have him : ((1 - t) • p1 + t • p2).im = 1 := by
            simp [p1, p2, Complex.real_smul]
          rw [him]; norm_num
        have h3 : JoinedIn loopExterior p2 1 := by
          refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_re_gt ?_
          have hre : ((1 - t) • p2 + t • (1 : ℂ)).re = 1 := by
            simp [p2, Complex.real_smul]
          rw [hre]; norm_num
        exact (h1.trans h2).trans h3
      · have hle1 : -5 / 32 ≤ w.re := not_lt.1 hlt
        have hle2 : w.re ≤ 1 / 32 := not_lt.1 hgt
        have him_gt : loopProfile w.re < w.im ^ 2 := by
          by_contra hle
          exact hw (by rw [loopInterior_union_loopSet_eq]; exact ⟨hle1, hle2, not_lt.1 hle⟩)
        have hprof_nn : 0 ≤ loopProfile w.re := loopProfile_nonneg hle1 hle2
        have him_ne : w.im ≠ 0 := by
          intro h0; rw [h0] at him_gt; nlinarith
        rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
        · let y : ℝ := min w.im (-1)
          let p1 : ℂ := ⟨w.re, y⟩
          let p2 : ℂ := ⟨1, y⟩
          have hy_le : y ≤ w.im := min_le_left _ _
          have hy_neg1 : y ≤ -1 := min_le_right _ _
          have h1 : JoinedIn loopExterior w p1 := by
            refine joinedIn_segment fun t ht0 ht1 => ?_
            intro hmem
            rw [loopInterior_union_loopSet_eq] at hmem
            have hre : ((1 - t) • w + t • p1).re = w.re := by
              simp [p1, Complex.real_smul]; ring
            have him : ((1 - t) • w + t • p1).im = (1 - t) * w.im + t * y := by
              simp [p1, Complex.real_smul]
            have hle_im : (1 - t) * w.im + t * y ≤ w.im := by nlinarith
            have hsq : w.im ^ 2 ≤ ((1 - t) * w.im + t * y) ^ 2 := by nlinarith
            have h3 := hmem.2.2
            rw [hre, him] at h3
            linarith
          have h2 : JoinedIn loopExterior p1 p2 := by
            refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_im_sq_gt ?_
            have him : ((1 - t) • p1 + t • p2).im = y := by
              simp [p1, p2, Complex.real_smul]; ring
            rw [him]; nlinarith
          have h3 : JoinedIn loopExterior p2 1 := by
            refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_re_gt ?_
            have hre : ((1 - t) • p2 + t • (1 : ℂ)).re = 1 := by
              simp [p2, Complex.real_smul]
            rw [hre]; norm_num
          exact (h1.trans h2).trans h3
        · let y : ℝ := max w.im 1
          let p1 : ℂ := ⟨w.re, y⟩
          let p2 : ℂ := ⟨1, y⟩
          have hy_ge : w.im ≤ y := le_max_left _ _
          have hy_pos1 : 1 ≤ y := le_max_right _ _
          have h1 : JoinedIn loopExterior w p1 := by
            refine joinedIn_segment fun t ht0 ht1 => ?_
            intro hmem
            rw [loopInterior_union_loopSet_eq] at hmem
            have hre : ((1 - t) • w + t • p1).re = w.re := by
              simp [p1, Complex.real_smul]; ring
            have him : ((1 - t) • w + t • p1).im = (1 - t) * w.im + t * y := by
              simp [p1, Complex.real_smul]
            have hge_im : w.im ≤ (1 - t) * w.im + t * y := by nlinarith
            have hsq : w.im ^ 2 ≤ ((1 - t) * w.im + t * y) ^ 2 := by nlinarith
            have h3 := hmem.2.2
            rw [hre, him] at h3
            linarith
          have h2 : JoinedIn loopExterior p1 p2 := by
            refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_im_sq_gt ?_
            have him : ((1 - t) • p1 + t • p2).im = y := by
              simp [p1, p2, Complex.real_smul]; ring
            rw [him]; nlinarith
          have h3 : JoinedIn loopExterior p2 1 := by
            refine joinedIn_segment fun t ht0 ht1 => mem_loopExterior_of_re_gt ?_
            have hre : ((1 - t) • p2 + t • (1 : ℂ)).re = 1 := by
              simp [p2, Complex.real_smul]
            rw [hre]; norm_num
          exact (h1.trans h2).trans h3
  exact hpath.symm

/-- Every connected component of `Kᶜ` meeting `D_J` lies wholly inside `D_J`. -/
theorem connectedComponentIn_cubicSpec_compl_subset_loopInterior {w : ℂ}
    (hwK : w ∈ cubicSpecᶜ) (hwD : w ∈ loopInterior) :
    connectedComponentIn cubicSpecᶜ w ⊆ loopInterior := by
  have hsub : connectedComponentIn cubicSpecᶜ w ⊆ loopInterior ∪ loopExterior := by
    rw [← loopSet_compl_eq_union]
    exact (connectedComponentIn_subset cubicSpecᶜ w).trans
      (Set.compl_subset_compl.2 loopSet_subset_cubicSpec)
  have hconn : IsPreconnected (connectedComponentIn cubicSpecᶜ w) :=
    isPreconnected_connectedComponentIn
  have hne : (connectedComponentIn cubicSpecᶜ w ∩ loopInterior).Nonempty :=
    ⟨w, mem_connectedComponentIn hwK, hwD⟩
  exact hconn.subset_left_of_subset_union isOpen_loopInterior isOpen_loopExterior
    disjoint_loopInterior_loopExterior hsub hne

/-! ## Exact computation of the winding integral `windingInt` -/

/-- The winding integral `(2πi)⁻¹ ∫_{-1/2}^{1/2} g'(t) / (g(t) - λ) dt`. -/
noncomputable def windingInt (lam : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t / (loopCurve t - lam)

theorem windingInt_is_int {lam : ℂ} (hlam : lam ∉ loopSet) :
    ∃ n : ℤ, windingInt lam = (n : ℂ) := by
  let f : ℝ → ℂ := fun t => loopCurveDeriv t / (loopCurve t - lam)
  have hne : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), loopCurve t - lam ≠ 0 := by
    intro t ht h0
    exact hlam ⟨t, ht, sub_eq_zero.1 h0⟩
  have hf_cont : ContinuousOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine continuous_loopCurveDeriv.continuousOn.div
      (continuous_loopCurve.continuousOn.sub continuousOn_const) hne
  let h : ℝ → ℂ := fun s => ∫ t in (-1 / 2 : ℝ)..s, f t
  let F : ℝ → ℂ := fun s => Complex.exp (-h s) * (loopCurve s - lam)
  have hInt : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), IntervalIntegrable f volume (-1 / 2) s := by
    intro s hs
    apply ContinuousOn.intervalIntegrable
    refine hf_cont.mono ?_
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc_right hs.2
  have hF_cont : ContinuousOn F (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have hh_cont : ContinuousOn h (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      have hint : IntegrableOn f (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) volume := by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        exact hf_cont.integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hint
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hc
      exact hc
    exact (Complex.continuous_exp.comp_continuousOn hh_cont.neg).mul
      (continuous_loopCurve.continuousOn.sub continuousOn_const)
  have hF_deriv : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt F 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hs.1.le, hs.2.le⟩
    have hnhds : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume := by
      have hm : StronglyMeasurableAtFilter f (𝓝[Set.Icc (-1 / 2 : ℝ) (1 / 2)] s) volume :=
        hf_cont.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet s
      rwa [nhdsWithin_eq_nhds.2 hnhds] at hm
    have hh_deriv : HasDerivAt h (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hInt s hs_mem) hmeas
        (hf_cont.continuousAt hnhds)
    have hexp_deriv : HasDerivAt (fun x => Complex.exp (-h x))
        (Complex.exp (-h s) * (-f s)) s :=
      (Complex.hasDerivAt_exp (-h s)).comp s hh_deriv.neg
    have hsub_deriv : HasDerivAt (fun x => loopCurve x - lam) (loopCurveDeriv s) s :=
      (hasDerivAt_loopCurve s).sub_const lam
    have hmul := hexp_deriv.mul hsub_deriv
    convert hmul using 1
    have hne_s : loopCurve s - lam ≠ 0 := hne s hs_mem
    dsimp [f]
    field_simp [hne_s]
    ring
  have hF_eq : F (1 / 2) = F (-1 / 2) := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hF_cont hF_deriv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.1 h0.symm
  have hF_left : F (-1 / 2) = loopCurve (-1 / 2) - lam := by
    simp [F, h]
  have hF_right : F (1 / 2) = Complex.exp (-h (1 / 2)) * (loopCurve (-1 / 2) - lam) := by
    simp only [F, loopCurve_pos_half, loopCurve_neg_half]
  rw [hF_left, hF_right] at hF_eq
  have hne_end : loopCurve (-1 / 2) - lam ≠ 0 := hne (-1 / 2) ⟨le_rfl, by norm_num⟩
  have hexp_neg : Complex.exp (-h (1 / 2)) = 1 :=
    mul_right_cancel₀ hne_end (by simpa using hF_eq)
  have hexp : Complex.exp (h (1 / 2)) = 1 := by
    have := congrArg Inv.inv hexp_neg
    simpa [Complex.exp_neg] using this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨n, ?_⟩
  unfold windingInt
  change (2 * Real.pi * Complex.I)⁻¹ * h (1 / 2) = (n : ℂ)
  rw [hn]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [h2piI]

theorem continuousOn_windingInt : ContinuousOn windingInt loopSetᶜ := by
  intro lam₀ hlam₀
  have hne : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < ‖loopCurve t - lam₀‖ := by
    intro t ht
    rw [norm_pos_iff, sub_ne_zero]
    intro h0
    exact hlam₀ ⟨t, ht, h0⟩
  have hcont_dist : ContinuousOn (fun t => ‖loopCurve t - lam₀‖) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_loopCurve.continuousOn.sub continuousOn_const).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hcont_dist
  set δ : ℝ := ‖loopCurve t₀ - lam₀‖
  have hδ : 0 < δ := hne t₀ ht₀
  have hcont_deriv : ContinuousOn (fun t => ‖loopCurveDeriv t‖) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuous_loopCurveDeriv.continuousOn.norm
  obtain ⟨t₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hcont_deriv
  set M : ℝ := ‖loopCurveDeriv t₁‖
  have hM : 0 ≤ M := norm_nonneg _
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set K : ℝ := (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2) + 1
  have hK : 0 < K := by
    have h1 : 0 ≤ (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2) := by positivity
    linarith
  refine ⟨min (δ / 2) (ε / K), lt_min (by linarith) (div_pos hε hK), fun lam hlam hdist => ?_⟩
  rw [dist_eq_norm] at hdist
  have hdist1 : ‖lam - lam₀‖ < δ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖lam - lam₀‖ < ε / K := lt_of_lt_of_le hdist (min_le_right _ _)
  have hdiff :
      windingInt lam - windingInt lam₀ =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (loopCurveDeriv t / (loopCurve t - lam) - loopCurveDeriv t / (loopCurve t - lam₀)) := by
    unfold windingInt
    rw [← mul_sub]
    congr 1
    have hint1 : IntervalIntegrable (fun t => loopCurveDeriv t / (loopCurve t - lam)) volume (-1 / 2) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      refine continuous_loopCurveDeriv.continuousOn.div
        (continuous_loopCurve.continuousOn.sub continuousOn_const) fun t ht h0 => ?_
      exact hlam ⟨t, ht, sub_eq_zero.1 h0⟩
    have hint2 : IntervalIntegrable (fun t => loopCurveDeriv t / (loopCurve t - lam₀)) volume (-1 / 2) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      refine continuous_loopCurveDeriv.continuousOn.div
        (continuous_loopCurve.continuousOn.sub continuousOn_const) fun t ht h0 => ?_
      exact hlam₀ ⟨t, ht, sub_eq_zero.1 h0⟩
    exact (intervalIntegral.integral_sub hint1 hint2).symm
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_of_nonneg Real.pi_pos.le]
  have hint_bound :
      ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (loopCurveDeriv t / (loopCurve t - lam) - loopCurveDeriv t / (loopCurve t - lam₀))‖ ≤
        (2 * M / δ ^ 2 * ‖lam - lam₀‖) * |(1 / 2 : ℝ) - (-1 / 2)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    have ht_icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
    have hgt0 : δ ≤ ‖loopCurve t - lam₀‖ := hmin ht_icc
    have hgt1 : δ / 2 ≤ ‖loopCurve t - lam‖ := by
      have htri : ‖loopCurve t - lam₀‖ ≤ ‖loopCurve t - lam‖ + ‖lam - lam₀‖ := by
        have : loopCurve t - lam₀ = (loopCurve t - lam) + (lam - lam₀) := by ring
        rw [this]
        exact norm_add_le _ _
      linarith
    have hne0 : loopCurve t - lam₀ ≠ 0 := by
      rw [← norm_pos_iff]; linarith
    have hne1 : loopCurve t - lam ≠ 0 := by
      rw [← norm_pos_iff]; linarith
    have halg :
        loopCurveDeriv t / (loopCurve t - lam) - loopCurveDeriv t / (loopCurve t - lam₀) =
          loopCurveDeriv t * (lam - lam₀) / ((loopCurve t - lam) * (loopCurve t - lam₀)) := by
      field_simp [hne0, hne1]
      ring
    rw [halg, norm_div, norm_mul, norm_mul]
    have hnum : ‖loopCurveDeriv t‖ * ‖lam - lam₀‖ ≤ M * ‖lam - lam₀‖ :=
      mul_le_mul_of_nonneg_right (hmax ht_icc) (norm_nonneg _)
    have hden : δ ^ 2 / 2 ≤ ‖loopCurve t - lam‖ * ‖loopCurve t - lam₀‖ := by
      nlinarith
    have hden_pos : 0 < δ ^ 2 / 2 := by positivity
    calc
      ‖loopCurveDeriv t‖ * ‖lam - lam₀‖ / (‖loopCurve t - lam‖ * ‖loopCurve t - lam₀‖)
          ≤ (M * ‖lam - lam₀‖) / (δ ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
      _ = 2 * M / δ ^ 2 * ‖lam - lam₀‖ := by ring
  have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
  rw [hlen, mul_one] at hint_bound
  have hpi_inv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hle1 :
      (2 * Real.pi)⁻¹ *
        ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (loopCurveDeriv t / (loopCurve t - lam) - loopCurveDeriv t / (loopCurve t - lam₀))‖ ≤
        (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2) * ‖lam - lam₀‖ := by
    calc
      (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2 * ‖lam - lam₀‖) :=
        mul_le_mul_of_nonneg_left hint_bound hpi_inv
      _ = (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2) * ‖lam - lam₀‖ := by ring
  have hle2 : (2 * Real.pi)⁻¹ * (2 * M / δ ^ 2) * ‖lam - lam₀‖ ≤ K * ‖lam - lam₀‖ := by
    dsimp [K]
    nlinarith [norm_nonneg (lam - lam₀)]
  have hlt3 : K * ‖lam - lam₀‖ < ε := by
    exact (lt_div_iff₀' hK).1 hdist2
  linarith

/-- A continuous integer-valued function on a connected set is constant. -/
private theorem eqOn_of_continuousOn_int {S : Set ℂ} (hS : IsConnected S) {f : ℂ → ℂ}
    (hf : ContinuousOn f S) (hint : ∀ w ∈ S, ∃ n : ℤ, f w = (n : ℂ)) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  -- In `S`, the preimage of `{f a}` equals the preimage of `ball (f a) (1/2)`, hence is clopen.
  have hclopen : ∀ w ∈ S, f w = f a ↔ w ∈ f ⁻¹' Metric.ball (f a) (1 / 2) := by
    intro w hw
    constructor
    · intro h; simp [h]
    · intro h
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at h
      obtain ⟨na, hna⟩ := hint a ha
      obtain ⟨nw, hnw⟩ := hint w hw
      rw [hna, hnw] at h ⊢
      have hcast : ((nw : ℂ) - (na : ℂ)) = ((nw - na : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_intCast] at h
      have habs : |(nw - na : ℤ)| < 1 := by
        have h1 : (|(nw - na : ℤ)| : ℝ) < 1 := by
          have : (|(nw - na : ℤ)| : ℝ) = |(nw - na : ℝ)| := by push_cast; rfl
          linarith
        exact_mod_cast h1
      have hbounds := abs_lt.1 habs
      have : nw = na := by omega
      rw [this]
  -- Show `S ⊆ f ⁻¹' ball (f a) (1/2)` using connectedness of `S`.
  have hpre : IsPreconnected S := hS.isPreconnected
  let A : Set ℂ := f ⁻¹' Metric.ball (f a) (1 / 2)
  let B : Set ℂ := f ⁻¹' (Metric.closedBall (f a) (1 / 2))ᶜ
  have hA : IsOpen (Subtype.val ⁻¹' A : Set S) := by
    have : (Subtype.val ⁻¹' A : Set S) = (S.domRestrict f) ⁻¹' Metric.ball (f a) (1 / 2) := rfl
    rw [this]
    exact Metric.isOpen_ball.preimage hf.domRestrict
  have hB : IsOpen (Subtype.val ⁻¹' B : Set S) := by
    have : (Subtype.val ⁻¹' B : Set S) = (S.domRestrict f) ⁻¹' (Metric.closedBall (f a) (1 / 2))ᶜ := rfl
    rw [this]
    exact Metric.isClosed_closedBall.isOpen_compl.preimage hf.domRestrict
  have hcov : (Set.univ : Set S) ⊆ (Subtype.val ⁻¹' A) ∪ (Subtype.val ⁻¹' B) := by
    rintro ⟨w, hw⟩ _
    by_cases h : f w = f a
    · exact Or.inl ((hclopen w hw).1 h)
    · right
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, B]
      obtain ⟨na, hna⟩ := hint a ha
      obtain ⟨nw, hnw⟩ := hint w hw
      have hne : nw ≠ na := fun heq => h (by rw [hna, hnw, heq])
      rw [hna, hnw]
      have hcast : ((nw : ℂ) - (na : ℂ)) = ((nw - na : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_intCast]
      have hge1 : (1 : ℤ) ≤ |nw - na| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      have hge1' : (1 : ℝ) ≤ |((nw - na : ℤ) : ℝ)| := by exact_mod_cast hge1
      linarith
  have hdisj : Disjoint (Subtype.val ⁻¹' A : Set S) (Subtype.val ⁻¹' B) := by
    rw [Set.disjoint_left]
    rintro ⟨w, hw⟩ h1 h2
    exact h2 (Metric.ball_subset_closedBall h1)
  have hconnS : IsPreconnected (Set.univ : Set S) :=
    (isPreconnected_iff_preconnectedSpace.1 hpre).isPreconnected_univ
  have hneA : ((Set.univ : Set S) ∩ (Subtype.val ⁻¹' A)).Nonempty :=
    ⟨⟨a, ha⟩, trivial, by simp [A]⟩
  have hsubA : (Set.univ : Set S) ⊆ Subtype.val ⁻¹' A :=
    hconnS.subset_left_of_subset_union hA hB hdisj hcov hneA
  have hbA : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' A := hsubA trivial
  exact ((hclopen b hb).2 hbA).symm

/-- On `loopExterior`, `windingInt` vanishes identically. -/
theorem windingInt_eq_zero_of_mem_loopExterior {lam : ℂ} (hlam : lam ∈ loopExterior) :
    windingInt lam = 0 := by
  have h10 : (10 : ℂ) ∈ loopExterior := mem_loopExterior_of_re_gt (by norm_num)
  have heq : windingInt lam = windingInt 10 :=
    (eqOn_of_continuousOn_int isConnected_loopExterior
      (continuousOn_windingInt.mono (by rw [loopSet_compl_eq_union]; exact Set.subset_union_right))
      (fun w hw => windingInt_is_int (fun hJ => hw (Or.inr hJ))) h10 hlam).symm
  rw [heq]
  obtain ⟨n, hn⟩ := windingInt_is_int (fun hJ => h10 (Or.inr hJ))
  have hbound : ‖windingInt 10‖ < 1 := by
    unfold windingInt
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_of_nonneg Real.pi_pos.le]
    have hint :
        ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t / (loopCurve t - 10)‖ ≤
          (1 / 2 : ℝ) * |(1 / 2 : ℝ) - (-1 / 2)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have hderiv_le : ‖loopCurveDeriv t‖ ≤ 1 := by
        have hsq : ‖loopCurveDeriv t‖ ^ 2 ≤ 1 := by
          rw [loopCurveDeriv_eq, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          nlinarith
        nlinarith [norm_nonneg (loopCurveDeriv t)]
      have hcurve_le : ‖loopCurve t‖ ≤ 2 := by
        have hsq : ‖loopCurve t‖ ^ 2 ≤ 4 := by
          rw [Complex.sq_norm, Complex.normSq_apply, loopCurve_re, loopCurve_im]
          nlinarith
        nlinarith [norm_nonneg (loopCurve t)]
      have hden_ge : (8 : ℝ) ≤ ‖loopCurve t - 10‖ := by
        have htri : (10 : ℝ) = ‖(10 : ℂ)‖ := by norm_num
        have h2 : ‖(10 : ℂ)‖ - ‖loopCurve t‖ ≤ ‖(10 : ℂ) - loopCurve t‖ :=
          norm_sub_norm_le _ _
        rw [norm_sub_rev] at h2
        linarith
      rw [norm_div]
      calc
        ‖loopCurveDeriv t‖ / ‖loopCurve t - 10‖ ≤ 1 / 8 :=
          div_le_div₀ zero_le_one hderiv_le (by norm_num) hden_ge
        _ ≤ 1 / 2 := by norm_num
    have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
    rw [hlen, mul_one] at hint
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hinv_le : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi
    have h1 : (2 * Real.pi)⁻¹ *
        ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t / (loopCurve t - 10)‖ ≤
          (2 * Real.pi)⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  rw [hn, Complex.norm_intCast] at hbound
  have hn0 : n = 0 := by
    have habs : |n| < 1 := by exact_mod_cast hbound
    have hbounds := abs_lt.1 habs
    omega
  rw [hn, hn0]
  simp

private lemma arg_pos_lt_pi_div_two {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < Real.pi / 2 := by
  have hz : z ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hnorm : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsin : 0 < Real.sin (Complex.arg z) := by
    rw [Complex.sin_arg]; exact div_pos him hnorm
  have hcos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz]; exact div_pos hre hnorm
  have hmem := Complex.arg_mem_Ioc z
  constructor
  · by_contra hle
    have hle0 : Complex.arg z ≤ 0 := not_lt.1 hle
    have hsn := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hmem.1.le
    linarith
  · by_contra hge
    have hge' : Real.pi / 2 ≤ Complex.arg z := not_lt.1 hge
    have hcn := Real.cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith [hmem.2, Real.pi_pos])
    linarith

private lemma neg_pi_div_two_lt_arg_neg {z : ℂ} (hre : 0 < z.re) (him : z.im < 0) :
    -(Real.pi / 2) < Complex.arg z ∧ Complex.arg z < 0 := by
  have hz : z ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hnorm : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsin : Real.sin (Complex.arg z) < 0 := by
    rw [Complex.sin_arg]; exact div_neg_of_neg_of_pos him hnorm
  have hcos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz]; exact div_pos hre hnorm
  have hmem := Complex.arg_mem_Ioc z
  constructor
  · by_contra hle
    have hle' : Complex.arg z ≤ -(Real.pi / 2) := not_lt.1 hle
    have hneg_ge : Real.pi / 2 ≤ -Complex.arg z := by linarith
    have hneg_le : -Complex.arg z ≤ Real.pi := by linarith [hmem.1]
    have hcn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg_ge (by linarith [hneg_le, Real.pi_pos])
    rw [Real.cos_neg] at hcn
    linarith
  · by_contra hge
    have hge0 : 0 ≤ Complex.arg z := not_lt.1 hge
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hge0 hmem.2
    linarith

private lemma integral_I_div_quarter_add (c : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.I / ((1 / 4 : ℂ) + ((t + c : ℝ) : ℂ) * Complex.I) =
      Complex.log ((1 / 4 : ℂ) + ((1 / 2 + c : ℝ) : ℂ) * Complex.I) -
      Complex.log ((1 / 4 : ℂ) + ((-1 / 2 + c : ℝ) : ℂ) * Complex.I) := by
  let φ : ℝ → ℂ := fun t => (1 / 4 : ℂ) + ((t + c : ℝ) : ℂ) * Complex.I
  have hφ_re : ∀ t : ℝ, (φ t).re = 1 / 4 := fun t => by simp [φ]
  have hφ_slit : ∀ t : ℝ, φ t ∈ Complex.slitPlane := fun t =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [hφ_re]; norm_num))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ Complex.I t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => ((s + c : ℝ) : ℂ)) 1 t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) + (c : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (c : ℂ)
      simpa only [Complex.ofReal_add] using h1
    have h3 : HasDerivAt (fun s : ℝ => ((s + c : ℝ) : ℂ) * Complex.I) Complex.I t := by
      simpa using h2.mul_const Complex.I
    exact h3.const_add (1 / 4 : ℂ)
  have hlog_deriv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun s => Complex.log (φ s)) (Complex.I / φ t) t := by
    intro t _
    exact (hφ_deriv t).clog_real (hφ_slit t)
  have hint : IntervalIntegrable (fun t => Complex.I / φ t) volume (-1 / 2) (1 / 2) := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div ?_ fun t => ?_
    · unfold φ; fun_prop
    · intro h0
      have := hφ_re t
      rw [h0, Complex.zero_re] at this
      norm_num at this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint

/-- At the origin `0 ∈ D_J`, `windingInt 0 = 1`. -/
theorem windingInt_zero : windingInt 0 = 1 := by
  have h0_not : (0 : ℂ) ∉ loopSet :=
    Set.disjoint_left.1 disjoint_loopInterior_loopSet zero_mem_loopInterior
  obtain ⟨n, hn⟩ := windingInt_is_int h0_not
  let φ₁ : ℝ → ℂ := fun t => (1 / 4 : ℂ) + ((t + 0 : ℝ) : ℂ) * Complex.I
  let φ₂ : ℝ → ℂ := fun t => (1 / 4 : ℂ) + ((t + (-1 / 4) : ℝ) : ℂ) * Complex.I
  let φ₃ : ℝ → ℂ := fun t => (1 / 4 : ℂ) + ((t + (1 / 4) : ℝ) : ℂ) * Complex.I
  have hsplit : ∀ t : ℝ,
      loopCurveDeriv t / (loopCurve t - 0) =
        Complex.I / φ₁ t + Complex.I / φ₂ t + Complex.I / φ₃ t := by
    intro t
    have hne1 : φ₁ t ≠ 0 := fun h => by
      have : (φ₁ t).re = 1 / 4 := by simp [φ₁]
      rw [h, Complex.zero_re] at this; norm_num at this
    have hne2 : φ₂ t ≠ 0 := fun h => by
      have : (φ₂ t).re = 1 / 4 := by simp [φ₂]
      rw [h, Complex.zero_re] at this; norm_num at this
    have hne3 : φ₃ t ≠ 0 := fun h => by
      have : (φ₃ t).re = 1 / 4 := by simp [φ₃]
      rw [h, Complex.zero_re] at this; norm_num at this
    have hfac : loopCurve t - 0 = φ₁ t * φ₂ t * φ₃ t := by
      rw [sub_zero, loopCurve_factor]
      simp only [φ₁, φ₂, φ₃, add_zero, sub_eq_add_neg, neg_div]
    rw [hfac, loopCurveDeriv_eq]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    field_simp [hne1, hne2, hne3]
    dsimp [φ₁, φ₂, φ₃]
    push_cast
    linear_combination (-(3 / 2 : ℂ) * (t : ℂ)) * hI2 + (-3 * (t : ℂ) ^ 2 + 1 / 16) * hI3
  have hint_c : ∀ c : ℝ,
      IntervalIntegrable (fun t => Complex.I / ((1 / 4 : ℂ) + ((t + c : ℝ) : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) := by
    intro c
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) fun t h0 => ?_
    have : ((1 / 4 : ℂ) + ((t + c : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp
    rw [h0, Complex.zero_re] at this
    norm_num at this
  have hI_val :
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t / (loopCurve t - 0) =
        (Complex.log (φ₁ (1 / 2)) - Complex.log (φ₁ (-1 / 2))) +
        (Complex.log (φ₂ (1 / 2)) - Complex.log (φ₂ (-1 / 2))) +
        (Complex.log (φ₃ (1 / 2)) - Complex.log (φ₃ (-1 / 2))) := by
    have hcongr :
        (fun t => loopCurveDeriv t / (loopCurve t - 0)) =
          fun t => (Complex.I / φ₁ t + Complex.I / φ₂ t) + Complex.I / φ₃ t :=
      funext hsplit
    rw [hcongr, intervalIntegral.integral_add ((hint_c 0).add (hint_c (-1 / 4))) (hint_c (1 / 4)),
      intervalIntegral.integral_add (hint_c 0) (hint_c (-1 / 4)),
      integral_I_div_quarter_add 0, integral_I_div_quarter_add (-1 / 4),
      integral_I_div_quarter_add (1 / 4)]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_eq_n :
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), loopCurveDeriv t / (loopCurve t - 0) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    have := congrArg (fun z => (2 * Real.pi * Complex.I) * z) hn
    unfold windingInt at this
    rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul, mul_comm] at this
    exact this
  have him_eq :
      (n : ℝ) * (2 * Real.pi) =
        (Complex.arg (φ₁ (1 / 2)) - Complex.arg (φ₁ (-1 / 2))) +
        (Complex.arg (φ₂ (1 / 2)) - Complex.arg (φ₂ (-1 / 2))) +
        (Complex.arg (φ₃ (1 / 2)) - Complex.arg (φ₃ (-1 / 2))) := by
    have h := congrArg Complex.im (hI_eq_n.symm.trans hI_val)
    simpa [Complex.log_im] using h
  have ha1p := arg_pos_lt_pi_div_two (z := φ₁ (1 / 2)) (by simp [φ₁]) (by simp [φ₁])
  have ha2p := arg_pos_lt_pi_div_two (z := φ₂ (1 / 2)) (by simp [φ₂]) (by simp [φ₂]; norm_num)
  have ha3p := arg_pos_lt_pi_div_two (z := φ₃ (1 / 2)) (by simp [φ₃]) (by simp [φ₃]; norm_num)
  have ha1n := neg_pi_div_two_lt_arg_neg (z := φ₁ (-1 / 2)) (by simp [φ₁]) (by simp [φ₁]; norm_num)
  have ha2n := neg_pi_div_two_lt_arg_neg (z := φ₂ (-1 / 2)) (by simp [φ₂]) (by simp [φ₂]; norm_num)
  have ha3n := neg_pi_div_two_lt_arg_neg (z := φ₃ (-1 / 2)) (by simp [φ₃]) (by simp [φ₃]; norm_num)
  have hpos : 0 < (n : ℝ) * (2 * Real.pi) := by linarith
  have hlt : (n : ℝ) * (2 * Real.pi) < 3 * Real.pi := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have hn_lt : (n : ℝ) < 3 / 2 := by nlinarith [Real.pi_pos]
  have hn1 : n = 1 := by
    have h1 : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have h2 : (2 * n : ℤ) < 3 := by
      have : ((2 * n : ℤ) : ℝ) < 3 := by push_cast; linarith
      exact_mod_cast this
    omega
  rw [hn, hn1]
  simp

/-- On `loopInterior`, `windingInt` is identically `1`. -/
theorem windingInt_eq_one_of_mem_loopInterior {lam : ℂ} (hlam : lam ∈ loopInterior) :
    windingInt lam = 1 := by
  have heq : windingInt lam = windingInt 0 :=
    (eqOn_of_continuousOn_int isConnected_loopInterior
      (continuousOn_windingInt.mono (by rw [loopSet_compl_eq_union]; exact Set.subset_union_left))
      (fun w hw => windingInt_is_int (Set.disjoint_left.1 disjoint_loopInterior_loopSet hw))
      zero_mem_loopInterior hlam).symm
  rw [heq, windingInt_zero]

/-- Indicator characterization of `windingInt` on `loopSetᶜ`. -/
theorem windingInt_eq_indicator {lam : ℂ} (hlam : lam ∉ loopSet) :
    windingInt lam = Set.indicator loopInterior (fun _ => (1 : ℂ)) lam := by
  by_cases hi : lam ∈ loopInterior
  · rw [windingInt_eq_one_of_mem_loopInterior hi, Set.indicator_of_mem hi]
  · have he : lam ∈ loopExterior := fun h => h.elim hi hlam
    rw [windingInt_eq_zero_of_mem_loopExterior he, Set.indicator_of_notMem hi]

end ToeplitzSpectralValueJumps

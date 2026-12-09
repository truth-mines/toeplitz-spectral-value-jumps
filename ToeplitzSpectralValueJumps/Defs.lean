module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import ToeplitzSpectralValueJumps.ChallengeDefs
public import ToeplitzSpectralValueJumps.Resolvent

/-!
# Half-Line Toeplitz Operators, Transfer Functions, and Spectral Value Sets

Basic properties of the core objects declared in `ChallengeDefs`:

* `Ell2Nat` is the complex Hilbert space `ℓ²(ℕ)` (identified with the Hardy space `H²(𝔻)`).
* `shiftOp` is the unilateral shift `S` on `Ell2Nat`, `backShiftOp` is its adjoint `S†`, and
  `toeplitzOp a` is the half-line banded Toeplitz operator `∑ₖ aₖ S^{(k)}` for a Laurent polynomial
  symbol `a : ℤ →₀ ℂ`.
* For an analytic polynomial `p : Polynomial ℂ`, `toeplitzPolyOp p = Polynomial.aeval shiftOp p`
  coincides with `toeplitzOp (laurentOfPoly p)` and has spectrum `p(closedBall 0 1)`.
* `szegoKernel z hz` (`‖z‖ < 1`) is the reproducing kernel `n ↦ (star z)^n`, yielding the Hardy
  evaluation `evalH2 f z = ∑' n, f n * z ^ n = ⟪szegoKernel z hz, f⟫_ℂ`, the sharp bound
  `‖evalH2 f z‖ ≤ ‖f‖ / √(1 - ‖z‖²)`, and `evalH2 ((toeplitzPolyOp p - λI)⁻¹ e₀) z = (p(z) - λ)⁻¹`.
* `transferOp A B C λ = C (A - λI)⁻¹ B`, `spectralValueSetOpen` (`U_<(ε)`),
  `spectralValueSetClosed` (`U_≤(ε)`), and `SatisfiesBGConjecture23` formulate Böttcher–Grudsky's
  spectral value sets and Conjecture 2.3 on any complex Hilbert space.
-/

@[expose] public section

open scoped ComplexInnerProductSpace ENNReal InnerProductSpace
open Filter Topology

namespace ToeplitzSpectralValueJumps

/-! ## The Hilbert space `ℓ²(ℕ)` and its standard basis vector `e₀` -/

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_two_iff (f : ℕ → ℂ) : Memℓp f 2 ↔ Summable fun n : ℕ => ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem norm_sq_eq_tsum (f : Ell2Nat) : ‖f‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hnn : 0 ≤ ∑' n : ℕ, ‖f n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

@[simp]
theorem e0_apply_zero : e0 0 = 1 := by
  simp [e0, lp.single_apply]

@[simp]
theorem e0_apply_succ (n : ℕ) : e0 (n + 1) = 0 := by
  simp [e0, lp.single_apply]

@[simp]
theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0, lp.norm_single]

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := norm_e0
  rw [h, norm_zero] at this
  norm_num at this

instance : Nontrivial Ell2Nat := ⟨⟨e0, 0, e0_ne_zero⟩⟩

@[simp]
theorem inner_e0_left (f : Ell2Nat) : ⟪e0, f⟫_ℂ = f 0 := by
  simp [e0, lp.inner_single_left]

@[simp]
theorem inner_e0_right (f : Ell2Nat) : ⟪f, e0⟫_ℂ = star (f 0) := by
  simp [e0, lp.inner_single_right]

/-! ## Unilateral shift `S` and backward shift `S†` -/

@[simp] theorem shiftOp_apply_zero (f : Ell2Nat) : shiftOp f 0 = 0 := rfl
@[simp] theorem shiftOp_apply_succ (f : Ell2Nat) (n : ℕ) : shiftOp f (n + 1) = f n := rfl

@[simp]
theorem norm_shiftOp_apply (f : Ell2Nat) : ‖shiftOp f‖ = ‖f‖ := by
  have hsq : ‖shiftOp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    have hs : Summable fun n : ℕ => ‖shiftOp f n‖ ^ 2 :=
      (memℓp_two_iff _).1 (lp.memℓp (shiftOp f))
    rw [hs.tsum_eq_zero_add]
    simp [shiftOp_apply_zero, shiftOp_apply_succ]
  nlinarith [norm_nonneg (shiftOp f), norm_nonneg f]

theorem norm_shiftOp : ‖shiftOp‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul, norm_shiftOp_apply]
  · have h := shiftOp.le_opNorm e0
    simpa [norm_shiftOp_apply, norm_e0] using h

theorem adjoint_shiftOp : ContinuousLinearMap.adjoint shiftOp = backShiftOp := rfl

theorem inner_backShiftOp_left (f g : Ell2Nat) :
    ⟪backShiftOp f, g⟫_ℂ = ⟪f, shiftOp g⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left shiftOp g f

theorem adjoint_backShiftOp : ContinuousLinearMap.adjoint backShiftOp = shiftOp := by
  rw [← adjoint_shiftOp, ContinuousLinearMap.adjoint_adjoint]

theorem norm_backShiftOp_le : ‖backShiftOp‖ ≤ 1 := by
  rw [backShiftOp, LinearIsometryEquiv.norm_map, norm_shiftOp]

@[simp]
theorem backShiftOp_apply (f : Ell2Nat) (n : ℕ) : backShiftOp f n = f (n + 1) := by
  have hshift_single : shiftOp (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
    ext m
    cases m with
    | zero => simp [lp.single_apply]
    | succ m =>
      rw [shiftOp_apply_succ]
      simp [lp.single_apply, Pi.single_apply]
  have h1 : ⟪backShiftOp f, lp.single 2 n (1 : ℂ)⟫_ℂ = star (backShiftOp f n) := by
    simp [lp.inner_single_right]
  have h2 : ⟪f, lp.single 2 (n + 1) (1 : ℂ)⟫_ℂ = star (f (n + 1)) := by
    simp [lp.inner_single_right]
  have h3 : star (backShiftOp f n) = star (f (n + 1)) := by
    rw [← h1, inner_backShiftOp_left, hshift_single, h2]
  exact star_injective h3

theorem backShiftOp_comp_shiftOp : backShiftOp.comp shiftOp = 1 := by
  ext f n
  simp

theorem backShiftOp_mul_shiftOp : backShiftOp * shiftOp = 1 :=
  backShiftOp_comp_shiftOp

@[simp]
theorem backShiftOp_shiftOp_apply (f : Ell2Nat) : backShiftOp (shiftOp f) = f := by
  ext n
  simp

theorem shiftOp_pow_apply (k : ℕ) (f : Ell2Nat) (n : ℕ) :
    (shiftOp ^ k) f n = if k ≤ n then f (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases n with
    | zero => simp
    | succ n =>
      simp only [shiftOp_apply_succ, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem backShiftOp_pow_apply (k : ℕ) (f : Ell2Nat) (n : ℕ) :
    (backShiftOp ^ k) f n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, backShiftOp_apply, ih]
    exact congrArg f (by omega)

/-! ## Banded half-line Toeplitz operators -/

@[simp]
theorem shiftPow_ofNat (k : ℕ) : shiftPow (k : ℤ) = shiftOp ^ k := by
  simp [shiftPow]

@[simp]
theorem shiftPow_neg_ofNat (k : ℕ) : shiftPow (-(k : ℤ)) = backShiftOp ^ k := by
  cases k with
  | zero => simp [shiftPow]
  | succ k =>
    have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    rw [shiftPow, ite_eq_right_iff.2 (fun h => absurd h hneg)]
    simp

theorem adjoint_shiftPow (k : ℤ) :
    ContinuousLinearMap.adjoint (shiftPow k) = shiftPow (-k) := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [shiftPow_ofNat, shiftPow_neg_ofNat]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      adjoint_shiftOp]
  · have hpos : 0 ≤ -k := by omega
    lift -k to ℕ using hpos with m hm
    have hk' : k = -(m : ℤ) := by omega
    rw [hk', shiftPow_neg_ofNat, shiftPow_ofNat]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      adjoint_backShiftOp]

/-- The adjoint Laurent symbol `a*(z) = ∑ₖ conj(a_{-k}) z^k`. -/
noncomputable def starLaurent (a : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (Finsupp.equivMapDomain (Equiv.neg ℤ) a).mapRange star (star_zero ℂ)

@[simp]
theorem starLaurent_apply (a : ℤ →₀ ℂ) (k : ℤ) :
    starLaurent a k = star (a (-k)) := by
  simp [starLaurent, Finsupp.equivMapDomain_apply]

theorem laurentBandBound_starLaurent {a : ℤ →₀ ℂ} {p q : ℕ}
    (ha : laurentBandBound a p q) : laurentBandBound (starLaurent a) q p := by
  intro k hk
  have hk' : -k ∈ a.support := by
    rw [Finsupp.mem_support_iff] at hk ⊢
    rw [starLaurent_apply] at hk
    intro h0
    exact hk (by rw [h0, star_zero])
  have h := ha (-k) hk'
  omega

theorem adjoint_toeplitzOp (a : ℤ →₀ ℂ) :
    ContinuousLinearMap.adjoint (toeplitzOp a) = toeplitzOp (starLaurent a) := by
  unfold toeplitzOp
  rw [Finsupp.sum, map_sum]
  have hsum :
      ∑ k ∈ a.support, ContinuousLinearMap.adjoint (a k • shiftPow k) =
        ∑ k ∈ a.support, star (a k) • shiftPow (-k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smulₛₗ, starRingEnd_apply, adjoint_shiftPow]
  rw [hsum]
  rw [Finsupp.sum]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk ⊢
    rw [starLaurent_apply, neg_neg]
    exact fun h0 => hk (by simpa using congrArg star h0)
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk ⊢
    rw [starLaurent_apply] at hk
    exact fun h0 => hk (by rw [h0, star_zero])
  · intro k _; exact neg_neg k
  · intro k _; exact neg_neg k
  · intro k _
    rw [starLaurent_apply, neg_neg]

theorem toeplitzOp_zero : toeplitzOp 0 = 0 := by
  simp [toeplitzOp]

theorem toeplitzOp_add (a b : ℤ →₀ ℂ) : toeplitzOp (a + b) = toeplitzOp a + toeplitzOp b := by
  unfold toeplitzOp
  rw [Finsupp.sum_add_index']
  · intro _; ext x; simp
  · intro _ _ _; ext x; simp [add_smul]

theorem toeplitzOp_single (k : ℤ) (c : ℂ) : toeplitzOp (Finsupp.single k c) = c • shiftPow k := by
  unfold toeplitzOp
  rw [Finsupp.sum_single_index]
  ext x; simp

theorem laurentOfPoly_apply (p : Polynomial ℂ) (k : ℤ) :
    laurentOfPoly p k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  rw [laurentOfPoly, Polynomial.sum, Finsupp.finsetSum_apply]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    by_cases hmem : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd hmem h
    · rw [Polynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ k := fun h => hmem (h ▸ hb)
      simp [hne]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (b : ℤ) ≠ k := by omega
    simp [hne]

theorem laurentBandBound_laurentOfPoly (p : Polynomial ℂ) :
    laurentBandBound (laurentOfPoly p) 0 p.natDegree := by
  intro k hk
  rw [Finsupp.mem_support_iff, laurentOfPoly_apply] at hk
  by_cases h : 0 ≤ k
  · simp only [h, ↓reduceIte] at hk
    have hle : k.toNat ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk
    omega
  · simp [h] at hk

theorem toeplitzOp_laurentOfPoly (p : Polynomial ℂ) :
    toeplitzOp (laurentOfPoly p) = toeplitzPolyOp p := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℤ →₀ ℂ),
      toeplitzOp (∑ n ∈ s, f n) = ∑ n ∈ s, toeplitzOp (f n) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [toeplitzOp_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toeplitzOp_add, ih]
  rw [laurentOfPoly, Polynomial.sum, hsum, toeplitzPolyOp, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [toeplitzOp_single, shiftPow_ofNat]
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-! ## The Szegő reproducing kernel and Hardy space evaluation -/

/-- The Szegő kernel `k_z(n) = (star z)^n` in `ℓ²(ℕ)` for `‖z‖ < 1`. -/
noncomputable def szegoKernel (z : ℂ) (hz : ‖z‖ < 1) : Ell2Nat :=
  ⟨fun n => (star z) ^ n, by
    have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hsum : Summable fun n : ℕ => (‖z‖ ^ 2) ^ n :=
      summable_geometric_of_lt_one (sq_nonneg _) hlt
    exact (memℓp_two_iff _).2 <| hsum.congr fun n => by
      rw [norm_pow, norm_star, ← pow_mul, mul_comm, pow_mul]⟩

@[simp]
theorem szegoKernel_apply (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    szegoKernel z hz n = (star z) ^ n := rfl

theorem szegoKernel_ne_zero (z : ℂ) (hz : ‖z‖ < 1) : szegoKernel z hz ≠ 0 := by
  intro h
  have h0 : szegoKernel z hz 0 = 0 := by rw [h]; rfl
  simp [szegoKernel] at h0

theorem norm_sq_szegoKernel (z : ℂ) (hz : ‖z‖ < 1) :
    ‖szegoKernel z hz‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by
  rw [norm_sq_eq_tsum]
  have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hcongr : (fun n : ℕ => ‖szegoKernel z hz n‖ ^ 2) = fun n : ℕ => (‖z‖ ^ 2) ^ n := by
    ext n
    simp only [szegoKernel_apply, norm_pow, norm_star]
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hcongr, tsum_geometric_of_lt_one (sq_nonneg _) hlt]

theorem norm_szegoKernel (z : ℂ) (hz : ‖z‖ < 1) :
    ‖szegoKernel z hz‖ = (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖szegoKernel z hz‖ ^ 2 = ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) ^ 2 := by
    rw [norm_sq_szegoKernel, inv_pow, Real.sq_sqrt hpos.le]
  have hrhs : 0 ≤ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (szegoKernel z hz), hrhs]

theorem backShiftOp_szegoKernel (z : ℂ) (hz : ‖z‖ < 1) :
    backShiftOp (szegoKernel z hz) = (star z) • szegoKernel z hz := by
  ext n
  simp [pow_succ']

/-- Hardy space evaluation `f(z) = ∑' n, f n * z ^ n`. -/
noncomputable def evalH2 (f : Ell2Nat) (z : ℂ) : ℂ :=
  ∑' n : ℕ, f n * z ^ n

theorem evalH2_eq_inner (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 f z = ⟪szegoKernel z hz, f⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  unfold evalH2
  refine tsum_congr fun n => ?_
  simp [szegoKernel_apply, mul_comm]

theorem summable_evalH2 (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => f n * z ^ n := by
  have hs := lp.summable_inner (𝕜 := ℂ) (szegoKernel z hz) f
  refine hs.congr fun n => ?_
  simp [szegoKernel_apply, mul_comm]

theorem norm_evalH2_le (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalH2 f z‖ ≤ ‖f‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [evalH2_eq_inner f hz, div_eq_inv_mul, ← norm_szegoKernel z hz]
  exact norm_inner_le_norm (szegoKernel z hz) f

theorem evalH2_add (f g : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 (f + g) z = evalH2 f z + evalH2 g z := by
  rw [evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, inner_add_right]

theorem evalH2_sub (f g : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 (f - g) z = evalH2 f z - evalH2 g z := by
  rw [evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, inner_sub_right]

theorem evalH2_smul (c : ℂ) (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 (c • f) z = c * evalH2 f z := by
  rw [evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, inner_smul_right]

@[simp]
theorem evalH2_e0 {z : ℂ} (hz : ‖z‖ < 1) : evalH2 e0 z = 1 := by
  rw [evalH2_eq_inner _ hz, inner_e0_right]
  simp [szegoKernel_apply]

theorem evalH2_shiftOp (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 (shiftOp f) z = z * evalH2 f z := by
  rw [evalH2_eq_inner _ hz, evalH2_eq_inner _ hz, ← inner_backShiftOp_left,
    backShiftOp_szegoKernel, inner_smul_left]
  simp

theorem evalH2_shiftOp_pow (k : ℕ) (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 ((shiftOp ^ k) f) z = z ^ k * evalH2 f z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, evalH2_shiftOp _ hz, ih, pow_succ', mul_assoc]

theorem evalH2_toeplitzPolyOp (p : Polynomial ℂ) (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1) :
    evalH2 (toeplitzPolyOp p f) z = p.eval z * evalH2 f z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : toeplitzPolyOp (p + q) f = toeplitzPolyOp p f + toeplitzPolyOp q f := by
      simp [toeplitzPolyOp, map_add, add_apply]
    rw [hadd, evalH2_add _ _ hz, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n c =>
    have hmon : toeplitzPolyOp (Polynomial.monomial n c) f = c • (shiftOp ^ n) f := by
      simp [toeplitzPolyOp, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        one_mul, smul_apply]
    rw [hmon, evalH2_smul _ _ hz, evalH2_shiftOp_pow _ _ hz, Polynomial.eval_monomial, mul_assoc]

/-! ## Spectrum of `shiftOp` and analytic polynomial Toeplitz operators -/

/-- The spectrum of the unilateral shift `S` on `ℓ²(ℕ)` is the closed unit disk. -/
theorem spectrum_shiftOp : spectrum ℂ shiftOp = Metric.closedBall (0 : ℂ) 1 := by
  apply Set.Subset.antisymm
  · intro z hz
    have h := spectrum.subset_closedBall_norm shiftOp hz
    rwa [norm_shiftOp] at h
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ shiftOp := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      intro hres
      have h1 := Resolvent.mul_resolvent_eq_one hres
      have hne : szegoKernel z hz ≠ 0 := szegoKernel_ne_zero z hz
      have hinner :
          ⟪szegoKernel z hz, ((algebraMap ℂ _ z - shiftOp) * resolvent shiftOp z) (szegoKernel z hz)⟫_ℂ =
            ⟪szegoKernel z hz, szegoKernel z hz⟫_ℂ := by
        rw [h1]; rfl
      have hzero :
          ⟪szegoKernel z hz, (algebraMap ℂ _ z - shiftOp) (resolvent shiftOp z (szegoKernel z hz))⟫_ℂ = 0 := by
        simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          inner_sub_right, inner_smul_right]
        rw [← inner_backShiftOp_left, backShiftOp_szegoKernel, inner_smul_left]
        simp
      rw [mul_apply_eq_comp, hzero] at hinner
      exact hne (inner_self_eq_zero.mp hinner.symm)
    have hcl : closure (Metric.ball (0 : ℂ) 1) ⊆ spectrum ℂ shiftOp :=
      closure_minimal hball (spectrum.isClosed shiftOp)
    rwa [closure_ball (0 : ℂ) one_ne_zero] at hcl

/-- Polynomial spectral mapping for analytic Toeplitz operators: `σ(p(S)) = p(closedBall 0 1)`. -/
theorem spectrum_toeplitzPolyOp (p : Polynomial ℂ) :
    spectrum ℂ (toeplitzPolyOp p) = (fun z => p.eval z) '' Metric.closedBall (0 : ℂ) 1 := by
  have hne : (spectrum ℂ shiftOp).Nonempty := by
    rw [spectrum_shiftOp]
    exact ⟨0, by simp⟩
  rw [toeplitzPolyOp, spectrum.map_polynomial_aeval_of_nonempty shiftOp p hne, spectrum_shiftOp]

/-- On the resolvent set of `p(S)`, the Hardy evaluation of `(p(S) - λI)⁻¹ e₀` at `‖z‖ < 1`
is `(p(z) - λ)⁻¹`. -/
theorem evalH2_neg_resolvent_e0 (p : Polynomial ℂ) {lam z : ℂ}
    (hlam : lam ∈ resolventSet ℂ (toeplitzPolyOp p)) (hz : ‖z‖ < 1) :
    evalH2 ((-resolvent (toeplitzPolyOp p) lam) e0) z = (p.eval z - lam)⁻¹ := by
  have hpz : p.eval z - lam ≠ 0 := by
    intro h0
    have hmem : lam ∈ spectrum ℂ (toeplitzPolyOp p) := by
      rw [spectrum_toeplitzPolyOp]
      refine ⟨z, ?_, sub_eq_zero.mp h0⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.le
    exact hmem hlam
  have hmul : (toeplitzPolyOp p - algebraMap ℂ _ lam) * (-resolvent (toeplitzPolyOp p) lam) = 1 := by
    have h := Resolvent.mul_resolvent_eq_one hlam
    calc
      (toeplitzPolyOp p - algebraMap ℂ _ lam) * (-resolvent (toeplitzPolyOp p) lam)
          = (-(algebraMap ℂ _ lam - toeplitzPolyOp p)) * (-resolvent (toeplitzPolyOp p) lam) := by
              rw [neg_sub]
      _ = (algebraMap ℂ _ lam - toeplitzPolyOp p) * resolvent (toeplitzPolyOp p) lam := by
              ext x n
              simp [mul_apply_eq_comp, sub_eq_add_neg, add_comm]
      _ = 1 := h
  have happ :
      (toeplitzPolyOp p - algebraMap ℂ _ lam) ((-resolvent (toeplitzPolyOp p) lam) e0) = e0 := by
    have := congrArg (fun T : Ell2Nat →L[ℂ] Ell2Nat => T e0) hmul
    simpa [mul_apply_eq_comp] using this
  have hev := congrArg (fun f => evalH2 f z) happ
  simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    evalH2_e0 hz] at hev
  rw [evalH2_sub _ _ hz, evalH2_toeplitzPolyOp _ _ hz, evalH2_smul _ _ hz, ← sub_mul] at hev
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hev)

/-! ## Transfer operator, spectral value sets, and rank-one projections -/

section HilbertGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_transferOp (A B C : H →L[ℂ] H) (lam : ℂ) :
    ‖transferOp A B C lam‖ = ‖C.comp ((resolvent A lam).comp B)‖ := by
  have h : transferOp A B C lam = -(C.comp ((resolvent A lam).comp B)) := by
    ext x
    simp [transferOp]
  rw [h, norm_neg]

@[simp]
theorem rankOneOp_apply (u : H) (L : H →L[ℂ] ℂ) (f : H) :
    rankOneOp u L f = L f • u := rfl

theorem isCompactOperator_rankOneOp (u : H) (L : H →L[ℂ] ℂ) :
    IsCompactOperator (rankOneOp u L) := by
  have hL : IsCompactOperator (L : H → ℂ) :=
    (isCompactOperator_id (E := ℂ)).comp_clm L
  have hcomp : (rankOneOp u L : H → H) =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight u) ∘ (L : H → ℂ) := by
    ext f
    simp [rankOneOp]
  rw [hcomp]
  exact hL.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight u)

theorem norm_rankOneOp (u : H) (L : H →L[ℂ] ℂ) :
    ‖rankOneOp u L‖ = ‖L‖ * ‖u‖ := by
  simp [rankOneOp, mul_comm]

section CompleteHilbert

variable [CompleteSpace H]

theorem projOnVec_apply (v f : H) :
    projOnVec v f = ((‖v‖ ^ 2 : ℂ)⁻¹ * ⟪v, f⟫_ℂ) • v := rfl

theorem isCompactOperator_projOnVec (v : H) : IsCompactOperator (projOnVec v) :=
  isCompactOperator_rankOneOp _ _

theorem projOnVec_comp_self (v : H) : (projOnVec v).comp (projOnVec v) = projOnVec v := by
  by_cases hv : v = 0
  · subst hv; ext f; simp [projOnVec]
  · have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    ext f
    simp only [ContinuousLinearMap.comp_apply, projOnVec_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
    congr 1
    field_simp [hnv]

theorem adjoint_projOnVec (v : H) : ContinuousLinearMap.adjoint (projOnVec v) = projOnVec v := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [projOnVec_apply, inner_smul_left, inner_smul_right, map_mul, map_inv₀, map_pow,
    Complex.conj_ofReal]
  rw [← inner_conj_symm x v]
  ring

theorem projOnVec_eq_starProjection (v : H) :
    projOnVec v = (Submodule.span ℂ ({v} : Set H)).starProjection := by
  have : (Submodule.span ℂ ({v} : Set H)).HasOrthogonalProjection := inferInstance
  ext x
  by_cases hv : v = 0
  · subst hv
    have hsp : Submodule.span ℂ ({(0 : H)} : Set H) = ⊥ := Submodule.span_singleton_eq_bot.2 rfl
    simp [projOnVec, hsp]
  · have hmem : projOnVec v x ∈ Submodule.span ℂ ({v} : Set H) := by
      rw [projOnVec_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have horth : x - projOnVec v x ∈ (Submodule.span ℂ ({v} : Set H))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
      simp only [projOnVec_apply, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      field_simp [hnv]
      ring
    have hproj := Submodule.starProjection_eq_self_iff.2 hmem
    have hzero :=
      (Submodule.starProjection_apply_eq_zero_iff (K := Submodule.span ℂ ({v} : Set H))).2 horth
    have hsub : (Submodule.span ℂ ({v} : Set H)).starProjection x -
        (Submodule.span ℂ ({v} : Set H)).starProjection (projOnVec v x) = 0 := by
      rw [← map_sub, hzero]
    rw [hproj] at hsub
    exact (sub_eq_zero.1 hsub).symm

end CompleteHilbert

end HilbertGeneral

@[simp]
theorem projE0_apply (f : Ell2Nat) : projE0 f = f 0 • e0 := by
  simp [projE0, projOnVec_apply, norm_e0, inner_e0_left]

theorem isCompactOperator_projE0 : IsCompactOperator projE0 :=
  isCompactOperator_projOnVec e0

end ToeplitzSpectralValueJumps

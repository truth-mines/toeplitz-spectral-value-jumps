# Sharp Bandwidth Threshold and Hole Selection for Toeplitz Spectral Value Jumps

A standalone Lean 4 (`v4.35.0`) formalization over Mathlib refuting Böttcher and Grudsky's Conjecture 2.3 (*Linear Algebra Appl.* 351–352, 2002, p. 102), proving that the sharp Laurent band span threshold for half-line banded Toeplitz operators on $\ell^2(\mathbb{N})$ is $p + q = 3$, and establishing an exact single-hole selection criterion for all analytic polynomial Toeplitz operators $a(S)$.

## Main Results

Let $\ell^2(\mathbb{N})$ (`Ell2Nat := lp (fun _ : ℕ => ℂ) 2`) be identified with the Hardy space $H^2(\mathbb{D})$, let $S$ (`shiftOp`) be the unilateral shift with Hilbert adjoint $S^\dagger$ (`backShiftOp`), and let $e_0$ (`e0`) be the first standard basis vector. For a Laurent polynomial symbol $a : \mathbb{Z} \to_0 \mathbb{C}$, write $T(a) = \sum_k a_k S^{(k)}$ (`toeplitzOp a`), and for an analytic polynomial $p \in \mathbb{C}[z]$, write $p(S)$ (`toeplitzPolyOp p`).

Given bounded operators $A, B, C$ on a complex Hilbert space $H$, define the transfer operator $C(A - \lambda I)^{-1}B$ (`transferOp A B C lam`) and the open- and closed-ball structured spectral value sets
$$
U_<(\varepsilon) = \bigcup_{\|\Delta\| < \varepsilon} \sigma(A + B\Delta C), \qquad
U_\le(\varepsilon) = \bigcup_{\|\Delta\| \le \varepsilon} \sigma(A + B\Delta C).
$$
The triple $(A, B, C)$ satisfies Böttcher–Grudsky Conjecture 2.3 (`SatisfiesBGConjecture23 A B C`) if on every connected component $\Omega$ of $(\sigma(A))^c$, constancy of $\lambda \mapsto \|C(A - \lambda I)^{-1}B\|$ on any nonempty open disk in $\Omega$ forces $C(A - \lambda I)^{-1}B \equiv 0$ on $\Omega$.

### 1. Compatibility and Connected-Resolvent Criterion

- **`ToeplitzSpectralValueJumps.toeplitzOp_laurentOfPoly`**: For every $p \in \mathbb{C}[z]$, $T(\operatorname{laurentOfPoly} p) = p(S)$.
- **`ToeplitzSpectralValueJumps.spectrum_toeplitzPolyOp`**: Polynomial spectral mapping for analytic Toeplitz operators: $\sigma(p(S)) = p(\overline{\mathbb{D}})$.
- **`ToeplitzSpectralValueJumps.satisfiesBGConjecture23_of_isConnected_resolventSet`**: Böttcher–Grudsky Theorem 2.1 on any complete complex Hilbert space: if $(\sigma(A))^c$ is connected and at least one of $B, C$ is compact, then $(A, B, C)$ satisfies Conjecture 2.3.

### 2. Counterexample to Böttcher–Grudsky Conjecture 2.3 and Exact Spectral Value Jump

Consider the cubic polynomial symbol
$$
a(z) = \left(z + \frac{11}{10}\right)^3 + \frac{1}{16}\left(z + \frac{11}{10}\right)
$$
(`cubicPoly`), whose spectrum $K = \sigma(a(S)) = a(\overline{\mathbb{D}})$ (`cubicSpec`) contains the Jordan loop $J = a([-17/20 - i/2, -17/20 + i/2])$ enclosing the bounded interior $D_J$ (`loopInterior`) around $0$, with $\operatorname{dist}(0, K) \ge 1/1000$.

- **`ToeplitzSpectralValueJumps.cubic_bgConjecture23_counterexample`**: The Laurent symbol `laurentOfPoly cubicPoly` has support in $[0, 3]$, and there exists a bounded linear functional $L : \ell^2(\mathbb{N}) \to_L \mathbb{C}$ such that the rank-one compact channels $B = P_{e_0}$ and $C f = L(f)\,e_0$ satisfy:
  - $C(a(S) - \lambda I)^{-1}B = \mathbf{1}_{D_J}(\lambda)\,P_{e_0}$ for all $\lambda \in K^c$, refuting `SatisfiesBGConjecture23 (toeplitzPolyOp cubicPoly) B C`;
  - Exact transition table for both ball conventions:
    - $0 < \varepsilon < 1$: $U_<(\varepsilon) = U_\le(\varepsilon) = K$;
    - $\varepsilon = 1$: $U_<(1) = K$, $U_\le(1) = K \cup D_J$;
    - $\varepsilon > 1$: $U_<(\varepsilon) = U_\le(\varepsilon) = K \cup D_J$;
  - Both $K$ and $K \cup D_J$ are compact, and $\operatorname{dist}_H(K, K \cup D_J) \ge 1/1000$.
- **`ToeplitzSpectralValueJumps.cubic_orthogonalProjection_counterexample`**: Orthogonal-projection realization: there exists a nonzero vector $v \perp e_0$ such that the rank-one orthogonal projections $B = P_{e_0}$ and $C = P_v$ are compact, satisfy $\|C(a(S) - \lambda I)^{-1}B\| = \mathbf{1}_{D_J}(\lambda) / \|v\|$ on $K^c$, violate Conjecture 2.3, and exhibit the exact jump from $K$ to $K \cup D_J$ at threshold $\varepsilon = \|v\|$.

### 3. Sharp Laurent Band Span Threshold $p + q = 3$

- **`ToeplitzSpectralValueJumps.isConnected_resolventSet_of_bandSpan_le_two`**: Every half-line banded Toeplitz operator $T(a)$ with Laurent support in $[-p, q]$ and band span $p + q \le 2$ (covering all constant, linear, analytic/coanalytic quadratic, and tridiagonal $p = q = 1$ symbols) has connected resolvent set $(\sigma(T(a)))^c$.
- **`ToeplitzSpectralValueJumps.satisfiesBGConjecture23_of_bandSpan_le_two`**: Every half-line banded Toeplitz operator $T(a)$ with band span $p + q \le 2$ satisfies Böttcher–Grudsky Conjecture 2.3 for all bounded channels $(B, C)$ with at least one compact member.
- **`ToeplitzSpectralValueJumps.three_le_bandSpan_cubicPoly`**: No Laurent window $[-p, q]$ of band span $p + q \le 2$ contains `laurentOfPoly cubicPoly`, certifying sharpness of the threshold $p + q = 3$.

### 4. Exact Hole-Selection Criterion for Analytic Polynomial Toeplitz Operators

- **`ToeplitzSpectralValueJumps.exists_rankOne_compact_hole_selector`**: For every $a \in \mathbb{C}[z]$ and every bounded connected component $G$ of $(\sigma(a(S)))^c$, there exist rank-one compact channels $B = P_{e_0}$ and $C f = L(f)\,e_0$ such that $C(a(S) - \lambda I)^{-1}B = \mathbf{1}_G(\lambda)\,P_{e_0}$ for all $\lambda \in (\sigma(a(S)))^c$.
- **`ToeplitzSpectralValueJumps.exists_compact_counterexample_iff_not_isConnected_resolventSet`**: For every $a \in \mathbb{C}[z]$, there exist bounded channels $(B, C)$ with at least one compact member violating Böttcher–Grudsky Conjecture 2.3 for $a(S)$ if and only if $(\sigma(a(S)))^c$ is disconnected.

## Proof Architecture

| Module | Role |
|---|---|
| `Challenge.lean` | Self-contained Comparator specification (Mathlib imports only, 10 `sorry` theorem stubs, `0` `_private` constants) |
| `ToeplitzSpectralValueJumps/ChallengeDefs.lean` | Byte-identical mirror of imports and definitions from `Challenge.lean` |
| `ToeplitzSpectralValueJumps/Resolvent.lean` | Analyticity and norm-decay lemmas for Hilbert-space resolvents and transfer operators, plus Böttcher–Grudsky Theorem 2.1 (`satisfiesBGConjecture23_of_isConnected_resolventSet`) |
| `ToeplitzSpectralValueJumps/Defs.lean` | Shift/adjoint identities, Szegő kernel and Hardy-space evaluation `evalH2`, polynomial spectral mapping `spectrum_toeplitzPolyOp`, and `toeplitzOp_laurentOfPoly` |
| `ToeplitzSpectralValueJumps/CubicLoop.lean` | Geometry and winding-number computation of the cubic Jordan loop $J$, separation of $D_J$ from $K$, and $\operatorname{dist}(0, K) \ge 1/1000$ |
| `ToeplitzSpectralValueJumps/CubicCounterexample.lean` | Contour-integral functional $L(f) = \frac{1}{2\pi i}\int_\gamma f(z)a'(z)\,dz$, rank-one transfer identity, exact open/closed spectral value set tables, Hausdorff jump bound, and orthogonal-projection realization via Riesz representation |
| `ToeplitzSpectralValueJumps/ConnectedResolvent.lean` | Connectedness of $(\sigma(T(a)))^c$ for all Laurent symbols of band span $p + q \le 2$ (analytic/coanalytic degree $\le 2$ and tridiagonal $p = q = 1$ via filled ellipse / segment characterization) |
| `ToeplitzSpectralValueJumps/HoleSelection.lean` | Piecewise-analytic boundary decomposition of $\partial G$ for any bounded hole $G$ of $\mathbb{C} \setminus a(\overline{\mathbb{D}})$, Cauchy boundary integral and $H^2$ continuity estimate, complex Hahn–Banach extension, and the exact iff criterion |
| `ToeplitzSpectralValueJumps/Main.lean` | Bundled flagship theorems matching the existential statements in `Challenge.lean` and band-span sharpness `three_le_bandSpan_cubicPoly` |
| `ToeplitzSpectralValueJumps.lean` / `Solution.lean` | Library root and Comparator solution entry point |

## Scope and Modeling Notes

- **Resolvent sign convention**: Mathlib defines `resolvent A lam` as $(\lambda I - A)^{-1} = -(A - \lambda I)^{-1}$, so `transferOp A B C lam := C.comp ((-resolvent A lam).comp B)` matches $C(A - \lambda I)^{-1}B$ directly.
- **Open and closed perturbation balls**: Both $U_<(\varepsilon)$ (`spectralValueSetOpen`) and $U_\le(\varepsilon)$ (`spectralValueSetClosed`) are formalized, matching §2 and Appendix A of Böttcher–Grudsky (2002).
- **General non-analytic Laurent symbols**: The positive band-span theorems (`isConnected_resolventSet_of_bandSpan_le_two`, `satisfiesBGConjecture23_of_bandSpan_le_two`) hold for all banded half-line Laurent symbols $a : \mathbb{Z} \to_0 \mathbb{C}$ with $p + q \le 2$, including non-analytic tridiagonal symbols ($p = q = 1$). The single-hole selection and iff characterization theorems are proved for all analytic polynomial symbols $a \in \mathbb{C}[z]$; general non-analytic Laurent symbols of band span $p + q \ge 3$ are outside the scope of the hole-selection iff theorem.
- **Axioms**: Every theorem in `Solution.lean` uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Building and Verification

```bash
lake build Challenge Solution
```

To verify axioms locally:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms ToeplitzSpectralValueJumps.cubic_bgConjecture23_counterexample
#print axioms ToeplitzSpectralValueJumps.cubic_orthogonalProjection_counterexample
#print axioms ToeplitzSpectralValueJumps.satisfiesBGConjecture23_of_bandSpan_le_two
#print axioms ToeplitzSpectralValueJumps.three_le_bandSpan_cubicPoly
#print axioms ToeplitzSpectralValueJumps.exists_rankOne_compact_hole_selector
#print axioms ToeplitzSpectralValueJumps.exists_compact_counterexample_iff_not_isConnected_resolventSet
EOF
```

## References

- A. Böttcher and S. M. Grudsky, *Can spectral value sets of Toeplitz band matrices jump?*, Linear Algebra and its Applications **351–352** (2002), 99–116, doi:[10.1016/S0024-3795(01)00444-X](https://doi.org/10.1016/S0024-3795(01)00444-X).
- A. Böttcher and S. M. Grudsky, *Spectral Properties of Banded Toeplitz Matrices*, SIAM (2005), Chapter 14 (*Impurities*), doi:[10.1137/1.9780898717853](https://doi.org/10.1137/1.9780898717853).
- R. Brits, *Perturbation and spectral discontinuity in Banach algebras*, Studia Mathematica **203**(3) (2011), 253–263, doi:[10.4064/sm203-3-3](https://doi.org/10.4064/sm203-3-3).
- M. Hansmann, *Prescribed spectral configurations under rank-one perturbations*, [arXiv:2610.33630](https://arxiv.org/abs/2610.33630) (2026).
- D. Hinrichsen and B. Kelb, *Spectral value sets: a graphical tool for robustness analysis*, Systems & Control Letters **21**(2) (1993), 127–136, doi:[10.1016/0167-6911(93)90115-M](https://doi.org/10.1016/0167-6911(93)90115-M).
- E. Gallestey, D. Hinrichsen, and A. J. Pritchard, *Spectral value sets of closed linear operators*, Proceedings of the Royal Society of London. Series A **456**(1998) (2000), 1397–1418, doi:[10.1098/rspa.2000.0568](https://doi.org/10.1098/rspa.2000.0568).

## License

MIT — see [`LICENSE`](LICENSE).

# Erdős Problem 12 — Baier's Pairwise-Coprime $O(N^{2/3}/\log N)$ Upper Bound in Lean 4

## 1. Mathematical Statement

This repository provides a complete, self-contained Lean 4 formalization of a known variant of Erdős Problem 12 (`Erdos12.erdos_12.variants.baier` from `google-deepmind/formal-conjectures`), originally proved by Stephan Baier (2004): if an infinite set $A \subseteq \mathbb{N}$ of pairwise coprime integers has no distinct elements $a, b, c \in A$ with $a \mid (b + c)$ and $b, c > a$, then

$$|A \cap \{1, \dots, N\}| \le C \cdot \frac{N^{2/3}}{\log N}$$

holds for an absolute constant $C > 0$ (explicitly $C = 600$ in this formalization) and infinitely many $N \in \mathbb{N}$.

```lean
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b →
  a < c → b = c

theorem erdos_12.variants.baier (A : Set ℕ) (hA : IsGood A) (hA' : A.Pairwise Nat.Coprime) :
    ∃ C > (0 : ℝ),
      {N : ℕ | (A ∩ Icc 1 N).ncard ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ).log}.Infinite
```

## 2. Background and Significance

Erdős and Sárközy (1970) introduced the family of infinite sets $A \subseteq \mathbb{N}$ (sometimes called $P$-sets) with no distinct $a, b, c \in A$ satisfying $a \mid (b + c)$ and $b, c > a$. They proved that every such set has asymptotic density $0$, while showing that $|A \cap \{1, \dots, N\}|$ can exceed $N/f(N)$ infinitely often for any $f(N) \to \infty$ if pairwise coprimality is not assumed. Under the additional hypothesis that $A$ consists of pairwise coprime integers, Schoen (2001) proved $|A \cap \{1, \dots, N\}| \ll N^{2/3}$ for infinitely many $N$ using the analytic large sieve on single moduli $a \in A$. Baier (2004) sharpened this to $|A \cap \{1, \dots, N\}| \ll N^{2/3}/\log N$ by passing to squarefree products of pairwise coprime moduli via Montgomery's arithmetic large sieve.

## 3. Scope and Limitations

- This formalization proves `Erdos12.erdos_12.variants.baier` with an explicit constant $C = 600$, rather than Baier's sharper constant $3 + \varepsilon$.
- It does not resolve the open reciprocal-sum conjecture (`Erdos12.erdos_12.parts.iii`) or improve the exponent $2/3$.
- Review status is `agent-reviewed`; no independent human peer review of the Lean proof is claimed.

## 4. Proof Overview

The formal proof in `Solution.lean` is completely self-contained and avoids abstract arithmetical-semigroup mean-value theorems (such as Halász/Wirsing-type results) in favor of an elementary, fully explicit composite large sieve and dyadic combinatorial counting argument:

1. **Gallagher's 1D Sobolev Large Sieve (`gallagher_point_bound`, `parseval_unit_interval`, `large_sieve_inequality`)**: Centering the exponential sum at integer shift $M = \lfloor N/2 \rfloor$ preserves $1$-periodicity. Applying the Fundamental Theorem of Calculus, pointwise AM-GM with $\lambda = 2\pi N$, disjoint interval summation, and unit-interval Parseval yields $\sum_{x \in \mathrm{pts}} |S(x)|^2 \le (\delta^{-1} + 4\pi N)|S|$ for any $\delta$-well-spaced finite set $\mathrm{pts} \subset [0, 1)$.
2. **Modular residue avoidance (`good_coprime_residues_le_half`)**: For any $a \in A$ with $a \ge 2$ and $S \subseteq A \cap (a, \infty)$, pairwise coprimality excludes $0 \bmod a$ and `IsGood A` excludes simultaneous opposite residue classes $\{h, a - h\}$, leaving at most $\lfloor a/2 \rfloor$ occupied residue classes modulo $a$.
3. **Inductive composite-modulus harmonic energy (`discrete_parseval_mod_weighted`, `nonzero_harmonics_ge_sq_weighted`, `primResidues_harmonics_ge_sq`)**: For any finite subset $T \subseteq A \cap [2, Q]$, let $q(T) = \prod_{a \in T} a$ and let `primResidues T` be the residues $r \in [0, q(T))$ not divisible by any $a \in T$. By induction on $T$, combining the CRT injection $(r_1, r_2) \mapsto (r_1 a + r_2 q') \bmod (a q')$ with weighted discrete Parseval and Cauchy–Schwarz modulo $a$ gives $\sum_{r \in \mathrm{primResidues}(T)} |S(r / q(T))|^2 \ge |S|^2$.
4. **Composite Farey separation (`composite_farey_sep`, `composite_coprime_sieve_bound`)**: For any family $\mathcal{F}$ of nonempty subsets $T \subseteq A \cap [2, Q]$ with $\prod_{a \in T} a \le Q$, the fractions $r/q(T)$ ($T \in \mathcal{F}$, $r \in \mathrm{primResidues}(T)$) are pairwise distinct and $1/Q^2$-separated modulo $1$. Combining with Gallagher's large sieve yields $|\mathcal{F}| \cdot |S|^2 \le (Q^2 + 4\pi N)|S|$.
5. **Elementary dyadic combinatorial lower bound & contradiction (`factorial_le_two_mul_half_pow`, `harmonic_dyadic_block_ge`, `powersetCard_weight_sum_ge`, `erdos_12.variants.baier`)**: Assuming $|A \cap [1, X]| > 600 X^{2/3}/\log X$ for all $X \ge B$, set $j_0 = B$, $m = 2^{j_0} + 100$, $K = (j_0 + 1) 2^m$, $Z = 2^K$, $Q = 2^{2mK}$, and $N = Q^2$. Dyadic summation by parts on $U = A \cap (2^{j_0}, Z]$ gives $\sum_{a \in U} a^{-2/3} \ge 100m - 2^{j_0}$. Counting $(m+1)$-element subsets $T = s \cup \{b\}$ with $s \in \binom{U}{m}$ and $b \in A \cap (Z, \lfloor Q/\prod s \rfloor]$ via `distinctLists` and $m! \le 2(m/2)^m$ produces $|\mathcal{F}| \ge 50 \cdot 100^m Q^{2/3}/\log Q$, while $|S| = |A \cap (Q, Q^2]| \ge 200 Q^{4/3}/\log Q$. The composite large sieve then forces $10000 \cdot 100^m \le 14 (\log Q)^2 \le 56 m^4 \cdot 4^m$, i.e. $25^m \le m^4$, contradicting $m \ge 100$.

## 5. Formalization Contributions

- Self-contained Lean 4 formalization of the **composite pairwise-coprime Montgomery large sieve** (`discrete_parseval_mod_weighted`, `primResidues_harmonics_ge_sq`, `composite_farey_sep`, `composite_coprime_sieve_bound`) directly extending the Gallagher large sieve framework from `dumbjack/erdos-12-schoen-lean`.
- Elementary, zero-`log log` dyadic combinatorial lower bound for $(m+1)$-fold squarefree products in $A$ using recursive `distinctLists` and Bernoulli's inequality for $m! \le 2(m/2)^m$.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; depends solely on `[propext, Classical.choice, Quot.sound]`.

## 6. Relationship to Prior Work

- Formalizes the theorem of Stephan Baier (2004), *A note on P-sets*, *INTEGERS* **4** (2004), #A13, with explicit constant $C = 600$ instead of $3 + \varepsilon$.
- Directly extends [`dumbjack/erdos-12-schoen-lean`](https://github.com/dumbjack/erdos-12-schoen-lean) (`Erdos12.erdos_12.variants.schoen`, Schoen's $O(N^{2/3})$ bound) by upgrading single-modulus pairwise-coprime large sieve energy to arbitrary squarefree products of pairwise coprime moduli.

## 7. Upstream Alignment

- **Upstream repository**: `google-deepmind/formal-conjectures`
- **Upstream file**: [`FormalConjectures/ErdosProblems/12.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/12.lean)
- **Pinned commit**: `53841f2d323f80ce0df7791e2462271084acc89e`
- **Target declaration**: `Erdos12.erdos_12.variants.baier`
- **Alignment status**: `EXACT` — `Challenge.lean` reproduces `Erdos12.IsGood` and `Erdos12.erdos_12.variants.baier` verbatim from upstream.

## 8. Verification

- **Local build**: `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution.lean`.
- **Axiom check**: `#print axioms Erdos12.erdos_12.variants.baier` reports `[propext, Classical.choice, Quot.sound]`.
- **Comparator configuration**: `comparator.json` configures `Challenge` vs `Solution` for `Erdos12.erdos_12.variants.baier` with `definition_names: []` and the 3 standard axioms.
- **Official Palomar Preflight**: Pending official GitHub Actions workflow run after push.

## 9. Reproduction

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
lake build Challenge Solution
lake env lean --stdin << 'EOF'
import Solution
#print axioms Erdos12.erdos_12.variants.baier
EOF
```

## 10. Authorship and AI Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) / `dumbjack`
- **AI Assistance**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

1. S. Baier, *A note on P-sets*, INTEGERS: Electronic Journal of Combinatorial Number Theory **4** (2004), #A13, 6 pp. (`https://math.colgate.edu/~integers/e13/e13.pdf`).
2. T. Schoen, *On a problem of Erdős and Sárközy*, Journal of Combinatorial Theory, Series A **94** (2001), no. 1, 191–195. DOI: `10.1006/jcta.2000.3142`.
3. P. Erdős and A. Sárközy, *On the divisibility properties of sequences of integers*, Proc. London Math. Soc. (3) **21** (1970), 97–101.
4. P. X. Gallagher, *The large sieve*, Mathematika **14** (1967), 14–20.
5. `google-deepmind/formal-conjectures`, [`FormalConjectures/ErdosProblems/12.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/12.lean).

Licensed under the Apache License, Version 2.0. See `LICENSE` for details.

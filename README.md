# Kourovka Notebook Problem 19.25: Counterexample to Simplicity from Order and Totient Sum

Standalone Lean 4 / Mathlib formalization of `Kourovka.«19.25».kourovka_19_25` from `FormalConjectures/Kourovka/19_25.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `eef6dee9d889a551dba1d506a43599ff56dd5291`).

## Statement

Let $G$ and $H$ be finite groups of the same order with $\sum_{g \in G} \varphi(|g|) = \sum_{h \in H} \varphi(|h|)$, where $\varphi$ is Euler's totient function. If $G$ is simple, must $H$ be simple?

The answer is negative (W. van Doorn, E. Judin, P. Monticone, D. Morrison, *On Some Problems from the Kourovka Notebook*, [arXiv:2607.17477v1](https://arxiv.org/abs/2607.17477v1), Theorem 4.1; original question by B. Curtin and G. R. Pourgholi, *The Kourovka Notebook* Problem 19.25, [arXiv:1401.0300v40](https://arxiv.org/abs/1401.0300v40)).

## Proof Overview (`Solution.lean`)

The proof constructs the explicit counterexample pair $(G, H)$ directly in Lean 4 (1,716 lines, zero `sorry`, standard axioms only):

1. **Finite field $\mathbb{F}_9$ and hermitian unitary group $G = \mathrm{SU}(3, 3) = \operatorname{PSU}(3, 3)$**:
   - Explicit field arithmetic on $\mathbb{F}_9 = \mathbb{F}_3[i]/(i^2 + 1)$ with Frobenius involution $\sigma(a + bi) = a - bi$ and hermitian form $J = \mathrm{antidiag}(1, 1, 1)$.
   - Concrete subgroup `SU33` of $3 \times 3$ matrices over $\mathbb{F}_9$ satisfying $M^* J M = J$ and $\det(M) = 1$.
   - Exact cardinality $|\mathrm{SU}(3,3)| = 6048$ proved via the transitive action on the $28$ isotropic lines and exact stabilizer cardinality $216$.
2. **Complete conjugacy class decomposition of $\mathrm{SU}(3, 3)$**:
   - $14$ explicit class representatives $g_0, \dots, g_{13}$ separated by conjugation invariants (order, trace, and $(M-I)^2 = 0$).
   - Exact centralizer cardinalities via direct algebraic characterization, yielding class sizes `1, 63, 672, 56, 378, 63, 63, 504, 864, 864, 756, 756, 504, 504` summing to $6048$ and element orders `1, 2, 3, 3, 4, 4, 4, 6, 7, 7, 8, 8, 12, 12`.
   - Exact Euler totient sum $\sum_{g \in \mathrm{SU}(3,3)} \varphi(|g|) = 23984$.
3. **Simplicity of $\mathrm{SU}(3, 3)$ (`SU33_isSimple`)**:
   - Any normal subgroup $N \trianglelefteq \mathrm{SU}(3,3)$ is a union of conjugacy classes containing the identity class `{1}`, so $|N|$ is a subset sum of the $14$ class sizes dividing $6048$. Exhaustive check over the $2^{13}$ subsets shows only $|N| = 1$ and $|N| = 6048$ divide $6048$.
4. **Non-simple counterexample group $H = C_6 \times S_4 \times \mathrm{AGL}(1, 7)$ (`HGroup`)**:
   - Constructed as `Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × AGL1_7` with $|H| = 6 \times 24 \times 42 = 6048$.
   - Non-simplicity proved via the proper nontrivial normal kernel of the first projection onto `Multiplicative (ZMod 6)`.
   - Exact element-order distributions of $C_6$, $S_4$, and $\mathrm{AGL}(1, 7)$ yield $\sum_{h \in H} \varphi(|h|) = 23984$.

## Repository Structure

| File | Description |
| --- | --- |
| `Challenge.lean` | Verbatim target theorem signature (`sorry` body) |
| `Solution.lean` | Complete Lean 4 proof (0 `sorry`, standard axioms only) |
| `comparator.json` | Palomar Comparator configuration (`propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | Palomar v0.4 metadata |
| `lakefile.toml` | Standalone Lake package configuration |

## Verification

```bash
lake build Challenge Solution
lake comparator
```

Verified on Lean `v4.37.0-rc1` (`mathlib` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`) with zero `sorry`, standard axioms (`[propext, Classical.choice, Quot.sound]`), and 3-kernel `lake comparator` acceptance (`Lean default`, `nanoda_bin`, `con-ron` verifying 12,369 declarations).

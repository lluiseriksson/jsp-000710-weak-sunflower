# JSP-000710 · Erdős Problem #857: Erdős–Szemerédi Weak Sunflower Conjecture

Clean-room Lean 4 (`v4.31.0`, official `mathlib` `v4.31.0` only) formalization of the complete resolution of the **Erdős–Szemerédi weak sunflower conjecture** (Erdős Problem #857 / `JSP-000710`, posed in 1970, 56 years open) for every $k \ge 3$, following **Matija Bucić, Fankang He, and Hyunwoo Lee** (*Proof of the Erdős–Szemerédi sunflower conjecture*, [arXiv:2610.26686](https://arxiv.org/abs/2610.26686), October 2026).

## Main Results Verified in Lean 4

1. **`WeakSunflower.erdos_857`** (`Sunflower/Transfer.lean`) — exact statement matching `Erdos857.erdos_857` in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/857.lean`):
   ```lean
   theorem erdos_857 :
       ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
         ∀ᶠ n : ℕ in atTop, (m n k : ℝ) ≤ (2 - c) ^ n
   ```
   where `IsSunflowerWithKernel`, `IsSunflower`, and `m n k` in `Sunflower/Defs.lean` are definitionally identical to `FormalConjectures`.
2. **`WeakSunflower.erdos_szemeredi_weak_sunflower`** (Theorem 1 of [BHL26]): For all $k \ge 3$ and $n \in \mathbb{N}$, any $k$-sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$ satisfies
   $$|\mathcal{F}| \le 3 \left(2 - \frac{1}{16 k^3}\right)^n.$$
3. **`WeakSunflower.vector_sunflower_bound`** (Theorem 2 of [BHL26]): For all $k \ge 3$, $D \ge 1$, and $n \in \mathbb{N}$, any $k$-sunflower-free subset $V \subseteq [D]^n$ satisfies
   $$|V| \le \left((2k)^{2/(k-1)} D^{1 - 1/(k-1)}\right)^n.$$

## Module Architecture

| File | Mathematical Content |
| --- | --- |
| `Sunflower/Defs.lean` | `IsSunflowerWithKernel`, `IsSunflower`, `m`, `IsFinsetSunflower`, `IsVectorSunflower`, `IsKDiagonal`, `IsSunflowerTester` |
| `Sunflower/DimArg.lean` | Lemma 1 (`dim_argument`, rank-nullity orthogonality over $\mathbb{Q}$) and Lemma 2 (`sunflower_dim_bound`) |
| `Sunflower/Interpolation.lean` | Lemma 3 (`localQ`, `localQ_ne_zero_iff`, `localQ_decomp`) via successive Lagrange interpolation over rainbow prefixes |
| `Sunflower/VectorBound.lean` | Lemma 4 (`vector_sunflower_degree_counting`) via multivariate Lagrange expansion + pigeonhole, and Theorem 2 (`vector_sunflower_bound`) via an elementary exponential Markov / binomial-theorem bound |
| `Sunflower/Transfer.lean` | Proposition 3 (`transfer_vector_to_set`) via pure finite double counting over `Equiv.Perm (Fin N)`, Theorem 1 (`erdos_szemeredi_weak_sunflower`), and `erdos_857` |
| `Sunflower.lean` | Root library export |
| `Sunflower/Audit.lean` | Kernel `#print axioms` audit for all 9 headline theorems |

## Verification & Axiom Audit

Built with Lean `v4.31.0` and official `mathlib` `v4.31.0` (0 errors, 0 warnings, 0 `sorry`/`admit`/`native_decide`/custom axioms):

```bash
lake build Sunflower Sunflower.Audit
```

Every headline theorem depends strictly on Lean's three standard axioms:
```text
'WeakSunflower.dim_argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.sunflower_dim_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.localQ_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.localQ_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.vector_sunflower_degree_counting' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.vector_sunflower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.transfer_vector_to_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.erdos_szemeredi_weak_sunflower' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeakSunflower.erdos_857' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & Disclosure

- **Original Conjecture:** Paul Erdős (1970) and Paul Erdős & Endre Szemerédi (1978); vector formulation by Noga Alon, Amir Shpilka, and Christopher Umans (2013); $k = 3$ slice-rank bound and block transfer by Eric Naslund and Will Sawin (2017).
- **Proof Formalized:** Matija Bucić, Fankang He, and Hyunwoo Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686 (2026). Note: the authors' preprint mentions an independent Lean 4.35 verification for the Palomar repository; this repository is an independent clean-room Lean 4.31.0 formalization written from scratch from arXiv:2610.26686 and official Mathlib `v4.31.0`, without referencing any external Lean source code.
- **Formalization & AI Disclosure:** Formalized by **Lluis Eriksson** (`@lluiseriksson`, Independent Researcher, Östersund, Sweden, `editor@airr.science`) with Google Antigravity AI assistance. All Lean code is released under the MIT License; documentation is CC-BY-4.0.

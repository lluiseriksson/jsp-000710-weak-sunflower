import Sunflower.Defs
import Sunflower.DimArg
import Sunflower.Interpolation
import Sunflower.VectorBound
import Sunflower.Transfer

/-!
# JSP-000710 / Erdős Problem #857: Erdős–Szemerédi Weak Sunflower Conjecture

Root module exporting the complete clean-room Lean 4.31.0 formalization of
Bucić–He–Lee (2026), *Proof of the Erdős–Szemerédi sunflower conjecture* (arXiv:2610.26686):

- `WeakSunflower.dim_argument` (Lemma 1)
- `WeakSunflower.sunflower_dim_bound` (Lemma 2)
- `WeakSunflower.localQ_ne_zero_iff` and `WeakSunflower.localQ_decomp` (Lemma 3)
- `WeakSunflower.vector_sunflower_degree_counting` (Lemma 4)
- `WeakSunflower.vector_sunflower_bound` (Theorem 2)
- `WeakSunflower.transfer_vector_to_set` (Proposition 3)
- `WeakSunflower.erdos_szemeredi_weak_sunflower` (Theorem 1)
- `WeakSunflower.erdos_857` (Main Theorem, matching `FormalConjectures/ErdosProblems/857.lean`)
-/

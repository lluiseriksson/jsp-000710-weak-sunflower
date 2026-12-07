import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Rat.Defs

/-!
# Definitions for the Erdős–Szemerédi Weak Sunflower Conjecture (Erdős #857 / JSP-000710)

Provides:
- `IsSunflowerWithKernel`, `IsSunflower`, and `m n k`, matching
  `FormalConjectures/ErdosProblems/857.lean` and
  `FormalConjecturesForMathlib/Combinatorics/SetFamily/Sunflower.lean` verbatim.
- Finite-set sunflower predicate `IsFinsetSunflower` and equivalence with `IsSunflower`.
- Vector sunflower definitions (`IsMonochromatic`, `IsRainbow`, `IsVectorSunflower`,
  `IsVectorSunflowerFree`, `IsKDiagonal`, `IsSunflowerTester`) following
  Bucić–He–Lee (2026), arXiv:2610.26686.
-/

namespace WeakSunflower

/--
A sunflower `F` with kernel `S` is a collection of sets in which all possible distinct pairs
of sets share the same intersection `S`.
-/
def IsSunflowerWithKernel {α : Type*} (F : Set (Set α)) (S : Set α) : Prop :=
  F.Pairwise (fun A B => A ∩ B = S)

/--
A sunflower `F` is a collection of sets in which all possible distinct pairs of sets share
the same intersection.
-/
def IsSunflower {α : Type*} (F : Set (Set α)) : Prop :=
  ∃ S, IsSunflowerWithKernel F S

/--
`m n k`: minimal sunflower-forcing family size in the non-uniform `[n]` model,
matching `Erdos857.m` in `FormalConjectures/ErdosProblems/857.lean`.
-/
noncomputable def m (n k : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ (F : Set (Set (Fin n))), t ≤ F.ncard →
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

/-- Finset version of `IsSunflower`: pairwise distinct finite sets with a common intersection. -/
def IsFinsetSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, (S : Set (Finset α)).Pairwise (fun A B => A ∩ B = K)

/-- A family `F` of finite subsets is `k`-sunflower-free if it contains no `k`-sunflower. -/
def IsFinsetSunflowerFree {α : Type*} [DecidableEq α] (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = k → ¬ IsFinsetSunflower S

lemma isFinsetSunflower_toSet {α : Type*} [DecidableEq α] {S : Finset (Finset α)}
    (hS : IsFinsetSunflower S) :
    IsSunflower ((S.image (fun A : Finset α => (A : Set α))) : Set (Set α)) := by
  rcases hS with ⟨K, hK⟩
  refine ⟨(K : Set α), ?_⟩
  intro X hX Y hY hXY
  simp only [Finset.mem_coe, Finset.mem_image] at hX hY
  rcases hX with ⟨A, hA, rfl⟩
  rcases hY with ⟨B, hB, rfl⟩
  have hAB : A ≠ B := fun h => hXY (by rw [h])
  have hinter := hK hA hB hAB
  rw [← Finset.coe_inter, hinter]

/-- A tuple is monochromatic if all entries coincide. -/
def IsMonochromatic {ι α : Type*} (x : ι → α) : Prop :=
  ∀ i j, x i = x j

/-- A tuple is rainbow if its entries are pairwise distinct. -/
def IsRainbow {ι α : Type*} (x : ι → α) : Prop :=
  Function.Injective x

/--
A `k`-sunflower in `[D]^n` is a `k`-tuple of pairwise distinct vectors whose entries at every
coordinate are either monochromatic (all equal) or rainbow (pairwise distinct).
-/
def IsVectorSunflower {k D n : ℕ} (X : Fin k → (Fin n → Fin D)) : Prop :=
  Function.Injective X ∧
    ∀ r : Fin n, IsMonochromatic (fun i => X i r) ∨ IsRainbow (fun i => X i r)

/-- A subset `V ⊆ [D]^n` is `k`-sunflower-free if no `k`-tuple from `V` forms a `k`-sunflower. -/
def IsVectorSunflowerFree {k D n : ℕ} (V : Finset (Fin n → Fin D)) : Prop :=
  ∀ X : Fin k → (Fin n → Fin D), (∀ i, X i ∈ V) → ¬ IsVectorSunflower X

/-- A function `f : U^k → ℚ` is `k`-diagonal on `V` if `f(x) ≠ 0 ↔ x` is monochromatic on `V`. -/
def IsKDiagonal {k : ℕ} {U : Type*} (V : Finset U) (f : (Fin k → U) → ℚ) : Prop :=
  ∀ x : Fin k → U, (∀ i, x i ∈ V) → (f x ≠ 0 ↔ IsMonochromatic x)

/--
A sunflower tester `T : ([D]^n)^k → ℚ` is nonzero precisely on tuples that are coordinatewise
monochromatic or rainbow.
-/
def IsSunflowerTester {k D n : ℕ} (T : (Fin k → (Fin n → Fin D)) → ℚ) : Prop :=
  ∀ x : Fin k → (Fin n → Fin D),
    T x ≠ 0 ↔ ∀ r : Fin n, IsMonochromatic (fun i => x i r) ∨ IsRainbow (fun i => x i r)

/-- A function `G : (ι → U) → ℚ` is independent of coordinate `i`. -/
def IndepOf {ι U : Type*} (i : ι) (G : (ι → U) → ℚ) : Prop :=
  ∀ x y : ι → U, (∀ l, l ≠ i → x l = y l) → G x = G y

end WeakSunflower

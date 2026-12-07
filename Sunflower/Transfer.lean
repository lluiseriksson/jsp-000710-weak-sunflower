import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Sunflower.Defs
import Sunflower.VectorBound

/-!
# Vector-to-Set Transfer and Resolution of Erdős Problem #857 (JSP-000710)

Proves:
- `transfer_vector_to_set` (Proposition 3 of Bucić–He–Lee 2026): Pure finite double-counting
  over `Equiv.Perm (Fin N)` transferring any exponential vector bound `V_k(D, n) ≤ C^n`
  (`1 ≤ C < D`) to `|F| ≤ (1 + ρ⁻¹) * (1 + ρ^(1 / (D - 1)))^N` with `ρ = C / D`.
- `erdos_szemeredi_weak_sunflower` (Theorem 1 of Bucić–He–Lee 2026):
  For all `k ≥ 3` and `n ≥ 1`, every `k`-sunflower-free family `F ⊆ 2^[n]` satisfies
  `F.card ≤ 3 * (2 - 1 / (16 * k^3))^n`.
- `erdos_857`: Exact theorem statement matching `FormalConjectures/ErdosProblems/857.lean`.
-/

namespace WeakSunflower

open scoped BigOperators
open Filter

section PermTransfer

/--
Given two subsets `A, B ⊆ Fin N` of equal cardinality, there exists a permutation
`τ : Equiv.Perm (Fin N)` mapping `A` onto `B`.
-/
lemma exists_perm_image_eq {N : ℕ} {A B : Finset (Fin N)} (hcard : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin N), A.image τ = B := by
  have hcomp : Aᶜ.card = Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have e₁ : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hcard])
  have e₂ : ↥(Aᶜ) ≃ ↥(Bᶜ) := Fintype.equivOfCardEq (by simp [hcard])
  let splitA : Fin N ≃ ↥A ⊕ ↥(Aᶜ) :=
    { toFun := fun x => if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr a =>
          have hnot : a.1 ∉ A := Finset.mem_compl.mp a.2
          simp [hnot] }
  let splitB : Fin N ≃ ↥B ⊕ ↥(Bᶜ) :=
    { toFun := fun x => if hx : x ∈ B then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ B <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl b => simp [b.2]
        | inr b =>
          have hnot : b.1 ∉ B := Finset.mem_compl.mp b.2
          simp [hnot] }
  let τ : Equiv.Perm (Fin N) := splitA.trans ((Equiv.sumCongr e₁ e₂).trans splitB.symm)
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [τ, splitA, splitB, hx, (e₁ ⟨x, hx⟩).2]
  · intro hy
    let x := e₁.symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    simp [τ, splitA, splitB, x.2, x]

/--
Block-plus-fixed-core encoding `vecToSet`: given `D, N, s, t` with `D * t + (s - t) ≤ N`,
and a permutation `σ : Equiv.Perm (Fin N)`, maps each vector `v : Fin t → Fin D` to the
`s`-element subset `{σ(D*i + v i) | i < t} ∪ {σ(D*t + j) | j < s - t}`.
-/
def vecToSet {D N s t : ℕ} (hbound : D * t + (s - t) ≤ N)
    (σ : Equiv.Perm (Fin N)) (v : Fin t → Fin D) : Finset (Fin N) :=
  let blockPart : Finset (Fin N) :=
    Finset.univ.image (fun i : Fin t =>
      σ ⟨D * i.val + (v i).val, by
        have hi : i.val + 1 ≤ t := i.isLt
        have hv : (v i).val < D := (v i).isLt
        have hmul : D * i.val + D ≤ D * t := by
          calc D * i.val + D = D * (i.val + 1) := by ring
            _ ≤ D * t := Nat.mul_le_mul_left D hi
        omega⟩)
  let fixedPart : Finset (Fin N) :=
    Finset.univ.image (fun j : Fin (s - t) =>
      σ ⟨D * t + j.val, by have := j.isLt; omega⟩)
  blockPart ∪ fixedPart

lemma vecToSet_equivariant {D N s t : ℕ} (hbound : D * t + (s - t) ≤ N)
    (τ σ : Equiv.Perm (Fin N)) (v : Fin t → Fin D) :
    (vecToSet hbound σ v).image τ = vecToSet hbound (τ * σ) v := by
  unfold vecToSet
  simp only [Finset.image_union, Finset.image_image]
  rfl

lemma vecToSet_card {D N s t : ℕ} (hts : t ≤ s) (hbound : D * t + (s - t) ≤ N)
    (σ : Equiv.Perm (Fin N)) (v : Fin t → Fin D) :
    (vecToSet hbound σ v).card = s := by
  unfold vecToSet
  have hdisj : Disjoint
      (Finset.univ.image (fun i : Fin t =>
        σ ⟨D * i.val + (v i).val, by
          have hi : i.val + 1 ≤ t := i.isLt
          have hv : (v i).val < D := (v i).isLt
          have hmul : D * i.val + D ≤ D * t := by
            calc D * i.val + D = D * (i.val + 1) := by ring
              _ ≤ D * t := Nat.mul_le_mul_left D hi
          omega⟩))
      (Finset.univ.image (fun j : Fin (s - t) =>
        σ ⟨D * t + j.val, by have := j.isLt; omega⟩)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨i, rfl⟩
    rcases hx2 with ⟨j, hj⟩
    have hfin := σ.injective hj
    have hval : D * t + j.val = D * i.val + (v i).val := congrArg Fin.val hfin
    have hi : i.val + 1 ≤ t := i.isLt
    have hv : (v i).val < D := (v i).isLt
    have hmul : D * i.val + D ≤ D * t := by
      calc D * i.val + D = D * (i.val + 1) := by ring
        _ ≤ D * t := Nat.mul_le_mul_left D hi
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hc1 : (Finset.univ.image (fun i : Fin t =>
      σ ⟨D * i.val + (v i).val, by
        have hi : i.val + 1 ≤ t := i.isLt
        have hv : (v i).val < D := (v i).isLt
        have hmul : D * i.val + D ≤ D * t := by
          calc D * i.val + D = D * (i.val + 1) := by ring
            _ ≤ D * t := Nat.mul_le_mul_left D hi
        omega⟩)).card = t := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ hEq
      have hval : D * i₁.val + (v i₁).val = D * i₂.val + (v i₂).val :=
        congrArg Fin.val (σ.injective hEq)
      have hv₁ : (v i₁).val < D := (v i₁).isLt
      have hv₂ : (v i₂).val < D := (v i₂).isLt
      have hdiv₁ : (D * i₁.val + (v i₁).val) / D = i₁.val := by
        rw [Nat.mul_add_div (Nat.pos_of_ne_zero (by omega)), Nat.div_eq_of_lt hv₁, add_zero]
      have hdiv₂ : (D * i₂.val + (v i₂).val) / D = i₂.val := by
        rw [Nat.mul_add_div (Nat.pos_of_ne_zero (by omega)), Nat.div_eq_of_lt hv₂, add_zero]
      exact Fin.ext (by rw [← hdiv₁, ← hdiv₂, hval])
  have hc2 : (Finset.univ.image (fun j : Fin (s - t) =>
      σ ⟨D * t + j.val, by have := j.isLt; omega⟩)).card = s - t := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ hEq
      have hval : D * t + j₁.val = D * t + j₂.val := congrArg Fin.val (σ.injective hEq)
      exact Fin.ext (by omega)
  rw [hc1, hc2]
  omega

lemma vecToSet_injective {D N s t : ℕ} (hbound : D * t + (s - t) ≤ N)
    (σ : Equiv.Perm (Fin N)) : Function.Injective (vecToSet hbound σ) := by
  intro v₁ v₂ hEq
  ext i
  have hmem : σ ⟨D * i.val + (v₁ i).val, by
      have hi : i.val + 1 ≤ t := i.isLt
      have hv : (v₁ i).val < D := (v₁ i).isLt
      have hmul : D * i.val + D ≤ D * t := by
        calc D * i.val + D = D * (i.val + 1) := by ring
          _ ≤ D * t := Nat.mul_le_mul_left D hi
      omega⟩ ∈ vecToSet hbound σ v₂ := by
    rw [← hEq]
    unfold vecToSet
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  unfold vecToSet at hmem
  rcases Finset.mem_union.mp hmem with h1 | h2
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨i₂, hi₂⟩
    have hval : D * i₂.val + (v₂ i₂).val = D * i.val + (v₁ i).val :=
      congrArg Fin.val (σ.injective hi₂)
    have hv₁ : (v₁ i).val < D := (v₁ i).isLt
    have hv₂ : (v₂ i₂).val < D := (v₂ i₂).isLt
    have hD_pos : 0 < D := by omega
    have hdiv₁ : (D * i.val + (v₁ i).val) / D = i.val := by
      rw [Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hv₁, add_zero]
    have hdiv₂ : (D * i₂.val + (v₂ i₂).val) / D = i₂.val := by
      rw [Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hv₂, add_zero]
    have hi_eq : i₂ = i := Fin.ext (by rw [← hdiv₂, ← hdiv₁, hval])
    subst hi_eq
    omega
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h2
    rcases h2 with ⟨j, hj⟩
    have hval : D * t + j.val = D * i.val + (v₁ i).val :=
      congrArg Fin.val (σ.injective hj)
    have hi : i.val + 1 ≤ t := i.isLt
    have hv : (v₁ i).val < D := (v₁ i).isLt
    have hmul : D * i.val + D ≤ D * t := by
      calc D * i.val + D = D * (i.val + 1) := by ring
        _ ≤ D * t := Nat.mul_le_mul_left D hi
    omega

open Classical in
/--
If `X : Fin k → (Fin t → Fin D)` is a vector `k`-sunflower and `k ≥ 1`, then the image of `X`
under `vecToSet hbound σ` is a `k`-element `Finset`-sunflower.
-/
lemma vecToSet_preserves_sunflower {k D N s t : ℕ} (hk : 1 ≤ k)
    (hbound : D * t + (s - t) ≤ N) (σ : Equiv.Perm (Fin N))
    (X : Fin k → (Fin t → Fin D)) (hX : IsVectorSunflower X) :
    (Finset.univ.image (fun a : Fin k => vecToSet hbound σ (X a))).card = k ∧
    IsFinsetSunflower (Finset.univ.image (fun a : Fin k => vecToSet hbound σ (X a))) := by
  have hinj : Function.Injective (fun a : Fin k => vecToSet hbound σ (X a)) :=
    (vecToSet_injective hbound σ).comp hX.1
  constructor
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · let a0 : Fin k := ⟨0, hk⟩
    -- Kernel K consists of fixedPart plus monochromatic block elements
    let monoIdx : Finset (Fin t) :=
      Finset.univ.filter (fun i : Fin t => IsMonochromatic (fun a : Fin k => X a i))
    let K : Finset (Fin N) :=
      (monoIdx.image (fun i : Fin t =>
        σ ⟨D * i.val + (X a0 i).val, by
          have hi : i.val + 1 ≤ t := i.isLt
          have hv : (X a0 i).val < D := (X a0 i).isLt
          have hmul : D * i.val + D ≤ D * t := by
            calc D * i.val + D = D * (i.val + 1) := by ring
              _ ≤ D * t := Nat.mul_le_mul_left D hi
          omega⟩)) ∪
      (Finset.univ.image (fun j : Fin (s - t) =>
        σ ⟨D * t + j.val, by have := j.isLt; omega⟩))
    refine ⟨K, ?_⟩
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    have hab : a ≠ b := fun h => hAB (by rw [h])
    ext x
    simp only [Finset.mem_inter, K, Finset.mem_union]
    constructor
    · rintro ⟨hxA, hxB⟩
      unfold vecToSet at hxA hxB
      rcases Finset.mem_union.mp hxA with hxA1 | hxA2
      · rcases Finset.mem_union.mp hxB with hxB1 | hxB2
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hxA1 hxB1
          rcases hxA1 with ⟨i₁, rfl⟩
          rcases hxB1 with ⟨i₂, hi₂⟩
          have hval : D * i₂.val + (X b i₂).val = D * i₁.val + (X a i₁).val :=
            congrArg Fin.val (σ.injective hi₂)
          have hv₁ : (X a i₁).val < D := (X a i₁).isLt
          have hv₂ : (X b i₂).val < D := (X b i₂).isLt
          have hD_pos : 0 < D := by omega
          have hdiv₁ : (D * i₁.val + (X a i₁).val) / D = i₁.val := by
            rw [Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hv₁, add_zero]
          have hdiv₂ : (D * i₂.val + (X b i₂).val) / D = i₂.val := by
            rw [Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hv₂, add_zero]
          have hi_eq : i₂ = i₁ := Fin.ext (by rw [← hdiv₂, ← hdiv₁, hval])
          subst hi_eq
          have hX_eq : X b i₂ = X a i₂ := Fin.ext (by omega)
          have hmono : IsMonochromatic (fun c : Fin k => X c i₂) := by
            rcases hX.2 i₂ with hm | hr
            · exact hm
            · exact absurd (hr hX_eq) hab.symm
          left
          refine Finset.mem_image.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, ?_⟩
          congr 1
          ext
          simp [hmono a0 a]
        · exact Or.inr hxB2
      · exact Or.inr hxA2
    · intro hxK
      rcases hxK with hxK1 | hxK2
      · simp only [Finset.mem_image, monoIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hxK1
        rcases hxK1 with ⟨i, hmono, rfl⟩
        constructor
        · unfold vecToSet
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)
          congr 1; ext; simp [hmono a a0]
        · unfold vecToSet
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)
          congr 1; ext; simp [hmono b a0]
      · constructor
        · unfold vecToSet; exact Finset.mem_union_right _ hxK2
        · unfold vecToSet; exact Finset.mem_union_right _ hxK2

/--
Proposition 3 of Bucić–He–Lee (2026):
Transferring a vector sunflower upper bound `V_k(D, n) ≤ C^n` (`1 ≤ C < D`, `D ≥ 2`)
to a set sunflower upper bound in `2^[N]`.
-/
theorem transfer_vector_to_set {k D N : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hD : 2 ≤ D) (hC_ge1 : 1 ≤ C) (hC_ltD : C < (D : ℝ))
    (hV_bound : ∀ (t : ℕ) (V : Finset (Fin t → Fin D)),
      IsVectorSunflowerFree (k := k) V → (V.card : ℝ) ≤ C ^ t)
    (F : Finset (Finset (Fin N))) (hF : IsFinsetSunflowerFree k F) :
    let ρ : ℝ := C / (D : ℝ)
    (F.card : ℝ) ≤ (1 + ρ⁻¹) * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
  intro ρ
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hC_pos : 0 < C := by linarith
  have hρ_pos : 0 < ρ := div_pos hC_pos hD_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hD_pos).mpr hC_ltD
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  -- Step 1: Slice F by cardinality s ∈ {0, ..., N}
  have hF_split : (F.card : ℝ) = ∑ s ∈ Finset.range (N + 1),
      ((F.filter (fun A => A.card = s)).card : ℝ) := by
    have hnat : F.card = ∑ s ∈ Finset.range (N + 1), (F.filter (fun A => A.card = s)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (N + 1))]
      intro A _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A))
    exact_mod_cast hnat
  -- Step 2: Bound each slice F_s by C(N, s) * ρ^t
  have hslice_bound : ∀ s ∈ Finset.range (N + 1),
      ((F.filter (fun A => A.card = s)).card : ℝ) ≤
        (Nat.choose N s : ℝ) * (ρ ^ s + ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1))) := by
    intro s hs
    have hs_le : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let Fs := F.filter (fun A => A.card = s)
    let t : ℕ := min s ((N - s) / (D - 1))
    have hts : t ≤ s := Nat.min_le_left _ _
    have ht_div : t ≤ (N - s) / (D - 1) := Nat.min_le_right _ _
    have hbound : D * t + (s - t) ≤ N := by
      have hmul : (D - 1) * t ≤ N - s := by
        calc (D - 1) * t ≤ (D - 1) * ((N - s) / (D - 1)) := Nat.mul_le_mul_left _ ht_div
          _ ≤ N - s := Nat.mul_div_le (N - s) (D - 1)
      have hD_eq : D * t = (D - 1) * t + t := by
        cases D with
        | zero => omega
        | succ d => simp [Nat.succ_mul]
      omega
    -- For each permutation σ, V(σ) = {v | vecToSet σ v ∈ Fs} is k-sunflower-free
    let Vσ : Equiv.Perm (Fin N) → Finset (Fin t → Fin D) := fun σ =>
      Finset.univ.filter (fun v => vecToSet hbound σ v ∈ Fs)
    have hVσ_free : ∀ σ : Equiv.Perm (Fin N), IsVectorSunflowerFree (k := k) (Vσ σ) := by
      intro σ X hX_mem hX_sf
      have hsf := vecToSet_preserves_sunflower hk hbound σ X hX_sf
      have hsub : Finset.univ.image (fun a : Fin k => vecToSet hbound σ (X a)) ⊆ F := by
        intro A hA
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
        rcases hA with ⟨a, rfl⟩
        have hv_mem := (Finset.mem_filter.mp (hX_mem a)).2
        exact (Finset.mem_filter.mp hv_mem).1
      exact hF _ hsub hsf.1 hsf.2
    -- Count permutations covering a fixed s-element subset A
    let hitPerms : Finset (Fin N) → Finset (Equiv.Perm (Fin N)) := fun A =>
      Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A)
    have hhit_const : ∀ A B : Finset (Fin N), A.card = s → B.card = s →
        (hitPerms A).card = (hitPerms B).card := by
      intro A B hA hB
      obtain ⟨τ, hτ⟩ := exists_perm_image_eq (hA.trans hB.symm)
      refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [hitPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rcases hσ with ⟨v, hv⟩
        exact ⟨v, by rw [← vecToSet_equivariant, hv, hτ]⟩
      · intro σ₁ _ σ₂ _ hEq
        exact mul_left_cancel hEq
      · intro σ hσ
        simp only [hitPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases hσ with ⟨v, hv⟩
        refine ⟨τ⁻¹ * σ, ?_, by simp⟩
        simp only [hitPerms, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨v, ?_⟩
        have h1 := vecToSet_equivariant hbound τ (τ⁻¹ * σ) v
        simp only [mul_inv_cancel_left] at h1
        rw [hv] at h1
        -- From (vecToSet (τ⁻¹ * σ) v).image τ = B = A.image τ, injectivity of image τ gives equality
        have hinj_img : Function.Injective (Finset.image τ) := by
          intro X Y hXY
          ext z
          have hmem : τ z ∈ X.image τ ↔ τ z ∈ Y.image τ := by rw [hXY]
          simpa [τ.injective.eq_iff] using hmem
        exact hinj_img (h1.trans hτ.symm)
    -- Double count over all s-subsets and all permutations
    have hdouble_all :
        ∑ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin N)), (hitPerms A).card =
        Fintype.card (Equiv.Perm (Fin N)) * D ^ t := by
      have hlhs :
          ∑ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin N)), (hitPerms A).card =
          ∑ σ : Equiv.Perm (Fin N),
            (Finset.powersetCard s (Finset.univ : Finset (Fin N)) |>.filter
              (fun A => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A)).card := by
        simp_rw [hitPerms, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hlhs]
      have hcard_each : ∀ σ : Equiv.Perm (Fin N),
          ((Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter
            (fun A => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A)).card = D ^ t := by
        intro σ
        have himg : (Finset.univ : Finset (Fin t → Fin D)).image (vecToSet hbound σ) =
            (Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter
              (fun A => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A) := by
          ext A
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · rintro ⟨v, rfl⟩
            exact ⟨vecToSet_card hts hbound σ v, v, rfl⟩
          · rintro ⟨_, v, rfl⟩
            exact ⟨v, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (vecToSet_injective hbound σ)]
        simp
      simp_rw [hcard_each, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    -- Double count over Fs and all permutations
    have hdouble_Fs :
        ∑ A ∈ Fs, (hitPerms A).card = ∑ σ : Equiv.Perm (Fin N), (Vσ σ).card := by
      have hlhs : ∑ A ∈ Fs, (hitPerms A).card =
          ∑ σ : Equiv.Perm (Fin N),
            (Fs.filter (fun A => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A)).card := by
        simp_rw [hitPerms, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hlhs]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have himg : (Vσ σ).image (vecToSet hbound σ) =
          Fs.filter (fun A => ∃ v : Fin t → Fin D, vecToSet hbound σ v = A) := by
        ext A
        simp only [Finset.mem_image, Vσ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v, rfl⟩
        · rintro ⟨hA, v, rfl⟩; exact ⟨v, hA, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (vecToSet_injective hbound σ)]
    -- Derive Fs.card ≤ C(N, s) * ρ^t
    have hFs_le_rho : (Fs.card : ℝ) ≤ (Nat.choose N s : ℝ) * ρ ^ t := by
      by_cases hFs_empty : Fs = ∅
      · rw [hFs_empty, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨A₀, hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFs_empty
        have hA₀_card : A₀.card = s := (Finset.mem_filter.mp hA₀).2
        have hsum_all :
            ∑ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin N)), (hitPerms A).card =
            Nat.choose N s * (hitPerms A₀).card := by
          have hconst : ∀ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin N)),
              (hitPerms A).card = (hitPerms A₀).card := fun A hA =>
            hhit_const A A₀ (Finset.mem_powersetCard.mp hA).2 hA₀_card
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hsum_Fs : ∑ A ∈ Fs, (hitPerms A).card = Fs.card * (hitPerms A₀).card := by
          have hconst : ∀ A ∈ Fs, (hitPerms A).card = (hitPerms A₀).card := fun A hA =>
            hhit_const A A₀ (Finset.mem_filter.mp hA).2 hA₀_card
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hupper : (∑ σ : Equiv.Perm (Fin N), ((Vσ σ).card : ℝ)) ≤
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * C ^ t := by
          calc ∑ σ : Equiv.Perm (Fin N), ((Vσ σ).card : ℝ)
              ≤ ∑ _σ : Equiv.Perm (Fin N), C ^ t :=
                Finset.sum_le_sum fun σ _ => hV_bound t (Vσ σ) (hVσ_free σ)
            _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * C ^ t := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hdouble_Fs_r : (Fs.card : ℝ) * ((hitPerms A₀).card : ℝ) ≤
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * C ^ t := by
          have h1 : (Fs.card : ℝ) * ((hitPerms A₀).card : ℝ) =
              ∑ σ : Equiv.Perm (Fin N), ((Vσ σ).card : ℝ) := by
            have := hsum_Fs.symm.trans hdouble_Fs
            exact_mod_cast this
          rw [h1]
          exact hupper
        have hdouble_all_r : (Nat.choose N s : ℝ) * ((hitPerms A₀).card : ℝ) =
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (D : ℝ) ^ t := by
          have := hsum_all.symm.trans hdouble_all
          exact_mod_cast this
        -- Multiply hdouble_Fs_r by C(N, s) and substitute hdouble_all_r
        have hchoose_pos : (0 : ℝ) < (Nat.choose N s : ℝ) := by
          exact_mod_cast Nat.choose_pos hs_le
        have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
          rw [Fintype.card_perm, Fintype.card_fin]
          exact_mod_cast Nat.factorial_pos N
        have hDt_pos : (0 : ℝ) < (D : ℝ) ^ t := pow_pos hD_pos t
        have hmul : (Fs.card : ℝ) * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (D : ℝ) ^ t) ≤
            (Nat.choose N s : ℝ) * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * C ^ t) := by
          calc (Fs.card : ℝ) * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (D : ℝ) ^ t)
              = (Fs.card : ℝ) * ((Nat.choose N s : ℝ) * ((hitPerms A₀).card : ℝ)) := by
                  rw [← hdouble_all_r]
            _ = (Nat.choose N s : ℝ) * ((Fs.card : ℝ) * ((hitPerms A₀).card : ℝ)) := by ring
            _ ≤ (Nat.choose N s : ℝ) * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * C ^ t) :=
                  mul_le_mul_of_nonneg_left hdouble_Fs_r hchoose_pos.le
        have hcancel : (Fs.card : ℝ) * (D : ℝ) ^ t ≤ (Nat.choose N s : ℝ) * C ^ t := by
          have h1 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((Fs.card : ℝ) * (D : ℝ) ^ t) ≤
              (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((Nat.choose N s : ℝ) * C ^ t) := by
            linarith
          exact le_of_mul_le_mul_left h1 hperm_pos
        calc (Fs.card : ℝ)
            = ((Fs.card : ℝ) * (D : ℝ) ^ t) / (D : ℝ) ^ t := by
                field_simp [hDt_pos.ne']
          _ ≤ ((Nat.choose N s : ℝ) * C ^ t) / (D : ℝ) ^ t :=
                div_le_div_of_nonneg_right hcancel hDt_pos.le
          _ = (Nat.choose N s : ℝ) * ρ ^ t := by
                dsimp only [ρ]
                rw [div_pow]; ring
    -- Bound ρ^t ≤ ρ^s + ρ^(-1 + (N - s)/(D - 1))
    have hrho_t : ρ ^ t ≤ ρ ^ s + ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)) := by
      rcases min_cases s ((N - s) / (D - 1)) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
      · dsimp only [t]
        rw [ht_eq]
        have hnonneg : 0 ≤ ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)) :=
          Real.rpow_nonneg hρ_pos.le _
        linarith
      · have hexp_le : -1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1) ≤ (t : ℝ) := by
          dsimp only [t]
          rw [ht_eq]
          have hdiv_lt : (N - s : ℕ) < (D - 1) * ((N - s) / (D - 1) + 1) := by
            have hrem := Nat.div_add_mod (N - s) (D - 1)
            have hmod := Nat.mod_lt (N - s) (by omega : 0 < D - 1)
            nlinarith
          have hdiv_r : ((N - s : ℕ) : ℝ) < ((D : ℝ) - 1) * ((((N - s) / (D - 1) : ℕ) : ℝ) + 1) := by
            have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
            have := (Nat.cast_lt (α := ℝ)).mpr hdiv_lt
            push_cast at this
            rw [hcast] at this
            exact this
          have hquot : ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1) < (((N - s) / (D - 1) : ℕ) : ℝ) + 1 :=
            (div_lt_iff₀ hD1_pos).mpr (by linarith)
          linarith
        have hle : ρ ^ t ≤ ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)) := by
          rw [← Real.rpow_natCast ρ t]
          exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le hexp_le
        have hnonneg : 0 ≤ ρ ^ s := pow_nonneg hρ_pos.le s
        linarith
    exact le_trans hFs_le_rho (mul_le_mul_of_nonneg_left hrho_t (Nat.cast_nonneg _))
  -- Step 3: Sum over s = 0..N and apply the binomial theorem
  rw [hF_split]
  have hsum1 :
      ∑ s ∈ Finset.range (N + 1), ((F.filter (fun A => A.card = s)).card : ℝ) ≤
      ∑ s ∈ Finset.range (N + 1),
        (Nat.choose N s : ℝ) * (ρ ^ s + ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1))) :=
    Finset.sum_le_sum hslice_bound
  have hbinom1 :
      ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * ρ ^ s = (1 + ρ) ^ N := by
    rw [add_comm 1 ρ, add_pow]
    refine Finset.sum_congr rfl fun s _ => by rw [one_pow, mul_one, mul_comm]
  have hbinom2 :
      ∑ s ∈ Finset.range (N + 1),
        (Nat.choose N s : ℝ) * ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)) =
      ρ⁻¹ * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hpow_eq : ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)) =
        ρ⁻¹ * (ρ ^ (1 / ((D : ℝ) - 1))) ^ (N - s) := by
      rw [Real.rpow_add hρ_pos, Real.rpow_neg_one]
      congr 1
      rw [← Real.rpow_natCast (ρ ^ (1 / ((D : ℝ) - 1))) (N - s), ← Real.rpow_mul hρ_pos.le]
      congr 1; ring
    rw [hpow_eq, one_pow, one_mul]
    ring
  have hsum_split :
      (∑ s ∈ Finset.range (N + 1),
        (Nat.choose N s : ℝ) * (ρ ^ s + ρ ^ (-1 + ((N - s : ℕ) : ℝ) / ((D : ℝ) - 1)))) =
      (1 + ρ) ^ N + ρ⁻¹ * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
    simp_rw [mul_add, Finset.sum_add_distrib, hbinom1, hbinom2]
  have hrho_le_root : ρ ≤ ρ ^ (1 / ((D : ℝ) - 1)) := by
    have hexp : 1 / ((D : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hD1_pos]
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ (1 / ((D : ℝ) - 1)) := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le hexp
  have hpow_le : (1 + ρ) ^ N ≤ (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  calc ∑ s ∈ Finset.range (N + 1), ((F.filter (fun A => A.card = s)).card : ℝ)
      ≤ (1 + ρ) ^ N + ρ⁻¹ * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
          rw [← hsum_split]; exact hsum1
    _ ≤ (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N + ρ⁻¹ * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
          linarith
    _ = (1 + ρ⁻¹) * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by ring

end PermTransfer

section MainTheorems

/--
Theorem 1 of Bucić–He–Lee (2026):
For every `k ≥ 3` and `n ≥ 1`, any `k`-sunflower-free family `F ⊆ 2^[n]` satisfies
`F.card ≤ 3 * (2 - 1 / (16 * k^3))^n`.
-/
theorem erdos_szemeredi_weak_sunflower {k n : ℕ} (hk : 3 ≤ k)
    (F : Finset (Finset (Fin n))) (hF : IsFinsetSunflowerFree k F) :
    (F.card : ℝ) ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n := by
  let D : ℕ := 16 * k ^ 2
  have hD_ge2 : 2 ≤ D := by
    have : 9 ≤ k ^ 2 := by nlinarith
    omega
  have hD_ge1 : 1 ≤ D := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_ge2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hD_real : (D : ℝ) = 16 * (k : ℝ) ^ 2 := by
    simp only [D]; push_cast; ring
  let C : ℝ := ((2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1))) * (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1))
  let ρ : ℝ := C / (D : ℝ)
  have hρ_eq : ρ = (4 : ℝ) ^ (-(1 / ((k : ℝ) - 1))) := by
    dsimp only [ρ, C]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have h2k : (2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1)) = (4 * (k : ℝ) ^ 2) ^ (1 / ((k : ℝ) - 1)) := by
      have h4 : 4 * (k : ℝ) ^ 2 = (2 * (k : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      rw [h4, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hD_split : (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) =
        (D : ℝ) / (D : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
      rw [Real.rpow_sub hD_pos, Real.rpow_one]
    rw [h2k, hD_split]
    have hsimp :
        (4 * (k : ℝ) ^ 2) ^ (1 / ((k : ℝ) - 1)) * ((D : ℝ) / (D : ℝ) ^ (1 / ((k : ℝ) - 1))) / (D : ℝ) =
        (4 * (k : ℝ) ^ 2 / (D : ℝ)) ^ (1 / ((k : ℝ) - 1)) := by
      rw [Real.div_rpow (by positivity) hD_pos.le]
      field_simp [hD_pos.ne']
    rw [hsimp, hD_real]
    have hfrac : 4 * (k : ℝ) ^ 2 / (16 * (k : ℝ) ^ 2) = (4 : ℝ)⁻¹ := by
      field_simp [hk_pos.ne']; ring
    rw [hfrac, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hρ_ge_half : (1 / 2 : ℝ) ≤ ρ := by
    rw [hρ_eq]
    have hhalf : (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity)]
      have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h4half]; norm_num
    rw [hhalf]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : 1 / ((k : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hk1_ge2
    linarith
  have hρ_lt1 : ρ < 1 := by
    rw [hρ_eq]
    have h1 : (1 : ℝ) = (4 : ℝ) ^ (0 : ℝ) := by norm_num
    rw [h1]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [div_pos one_pos hk1_pos])
  have hC_ge1 : 1 ≤ C := by
    have h1 : C = ρ * (D : ℝ) := by
      dsimp only [ρ]
      field_simp [(by positivity : (0 : ℝ) < (D : ℝ)).ne']
    rw [h1]
    have hD_ge2_r : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge2
    nlinarith
  have hC_ltD : C < (D : ℝ) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    exact (div_lt_one hD_pos).mp hρ_lt1
  have htrans := transfer_vector_to_set (k := k) (D := D) (N := n) (C := C)
    (by omega) hD_ge2 hC_ge1 hC_ltD
    (fun t V hV => vector_sunflower_bound hk hD_ge1 V hV) F hF
  -- Bound 1 + ρ⁻¹ ≤ 3
  have hpref : 1 + ρ⁻¹ ≤ 3 := by
    have hρ_pos : 0 < ρ := by linarith
    have hinv : ρ⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hρ_pos (by norm_num)]
      linarith
    linarith
  -- Bound ρ ^ (1 / (D - 1)) ≤ 1 - 1 / (16 * k^3)
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge2
    linarith
  have hρ_root : ρ ^ (1 / ((D : ℝ) - 1)) ≤ 1 - 1 / (16 * (k : ℝ) ^ 3) := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4
    have hlog_ρ : Real.log ρ ≤ -(1 / (k : ℝ)) := by
      rw [hρ_eq, Real.log_rpow (by norm_num)]
      have h1 : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 1) :=
        one_div_le_one_div_of_le hk1_pos (by linarith)
      have h2 : 1 / ((k : ℝ) - 1) ≤ (1 / ((k : ℝ) - 1)) * Real.log 4 := by
        nlinarith [div_pos one_pos hk1_pos]
      linarith
    have hstep1 : ρ ^ (1 / ((D : ℝ) - 1)) ≤ Real.exp (-(1 / ((k : ℝ) * ((D : ℝ) - 1)))) := by
      have hρ_pos : 0 < ρ := by linarith
      rw [Real.rpow_def_of_pos hρ_pos]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hlog_ρ (by positivity : 0 ≤ 1 / ((D : ℝ) - 1))
      have heq : -(1 / (k : ℝ)) * (1 / ((D : ℝ) - 1)) = -(1 / ((k : ℝ) * ((D : ℝ) - 1))) := by
        rw [neg_mul, one_div_mul_one_div]
      linarith
    -- Elementary inequality: exp (-1/x) ≤ 1 - 1/(1+x) for x > 0
    have hstep2 : Real.exp (-(1 / ((k : ℝ) * ((D : ℝ) - 1)))) ≤
        1 - 1 / (1 + (k : ℝ) * ((D : ℝ) - 1)) := by
      set x : ℝ := (k : ℝ) * ((D : ℝ) - 1)
      have hx_pos : 0 < x := mul_pos hk_pos hD1_pos
      have h1 : 1 + 1 / x ≤ Real.exp (1 / x) := by linarith [Real.add_one_le_exp (1 / x)]
      have h2 : (Real.exp (1 / x))⁻¹ ≤ (1 + 1 / x)⁻¹ :=
        inv_anti₀ (by positivity) h1
      rw [← Real.exp_neg] at h2
      have h3 : (1 + 1 / x)⁻¹ = 1 - 1 / (1 + x) := by
        field_simp [hx_pos.ne', (by linarith : 1 + x ≠ 0)]
        ring
      rw [h3] at h2
      exact h2
    have hstep3 : 1 - 1 / (1 + (k : ℝ) * ((D : ℝ) - 1)) ≤ 1 - 1 / (16 * (k : ℝ) ^ 3) := by
      have hden : 1 + (k : ℝ) * ((D : ℝ) - 1) ≤ 16 * (k : ℝ) ^ 3 := by
        rw [hD_real]
        have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hdiv := one_div_le_one_div_of_le (by positivity : 0 < 1 + (k : ℝ) * ((D : ℝ) - 1)) hden
      linarith
    exact le_trans (le_trans hstep1 hstep2) hstep3
  have hbase_le : 1 + ρ ^ (1 / ((D : ℝ) - 1)) ≤ 2 - 1 / (16 * (k : ℝ) ^ 3) := by linarith
  have hpow_le : (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ n ≤ (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase_le n
  have hnonneg_pow : 0 ≤ (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n := by
    have : 1 / (16 * (k : ℝ) ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    exact pow_nonneg (by linarith) n
  calc (F.card : ℝ)
      ≤ (1 + ρ⁻¹) * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ n := htrans
    _ ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n :=
        mul_le_mul hpref hpow_le (by positivity) (by norm_num)

open Classical in
/--
For every `k ≥ 3` and `n : ℕ`, `m n k ≤ ⌊3 * (2 - 1 / (16 * k^3))^n⌋ + 1`.
-/
lemma m_le_explicit {k n : ℕ} (hk : 3 ≤ k) :
    (m n k : ℝ) ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n + 1 := by
  let B : ℝ := 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ n
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    have : 1 / (16 * (k : ℝ) ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk3 : (3 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 3
      linarith
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) n)
  let t : ℕ := Nat.floor B + 1
  have ht_mem : t ∈ {t : ℕ | ∀ (F : Set (Set (Fin n))), t ≤ F.ncard →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S} := by
    intro F hF_card
    -- Convert F : Set (Set (Fin n)) to a Finset (Finset (Fin n)) via Set.toFinset
    let Ffin : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ∈ F)
    have hFfin_card : Ffin.card = F.ncard := by
      have himg : (Ffin.image (fun A : Finset (Fin n) => (A : Set (Fin n))) : Set (Set (Fin n))) = F := by
        ext X
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Ffin, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨A, hA, rfl⟩; exact hA
        · intro hX
          exact ⟨X.toFinset, by simpa using hX, Set.coe_toFinset X⟩
      have hinj : Function.Injective (fun A : Finset (Fin n) => (A : Set (Fin n))) :=
        Finset.coe_injective
      rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]
    by_contra hno
    have hfree : IsFinsetSunflowerFree k Ffin := by
      intro S hS_sub hS_card hS_sf
      apply hno
      refine ⟨(S.image (fun A : Finset (Fin n) => (A : Set (Fin n))) : Set (Set (Fin n))), ?_, ?_, ?_⟩
      · intro X hX
        simp only [Finset.mem_coe, Finset.mem_image] at hX
        rcases hX with ⟨A, hA, rfl⟩
        exact (Finset.mem_filter.mp (hS_sub hA)).2
      · rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective, hS_card]
      · exact isFinsetSunflower_toSet hS_sf
    have hbound := erdos_szemeredi_weak_sunflower hk Ffin hfree
    have hFfin_ge : (t : ℝ) ≤ (Ffin.card : ℝ) := by
      rw [hFfin_card]
      exact_mod_cast hF_card
    have hB_lt : B < (t : ℝ) := by
      dsimp only [t]
      push_cast
      exact Nat.lt_floor_add_one B
    linarith
  have hm_le : m n k ≤ t := Nat.sInf_le ht_mem
  have hm_real : (m n k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm_le
  have ht_le : (t : ℝ) ≤ B + 1 := by
    dsimp only [t]
    push_cast
    linarith [Nat.floor_le hB_nonneg]
  exact le_trans hm_real ht_le

/--
**Erdős Problem #857 (JSP-000710) — Erdős–Szemerédi Weak Sunflower Conjecture:**
Matches `Erdos857.erdos_857` in `FormalConjectures/ErdosProblems/857.lean` verbatim.
-/
theorem erdos_857 :
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, (m n k : ℝ) ≤ (2 - c) ^ n := by
  intro k hk
  let δ : ℝ := 1 / (16 * (k : ℝ) ^ 3)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]
    have hk3 : (3 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 3
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨δ / 2, by linarith, ?_⟩
  let a : ℝ := 2 - δ
  let b : ℝ := 2 - δ / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_gt1 : 1 < b := by dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hr_nonneg : 0 ≤ a / b := div_nonneg ha_pos.le (by linarith)
  have hr_lt1 : a / b < 1 := (div_lt_one (by linarith)).mpr hab
  have h1b_nonneg : 0 ≤ 1 / b := div_nonneg zero_le_one (by linarith)
  have h1b_lt1 : 1 / b < 1 := (div_lt_one (by linarith)).mpr hb_gt1
  have htend1 : Tendsto (fun n : ℕ => (a / b) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have htend2 : Tendsto (fun n : ℕ => (1 / b) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1b_nonneg h1b_lt1
  have hev1 : ∀ᶠ n : ℕ in atTop, (a / b) ^ n < 1 / 6 :=
    htend1.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, (1 / b) ^ n < 1 / 2 :=
    htend2.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hm := m_le_explicit (n := n) hk
  have hb_pos : 0 < b ^ n := pow_pos (by linarith) n
  have h1 : 3 * a ^ n ≤ (1 / 2 : ℝ) * b ^ n := by
    rw [div_pow] at hn1
    have := (div_lt_iff₀ hb_pos).mp hn1
    linarith
  have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * b ^ n := by
    rw [div_pow, one_pow] at hn2
    have := (div_lt_iff₀ hb_pos).mp hn2
    linarith
  calc (m n k : ℝ)
      ≤ 3 * a ^ n + 1 := hm
    _ ≤ (1 / 2 : ℝ) * b ^ n + (1 / 2 : ℝ) * b ^ n := by linarith
    _ = b ^ n := by ring

end MainTheorems

end WeakSunflower

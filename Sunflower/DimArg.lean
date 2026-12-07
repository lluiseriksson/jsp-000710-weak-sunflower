import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Pi
import Sunflower.Defs

/-!
# Dimension Counting Argument (Lemmas 1 and 2 of Bucić–He–Lee 2026)

Proves:
- `dim_argument` (Lemma 1): If `f : U^(k'+1) → ℚ` is `(k'+1)`-diagonal on `V ⊆ U` and admits
  a decomposition `f(x_0, ..., x_{k'}) = ∑_{i : Fin k'} ∑_{j : ι} p j (x_{i+1}) * G i j x`
  where each `G i j` is independent of coordinate `i.succ`, then `V.card ≤ Fintype.card ι`.
- `sunflower_tester_isKDiagonal` and `sunflower_dim_bound` (Lemma 2): A sunflower tester `T`
  is `k`-diagonal on every `k`-sunflower-free subset `V ⊆ [D]^n`, yielding `V.card ≤ |ι|`.
-/

namespace WeakSunflower

open scoped BigOperators

/--
Lemma 1 of Bucić–He–Lee (2026), generalized to any finite spanning family `p : ι → U → ℚ`
(no linear independence assumption is required).
-/
theorem dim_argument {k' : ℕ} {U ι : Type*} [Fintype ι] [DecidableEq U]
    (V : Finset U) (f : (Fin (k' + 1) → U) → ℚ)
    (hdiag : IsKDiagonal V f)
    (p : ι → U → ℚ)
    (G : Fin k' → ι → (Fin (k' + 1) → U) → ℚ)
    (hIndep : ∀ i j, IndepOf i.succ (G i j))
    (hDecomp : ∀ x : Fin (k' + 1) → U,
      f x = ∑ i : Fin k', ∑ j : ι, p j (x i.succ) * G i j x) :
    V.card ≤ Fintype.card ι := by
  by_contra hgt
  push Not at hgt
  -- Define the linear map L : (V → ℚ) →ₗ[ℚ] (ι → ℚ), h ↦ (j ↦ ∑ x : V, h x * p j x)
  let L : (↥V → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun h j => ∑ x : ↥V, h x * p j x.1
      map_add' := fun h₁ h₂ => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hfin_lt : Module.finrank ℚ (ι → ℚ) < Module.finrank ℚ (↥V → ℚ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe]
    exact hgt
  have hker_nontriv : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℚ (↥V → ℚ) ≤ Module.finrank ℚ (ι → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨h, hh_ker, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hh_orth : ∀ j : ι, ∑ x : ↥V, h x * p j x.1 = 0 := fun j =>
    congr_fun (LinearMap.mem_ker.mp hh_ker) j
  have hex_a : ∃ a : ↥V, h a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh_ne (funext hall)
  obtain ⟨a, ha_ne⟩ := hex_a
  -- Consider S = ∑ y : Fin k' → ↥V, f (Fin.cons a.1 (fun l => (y l).1)) * ∏ l, h (y l)
  let S : ℚ := ∑ y : Fin k' → ↥V,
    f (Fin.cons a.1 (fun l => (y l).1)) * ∏ l : Fin k', h (y l)
  -- On the one hand, S = 0 via the decomposition and orthogonality of h to each p j
  have hS_zero : S = 0 := by
    dsimp only [S]
    have hstep : ∀ y : Fin k' → ↥V,
        f (Fin.cons a.1 (fun l => (y l).1)) * ∏ l : Fin k', h (y l) =
        ∑ i : Fin k', ∑ j : ι,
          (p j (y i).1 * G i j (Fin.cons a.1 (fun l => (y l).1))) * ∏ l : Fin k', h (y l) := by
      intro y
      rw [hDecomp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.cons_succ]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    -- Reindex y : Fin k' → ↥V via Equiv.piSplitAt i
    rw [← (Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm.sum_comp]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun y' _ => ?_
    -- For fixed y' : ∀ l ≠ i, ↥V, G i j is constant in v : ↥V
    let gConst : ℚ :=
      G i j (Fin.cons a.1 (fun l => ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (a, y') l).1))
    let pConst : ℚ := ∏ l : {l : Fin k' // l ≠ i}, h (y' l)
    have hterm : ∀ v : ↥V,
        (p j ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') i).1 *
          G i j (Fin.cons a.1 (fun l =>
            ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') l).1))) *
          ∏ l : Fin k', h ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') l) =
        (h v * p j v.1) * (gConst * pConst) := by
      intro v
      have h_at_i : (Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') i = v := by
        simp [Equiv.piSplitAt]
      have hG_eq : G i j (Fin.cons a.1 (fun l =>
            ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') l).1)) = gConst := by
        apply hIndep i j
        intro l hl
        revert hl
        refine Fin.cases ?_ ?_ l
        · intro _
          simp only [Fin.cons_zero]
        · intro r hl
          have hr : r ≠ i := fun hri => hl (by rw [hri])
          simp only [Fin.cons_succ]
          congr 1
          simp [Equiv.piSplitAt, hr]
      have hprod_eq :
          ∏ l : Fin k', h ((Equiv.piSplitAt i (fun _ : Fin k' => ↥V)).symm (v, y') l) =
          h v * pConst := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), h_at_i]
        congr 1
        dsimp only [pConst]
        refine Finset.prod_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun l₁ _ l₂ _ h => congrArg Subtype.val h)
          (fun ⟨l, hl⟩ _ => ⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩, rfl⟩)
          (fun l hl => ?_)
        have hne : l ≠ i := (Finset.mem_erase.mp hl).1
        simp [Equiv.piSplitAt, hne]
      rw [h_at_i, hG_eq, hprod_eq]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hh_orth j, zero_mul]
  -- On the other hand, S = f (const a) * h a ^ k' ≠ 0 because f is (k'+1)-diagonal on V
  have hS_eq : S = f (fun _ => a.1) * h a ^ k' := by
    dsimp only [S]
    rw [Finset.sum_eq_single (fun _ : Fin k' => a)]
    · have hcons : Fin.cons a.1 (fun _ : Fin k' => a.1) = (fun _ : Fin (k' + 1) => a.1) := by
        ext l; refine Fin.cases rfl (fun _ => rfl) l
      rw [hcons, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro y _ hy_ne
      have hnot_mono : ¬ IsMonochromatic (Fin.cons a.1 (fun l => (y l).1)) := by
        intro hmono
        apply hy_ne
        ext l
        have h0 := hmono l.succ 0
        simpa only [Fin.cons_succ, Fin.cons_zero] using h0
      have hmem : ∀ l : Fin (k' + 1), (Fin.cons a.1 (fun r => (y r).1) : Fin (k' + 1) → U) l ∈ V := by
        intro l
        cases l using Fin.cases with
        | zero => exact a.2
        | succ r => exact (y r).2
      have hf0 : f (Fin.cons a.1 (fun l => (y l).1)) = 0 := by
        by_contra hne
        exact hnot_mono ((hdiag _ hmem).mp hne)
      rw [hf0, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hf_ne : f (fun _ : Fin (k' + 1) => a.1) ≠ 0 :=
    (hdiag (fun _ => a.1) (fun _ => a.2)).mpr (fun _ _ => rfl)
  have hS_ne : S ≠ 0 := by
    rw [hS_eq]
    exact mul_ne_zero hf_ne (pow_ne_zero k' ha_ne)
  exact hS_ne hS_zero

/--
Lemma 2 (part 1) of Bucić–He–Lee (2026): Any sunflower tester is `k`-diagonal on every
`k`-sunflower-free subset `V ⊆ [D]^n`.
-/
lemma sunflower_tester_isKDiagonal {k D n : ℕ}
    {T : (Fin k → (Fin n → Fin D)) → ℚ} (hT : IsSunflowerTester T)
    {V : Finset (Fin n → Fin D)} (hV : IsVectorSunflowerFree (k := k) V) :
    IsKDiagonal V T := by
  intro x hx
  constructor
  · intro hne
    have hcoord := (hT x).mp hne
    by_cases hinj : Function.Injective x
    · exact absurd ⟨hinj, hcoord⟩ (hV x hx)
    · -- Two indices coincide, so no coordinate can be rainbow; hence every coordinate is monochromatic
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i₀, j₀, heq, hne_ij⟩
      intro i j
      funext r
      rcases hcoord r with hmono | hrain
      · exact hmono i j
      · exact absurd (hrain (congr_fun heq r)) hne_ij
  · intro hmono
    exact (hT x).mpr (fun r => Or.inl (fun i j => congr_fun (hmono i j) r))

/--
Lemma 2 (part 2) of Bucić–He–Lee (2026): A sunflower tester admitting the decomposition
of Lemma 1 bounds every `(k'+1)`-sunflower-free set `V ⊆ [D]^n` by `Fintype.card ι`.
-/
theorem sunflower_dim_bound {k' D n : ℕ} {ι : Type*} [Fintype ι]
    (V : Finset (Fin n → Fin D))
    (hV : IsVectorSunflowerFree (k := k' + 1) V)
    (T : (Fin (k' + 1) → (Fin n → Fin D)) → ℚ)
    (hT : IsSunflowerTester T)
    (p : ι → (Fin n → Fin D) → ℚ)
    (G : Fin k' → ι → (Fin (k' + 1) → (Fin n → Fin D)) → ℚ)
    (hIndep : ∀ i j, IndepOf i.succ (G i j))
    (hDecomp : ∀ x, T x = ∑ i : Fin k', ∑ j : ι, p j (x i.succ) * G i j x) :
    V.card ≤ Fintype.card ι :=
  dim_argument V T (sunflower_tester_isKDiagonal hT hV) p G hIndep hDecomp

end WeakSunflower

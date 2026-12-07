import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Sunflower.Defs
import Sunflower.DimArg
import Sunflower.Interpolation

/-!
# Vector Sunflower Bound (Lemma 4 and Theorem 2 of Bucić–He–Lee 2026)

Proves:
- `vector_sunflower_degree_counting` (Lemma 4): For `k' ≥ 1` and `D ≥ k'`, any
  `(k'+1)`-sunflower-free subset `V ⊆ [D]^n` satisfies
  `V.card ≤ ∑_{s ≤ (1 - 1/k') n} C(n, s) * (D - k')^s * k'^(n - s)`.
- `vector_sunflower_bound` (Theorem 2): For `k ≥ 3`, `D ≥ 1`, `n ≥ 1`, any
  `k`-sunflower-free `V ⊆ [D]^n` satisfies
  `(V.card : ℝ) ≤ ((2 * k) ^ (2 / (k - 1)) * D ^ (1 - 1 / (k - 1))) ^ n`.
-/

namespace WeakSunflower

open scoped BigOperators
open Polynomial

section LagrangeBasis

variable {D : ℕ}

/-- 1D Lagrange basis polynomial on `{0, 1, ..., D - 1} ⊂ ℚ` taking value `1` at `u` and `0` elsewhere. -/
noncomputable def lagrange1D (u : Fin D) : Polynomial ℚ :=
  ∏ w ∈ Finset.univ.erase u,
    C (((u.val : ℚ) - (w.val : ℚ))⁻¹) * (X - C (w.val : ℚ))

lemma lagrange1D_natDegree_lt (u : Fin D) : (lagrange1D u).natDegree < D := by
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (Fin.pos u).ne'
  unfold lagrange1D
  have hle : (∏ w ∈ Finset.univ.erase u,
      C (((u.val : ℚ) - (w.val : ℚ))⁻¹) * (X - C (w.val : ℚ))).natDegree ≤ D - 1 := by
    let f : Fin D → Polynomial ℚ := fun w =>
      C (((u.val : ℚ) - (w.val : ℚ))⁻¹) * (X - C (w.val : ℚ))
    change (∏ w ∈ Finset.univ.erase u, f w).natDegree ≤ D - 1
    refine le_trans (natDegree_prod_le (Finset.univ.erase u) f) ?_
    calc ∑ w ∈ Finset.univ.erase u, (f w).natDegree
        ≤ ∑ _w ∈ Finset.univ.erase u, 1 := by
          refine Finset.sum_le_sum fun w _ =>
            le_trans (natDegree_C_mul_le _ _) (natDegree_X_sub_C_le _)
      _ = (Finset.univ.erase u).card := by simp
      _ = D - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

lemma lagrange1D_eval (u v : Fin D) :
    (lagrange1D u).eval (v.val : ℚ) = if v = u then 1 else 0 := by
  unfold lagrange1D
  rw [eval_prod]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun w hw => ?_
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    have hne : ((v.val : ℚ) - (w.val : ℚ)) ≠ 0 := by
      intro hsub
      have hval : v.val = w.val := by exact_mod_cast sub_eq_zero.mp hsub
      exact (Finset.mem_erase.mp hw).1 (Fin.ext hval.symm)
    exact inv_mul_cancel₀ hne
  · rw [if_neg hvu]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩) ?_
    simp

lemma lagrange1D_sum_coeff (u v : Fin D) :
    ∑ d : Fin D, (lagrange1D u).coeff d.val * (v.val : ℚ) ^ d.val =
      if v = u then 1 else 0 := by
  rw [← lagrange1D_eval u v]
  rw [Polynomial.eval_eq_sum_range' (lagrange1D_natDegree_lt u)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (lagrange1D u).coeff j * (v.val : ℚ) ^ j) D]

end LagrangeBasis

section DegreeCounting

/--
Low-degree monomial exponent set `GoodExp k' D n`: exponent tuples `deg : Fin n → Fin D`
such that at least `n / k'` coordinates have `(deg r).val < k'` (equivalently
`k' * |{r | (deg r).val ≥ k'}| ≤ (k' - 1) * n`).
-/
def GoodExp (k' D n : ℕ) : Finset (Fin n → Fin D) :=
  Finset.univ.filter (fun deg : Fin n → Fin D =>
    n ≤ k' * (Finset.univ.filter (fun r : Fin n => (deg r).val < k')).card)

/-- Monomial representation of any function `F : (Fin (k'+1) → Fin D) → ℚ` independent of `i.succ`. -/
lemma indep_monomial_expansion {k' D : ℕ} (hD : 0 < D) (i : Fin k')
    (F : (Fin (k' + 1) → Fin D) → ℚ) (hF : IndepOf i.succ F) :
    ∃ coeff : ({l : Fin (k' + 1) // l ≠ i.succ} → Fin D) → ℚ,
      ∀ a : Fin (k' + 1) → Fin D,
        F a = ∑ d : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
          coeff d * ∏ l : {l : Fin (k' + 1) // l ≠ i.succ}, ((a l.1).val : ℚ) ^ (d l).val := by
  let zeroD : Fin D := ⟨0, hD⟩
  let extend : ({l : Fin (k' + 1) // l ≠ i.succ} → Fin D) → (Fin (k' + 1) → Fin D) :=
    fun b l => if hl : l = i.succ then zeroD else b ⟨l, hl⟩
  refine ⟨fun d => ∑ b : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
      F (extend b) * ∏ l : {l : Fin (k' + 1) // l ≠ i.succ}, (lagrange1D (b l)).coeff (d l).val, ?_⟩
  intro a
  -- Step 1: express F a via indicator sum over b
  have h1 : F a = ∑ b : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
      F (extend b) * ∏ l : {l : Fin (k' + 1) // l ≠ i.succ},
        if a l.1 = b l then (1 : ℚ) else 0 := by
    let aRest : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D := fun l => a l.1
    rw [Finset.sum_eq_single aRest]
    · have hprod1 : (∏ l : {l : Fin (k' + 1) // l ≠ i.succ},
          if a l.1 = aRest l then (1 : ℚ) else 0) = 1 :=
        Finset.prod_eq_one fun l _ => if_pos rfl
      rw [hprod1, mul_one]
      apply hF
      intro l hl
      simp [extend, hl, aRest]
    · intro b _ hb
      have hex : ∃ l : {l : Fin (k' + 1) // l ≠ i.succ}, a l.1 ≠ b l := by
        by_contra hall
        push Not at hall
        exact hb (funext fun l => (hall l).symm)
      rcases hex with ⟨l, hl⟩
      have hprod0 : (∏ l : {l : Fin (k' + 1) // l ≠ i.succ},
          if a l.1 = b l then (1 : ℚ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)
      rw [hprod0, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Step 2: replace each indicator by Lagrange sum and expand product
  rw [h1]
  have h2 : ∀ b : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
      (∏ l : {l : Fin (k' + 1) // l ≠ i.succ}, if a l.1 = b l then (1 : ℚ) else 0) =
      ∑ d : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
        (∏ l, (lagrange1D (b l)).coeff (d l).val) *
        (∏ l, ((a l.1).val : ℚ) ^ (d l).val) := by
    intro b
    have hrew : ∀ l : {l : Fin (k' + 1) // l ≠ i.succ},
        (if a l.1 = b l then (1 : ℚ) else 0) =
        ∑ d : Fin D, (lagrange1D (b l)).coeff d.val * ((a l.1).val : ℚ) ^ d.val :=
      fun l => (lagrange1D_sum_coeff (b l) (a l.1)).symm
    simp_rw [hrew, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Monomial expansion of `localQ` with every nonzero term having degree `< k'` in some `a_{i+1}`. -/
lemma localQ_monomial_expansion {k' D : ℕ} (hkD : k' ≤ D) (hD : 0 < D) :
    ∃ α : (Fin (k' + 1) → Fin D) → ℚ,
      (∀ d, α d ≠ 0 → ∃ i : Fin k', (d i.succ).val < k') ∧
      (∀ a : Fin (k' + 1) → Fin D,
        localQ a = ∑ d : Fin (k' + 1) → Fin D,
          α d * ∏ l : Fin (k' + 1), ((a l).val : ℚ) ^ (d l).val) := by
  -- For each (i, j), expand interpCoeff i j into monomials independent of i.succ
  have hexp : ∀ (i : Fin k') (j : ℕ),
      ∃ coeff : ({l : Fin (k' + 1) // l ≠ i.succ} → Fin D) → ℚ,
        ∀ a : Fin (k' + 1) → Fin D,
          interpCoeff i j a = ∑ d : {l : Fin (k' + 1) // l ≠ i.succ} → Fin D,
            coeff d * ∏ l : {l : Fin (k' + 1) // l ≠ i.succ}, ((a l.1).val : ℚ) ^ (d l).val :=
    fun i j => indep_monomial_expansion hD i (interpCoeff i j) (interpCoeff_indep i j)
  choose coeff hcoeff using hexp
  -- Assemble global coefficient α d
  let α : (Fin (k' + 1) → Fin D) → ℚ := fun d =>
    ∑ i : Fin k', ∑ j ∈ Finset.range (i.val + 1),
      if (d i.succ).val = j then coeff i j (fun l => d l.1) else 0
  refine ⟨α, ?_, ?_⟩
  · intro d hd
    dsimp only [α] at hd
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    by_cases hdj : (d i.succ).val = j
    · refine ⟨i, ?_⟩
      have hj_lt : j < i.val + 1 := Finset.mem_range.mp hj_mem
      have hi_lt : i.val < k' := i.isLt
      omega
    · rw [if_neg hdj] at hj_ne
      exact absurd rfl hj_ne
  · intro a
    rw [localQ_decomp]
    dsimp only [α]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < D := by
      have h1 : j < i.val + 1 := Finset.mem_range.mp hj
      have h2 : i.val < k' := i.isLt
      omega
    let jFin : Fin D := ⟨j, hj_lt⟩
    rw [hcoeff i j a, Finset.mul_sum]
    -- Reindex d : Fin (k'+1) → Fin D via Equiv.piSplitAt i.succ
    rw [← (Equiv.piSplitAt i.succ (fun _ : Fin (k' + 1) => Fin D)).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single jFin]
    · refine Finset.sum_congr rfl fun dRest _ => ?_
      let d := (Equiv.piSplitAt i.succ (fun _ : Fin (k' + 1) => Fin D)).symm (jFin, dRest)
      have hd_at : d i.succ = jFin := by simp [d, Equiv.piSplitAt]
      have hd_rest : (fun l : {l : Fin (k' + 1) // l ≠ i.succ} => d l.1) = dRest := by
        ext l; simp [d, Equiv.piSplitAt, l.2]
      have hprod :
          (∏ l : Fin (k' + 1), ((a l).val : ℚ) ^ (d l).val) =
          ((a i.succ).val : ℚ) ^ j *
            ∏ l : {l : Fin (k' + 1) // l ≠ i.succ}, ((a l.1).val : ℚ) ^ (dRest l).val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.succ), hd_at]
        congr 1
        refine Finset.prod_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun l₁ _ l₂ _ h => congrArg Subtype.val h)
          (fun ⟨l, hl⟩ _ => ⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩, rfl⟩)
          (fun l hl => ?_)
        have hne : l ≠ i.succ := (Finset.mem_erase.mp hl).1
        simp [d, Equiv.piSplitAt, hne]
      rw [if_pos (congrArg Fin.val hd_at), hd_rest, hprod]
      ring
    · intro v _ hv
      refine Finset.sum_eq_zero fun dRest _ => ?_
      have hv_ne : (((Equiv.piSplitAt i.succ (fun _ : Fin (k' + 1) => Fin D)).symm (v, dRest) i.succ).val) ≠ j := by
        simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk]
        intro hval
        exact hv (Fin.ext hval)
      rw [if_neg hv_ne, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Global sunflower tester `T(x) = ∏ r : Fin n, localQ (fun l => x l r)`. -/
noncomputable def globalTester {k' D n : ℕ} (x : Fin (k' + 1) → (Fin n → Fin D)) : ℚ :=
  ∏ r : Fin n, localQ (fun l => x l r)

lemma globalTester_isSunflowerTester {k' D n : ℕ} (hk' : 1 ≤ k') :
    IsSunflowerTester (globalTester (k' := k') (D := D) (n := n)) := by
  intro x
  unfold globalTester
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h r
    exact (localQ_ne_zero_iff hk' (fun l => x l r)).mp (h r (Finset.mem_univ r))
  · intro h r _
    exact (localQ_ne_zero_iff hk' (fun l => x l r)).mpr (h r)

/--
Pigeonhole principle on `Fin k'`: if `idx : Fin n → Fin k'`, some fiber has size `≥ n / k'`.
-/
lemma exists_large_fiber {k' n : ℕ} (hk' : 1 ≤ k') (idx : Fin n → Fin k') :
    ∃ i : Fin k', n ≤ k' * (Finset.univ.filter (fun r : Fin n => idx r = i)).card := by
  by_contra hall
  push Not at hall
  have hsum : ∑ i : Fin k', k' * (Finset.univ.filter (fun r : Fin n => idx r = i)).card <
      ∑ _i : Fin k', n := by
    refine Finset.sum_lt_sum_of_nonempty ?_ (fun i _ => hall i)
    exact ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hpart : ∑ i : Fin k', (Finset.univ.filter (fun r : Fin n => idx r = i)).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin k'))) (f := idx) (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using h.symm
  rw [hpart] at hsum
  omega

/--
Bounding a `(k'+1)`-sunflower-free subset `V ⊆ [D]^n` by `(GoodExp k' D n).card`.
-/
theorem vector_sunflower_le_goodExp {k' D n : ℕ} (hk' : 1 ≤ k') (hkD : k' ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : IsVectorSunflowerFree (k := k' + 1) V) :
    V.card ≤ (GoodExp k' D n).card := by
  have hD : 0 < D := lt_of_lt_of_le hk' hkD
  obtain ⟨α, hα_supp, hα_eq⟩ := localQ_monomial_expansion (k' := k') (D := D) hkD hD
  -- For every exponent matrix e : Fin n → (Fin (k'+1) → Fin D) with nonzero weight,
  -- pigeonhole produces an index i : Fin k' such that (fun r => e r i.succ) ∈ GoodExp k' D n.
  have hgood : ∀ e : Fin n → (Fin (k' + 1) → Fin D),
      (∏ r : Fin n, α (e r)) ≠ 0 →
      ∃ i : Fin k', (fun r => e r i.succ) ∈ GoodExp k' D n := by
    intro e he
    have hall : ∀ r : Fin n, ∃ i : Fin k', (e r i.succ).val < k' := fun r =>
      hα_supp (e r) ((Finset.prod_ne_zero_iff.mp he) r (Finset.mem_univ r))
    choose idx hidx using hall
    obtain ⟨i, hi⟩ := exists_large_fiber hk' idx
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    calc n ≤ k' * (Finset.univ.filter (fun r : Fin n => idx r = i)).card := hi
      _ ≤ k' * (Finset.univ.filter (fun r : Fin n => (e r i.succ).val < k')).card := by
          refine Nat.mul_le_mul_left k' (Finset.card_le_card ?_)
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [← hr]
          exact hidx r
  -- Define chosenIdx e : Fin k' for nonzero-weight e (defaulting to ⟨0, hk'⟩ otherwise)
  let chosenIdx : (Fin n → (Fin (k' + 1) → Fin D)) → Fin k' := fun e =>
    if h : (∏ r : Fin n, α (e r)) ≠ 0 then Classical.choose (hgood e h) else ⟨0, hk'⟩
  have hchosen_mem : ∀ e : Fin n → (Fin (k' + 1) → Fin D), (∏ r : Fin n, α (e r)) ≠ 0 →
      (fun r => e r (chosenIdx e).succ) ∈ GoodExp k' D n := by
    intro e he
    dsimp only [chosenIdx]
    rw [dif_pos he]
    exact Classical.choose_spec (hgood e he)
  -- Basis family p : ↥(GoodExp k' D n) → (Fin n → Fin D) → ℚ
  let p : ↥(GoodExp k' D n) → (Fin n → Fin D) → ℚ := fun deg v =>
    ∏ r : Fin n, ((v r).val : ℚ) ^ (deg.1 r).val
  -- Cofactor functions G i deg x
  let G : Fin k' → ↥(GoodExp k' D n) → (Fin (k' + 1) → (Fin n → Fin D)) → ℚ :=
    fun i deg x =>
      ∑ e : Fin n → (Fin (k' + 1) → Fin D),
        if (∏ r : Fin n, α (e r)) ≠ 0 ∧ chosenIdx e = i ∧ (fun r => e r i.succ) = deg.1 then
          (∏ r : Fin n, α (e r)) *
            ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val
        else 0
  have hIndep : ∀ i deg, IndepOf i.succ (G i deg) := by
    intro i deg x y hxy
    dsimp only [G]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne : l ≠ i.succ := (Finset.mem_erase.mp hl).1
      rw [hxy l hne]
    · rfl
  have hDecomp : ∀ x : Fin (k' + 1) → (Fin n → Fin D),
      globalTester x = ∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n), p deg (x i.succ) * G i deg x := by
    intro x
    unfold globalTester
    simp_rw [hα_eq, Fintype.prod_sum]
    have hprod_split : ∀ e : Fin n → (Fin (k' + 1) → Fin D),
        (∏ r : Fin n, α (e r) * ∏ l : Fin (k' + 1), ((x l r).val : ℚ) ^ (e r l).val) =
        (∏ r : Fin n, α (e r)) *
          ∏ l : Fin (k' + 1), ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val := by
      intro e
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [hprod_split]
    -- Expand RHS and swap sums to match each e
    have hrhs' :
        (∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n), p deg (x i.succ) * G i deg x) =
        ∑ e : Fin n → (Fin (k' + 1) → Fin D),
          ∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n),
            if (∏ r : Fin n, α (e r)) ≠ 0 ∧ chosenIdx e = i ∧ (fun r => e r i.succ) = deg.1 then
              p deg (x i.succ) * ((∏ r : Fin n, α (e r)) *
                ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val)
            else 0 := by
      calc (∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n), p deg (x i.succ) * G i deg x)
          = ∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n), ∑ e : Fin n → (Fin (k' + 1) → Fin D),
              if (∏ r : Fin n, α (e r)) ≠ 0 ∧ chosenIdx e = i ∧ (fun r => e r i.succ) = deg.1 then
                p deg (x i.succ) * ((∏ r : Fin n, α (e r)) *
                  ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val)
              else 0 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun deg _ => ?_
                dsimp only [G]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        _ = ∑ i : Fin k', ∑ e : Fin n → (Fin (k' + 1) → Fin D), ∑ deg : ↥(GoodExp k' D n),
              if (∏ r : Fin n, α (e r)) ≠ 0 ∧ chosenIdx e = i ∧ (fun r => e r i.succ) = deg.1 then
                p deg (x i.succ) * ((∏ r : Fin n, α (e r)) *
                  ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val)
              else 0 := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ e : Fin n → (Fin (k' + 1) → Fin D), ∑ i : Fin k', ∑ deg : ↥(GoodExp k' D n),
              if (∏ r : Fin n, α (e r)) ≠ 0 ∧ chosenIdx e = i ∧ (fun r => e r i.succ) = deg.1 then
                p deg (x i.succ) * ((∏ r : Fin n, α (e r)) *
                  ∏ l ∈ Finset.univ.erase i.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val)
              else 0 := Finset.sum_comm
    rw [hrhs']
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : (∏ r : Fin n, α (e r)) = 0
    · rw [he, zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun deg _ => ?_
      simp
    · symm
      let i₀ := chosenIdx e
      let deg₀ : ↥(GoodExp k' D n) := ⟨fun r => e r i₀.succ, hchosen_mem e he⟩
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single deg₀]
        · rw [if_pos ⟨he, rfl, rfl⟩]
          dsimp only [p, deg₀]
          have hfac :
              (∏ l : Fin (k' + 1), ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val) =
              (∏ r : Fin n, ((x i₀.succ r).val : ℚ) ^ (e r i₀.succ).val) *
              (∏ l ∈ Finset.univ.erase i₀.succ, ∏ r : Fin n, ((x l r).val : ℚ) ^ (e r l).val) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀.succ)).symm
          rw [hfac]
          ring
        · intro deg _ hdeg
          rw [if_neg]
          intro ⟨_, _, hEq⟩
          exact hdeg (Subtype.ext hEq.symm)
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro i _ hi
        refine Finset.sum_eq_zero fun deg _ => ?_
        rw [if_neg]
        intro ⟨_, hEq, _⟩
        exact hi hEq.symm
      · intro habs; exact absurd (Finset.mem_univ _) habs
  have hle := sunflower_dim_bound V hV globalTester (globalTester_isSunflowerTester hk') p G hIndep hDecomp
  simpa only [Fintype.card_coe] using hle

/--
Exact count of `GoodExp k' D n` (Lemma 4 of Bucić–He–Lee 2026).
-/
lemma card_goodExp {k' D n : ℕ} (hk' : 1 ≤ k') (hkD : k' ≤ D) :
    (GoodExp k' D n).card =
      ∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
        Nat.choose n s * (D - k') ^ s * k' ^ (n - s) := by
  -- For each S : Finset (Fin n), count exponent tuples whose high-degree set equals S
  let highSet : (Fin n → Fin D) → Finset (Fin n) := fun deg =>
    Finset.univ.filter (fun r : Fin n => k' ≤ (deg r).val)
  have hmem_iff : ∀ deg : Fin n → Fin D,
      deg ∈ GoodExp k' D n ↔ k' * (highSet deg).card ≤ (k' - 1) * n := by
    intro deg
    unfold GoodExp highSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcomp :
        (Finset.univ.filter (fun r : Fin n => (deg r).val < k')).card +
        (Finset.univ.filter (fun r : Fin n => k' ≤ (deg r).val)).card = n := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun r : Fin n => (deg r).val < k')
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h
      exact h
    have h1 : k' * (Finset.univ.filter (fun r : Fin n => (deg r).val < k')).card +
        k' * (Finset.univ.filter (fun r : Fin n => k' ≤ (deg r).val)).card = k' * n := by
      rw [← mul_add, hcomp]
    have h2 : (k' - 1) * n + n = k' * n := by
      cases k' with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  -- Partition GoodExp by highSet
  let goodSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => k' * S.card ≤ (k' - 1) * n)
  have hpart1 : (GoodExp k' D n).card =
      ∑ S ∈ goodSets, (Finset.univ.filter (fun deg : Fin n → Fin D => highSet deg = S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := highSet) (t := goodSets)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      congr 1
      ext deg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
      constructor
      · intro ⟨_, hEq⟩; exact hEq
      · intro hEq
        rw [hEq]
        exact ⟨(Finset.mem_filter.mp hS).2, rfl⟩
    · intro deg hdeg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff deg).mp hdeg⟩
  -- For each S, count tuples with highSet deg = S
  have hfiber_card : ∀ S : Finset (Fin n),
      (Finset.univ.filter (fun deg : Fin n → Fin D => highSet deg = S)).card =
        (D - k') ^ S.card * k' ^ (n - S.card) := by
    intro S
    let A : Fin n → Finset (Fin D) := fun r =>
      if r ∈ S then Finset.univ.filter (fun a : Fin D => k' ≤ a.val)
      else Finset.univ.filter (fun a : Fin D => a.val < k')
    have heq_set : Finset.univ.filter (fun deg : Fin n → Fin D => highSet deg = S) =
        Fintype.piFinset A := by
      ext deg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A, highSet]
      constructor
      · intro hEq r
        by_cases hr : r ∈ S
        · rw [if_pos hr]
          have : r ∈ Finset.univ.filter (fun r : Fin n => k' ≤ (deg r).val) := hEq ▸ hr
          simpa using this
        · rw [if_neg hr]
          have : r ∉ Finset.univ.filter (fun r : Fin n => k' ≤ (deg r).val) := hEq ▸ hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          simpa using this
      · intro h
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hr := h r
        by_cases hm : r ∈ S
        · rw [if_pos hm] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨fun _ => hm, fun _ => hr⟩
        · rw [if_neg hm] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨fun hle => absurd hle (not_le.mpr hr), fun h' => absurd h' hm⟩
    rw [heq_set, Fintype.card_piFinset]
    have hcard_lt : (Finset.univ.filter (fun a : Fin D => a.val < k')).card = k' := by
      have hinj : (Finset.univ : Finset (Fin k')).image (fun a : Fin k' => (⟨a.val, lt_of_lt_of_le a.isLt hkD⟩ : Fin D)) =
          Finset.univ.filter (fun a : Fin D => a.val < k') := by
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨b, rfl⟩; exact b.isLt
        · intro ha; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      rw [← hinj, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hcard_ge : (Finset.univ.filter (fun a : Fin D => k' ≤ a.val)).card = D - k' := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin D))) (p := fun a : Fin D => a.val < k')
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h
      rw [hcard_lt] at h
      omega
    have hprod_val : (∏ r : Fin n, (A r).card) =
        (∏ r ∈ S, (D - k')) * (∏ r ∈ Finset.univ \ S, k') := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r hr => ?_
        simp [A, hr, hcard_ge]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hnot : r ∉ S := (Finset.mem_sdiff.mp hr).2
        simp [A, hnot, hcard_lt]
    rw [hprod_val, Finset.prod_const, Finset.prod_const]
    have hsdiff : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hsdiff]
  rw [hpart1]
  simp_rw [hfiber_card]
  -- Group goodSets by s = S.card
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n))]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hfilt : goodSets.filter (fun S => S.card = s) = Finset.powersetCard s Finset.univ := by
      ext S
      simp only [Finset.mem_filter, goodSets, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · intro ⟨_, hEq⟩; exact hEq
      · intro hEq
        rw [hEq]
        exact ⟨(Finset.mem_filter.mp hs).2, rfl⟩
    rw [hfilt]
    have hconst : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
        (D - k') ^ S.card * k' ^ (n - S.card) = (D - k') ^ s * k' ^ (n - s) := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_range, goodSets, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), hS⟩

/-- Lemma 4 of Bucić–He–Lee (2026). -/
theorem vector_sunflower_degree_counting {k' D n : ℕ} (hk' : 1 ≤ k') (hkD : k' ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : IsVectorSunflowerFree (k := k' + 1) V) :
    V.card ≤
      ∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
        Nat.choose n s * (D - k') ^ s * k' ^ (n - s) := by
  rw [← card_goodExp hk' hkD]
  exact vector_sunflower_le_goodExp hk' hkD V hV

/--
Theorem 2 of Bucić–He–Lee (2026):
For `k ≥ 3`, `D ≥ 1`, `n ≥ 1`, any `k`-sunflower-free subset `V ⊆ [D]^n` satisfies
`V.card ≤ ((2 * k) ^ (2 / (k - 1)) * D ^ (1 - 1 / (k - 1))) ^ n`.
-/
theorem vector_sunflower_bound {k D n : ℕ} (hk : 3 ≤ k) (hD : 1 ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : IsVectorSunflowerFree (k := k) V) :
    (V.card : ℝ) ≤
      (((2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1))) * (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1))) ^ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have h2k_sq : (2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1)) = (4 * (k : ℝ) ^ 2) ^ (1 / ((k : ℝ) - 1)) := by
    have h4 : 4 * (k : ℝ) ^ 2 = (2 * (k : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    rw [h4, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hbase_eq :
      ((2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1))) * (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) =
      (4 * (k : ℝ) ^ 2 / (D : ℝ)) ^ (1 / ((k : ℝ) - 1)) * (D : ℝ) := by
    rw [h2k_sq, Real.div_rpow (by positivity) hD_pos.le]
    have hD_split : (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) =
        (D : ℝ) / (D : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
      rw [Real.rpow_sub hD_pos, Real.rpow_one]
    rw [hD_split]
    ring
  rw [hbase_eq]
  -- Case 1: D ≤ 4 * k^2 (trivial bound V.card ≤ D^n)
  by_cases hD_small : D ≤ 4 * k ^ 2
  · have htriv : (V.card : ℝ) ≤ (D : ℝ) ^ n := by
      have h1 : V.card ≤ Fintype.card (Fin n → Fin D) := Finset.card_le_univ V
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hge1 : (1 : ℝ) ≤ (4 * (k : ℝ) ^ 2 / (D : ℝ)) ^ (1 / ((k : ℝ) - 1)) := by
      apply Real.one_le_rpow
      · rw [one_le_div hD_pos]
        exact_mod_cast hD_small
      · positivity
    have hmul : (D : ℝ) ≤ (4 * (k : ℝ) ^ 2 / (D : ℝ)) ^ (1 / ((k : ℝ) - 1)) * (D : ℝ) := by
      nlinarith
    exact le_trans htriv (pow_le_pow_left₀ hD_pos.le hmul n)
  -- Case 2: 4 * k^2 < D (elementary exponential Markov bound on Lemma 4)
  push Not at hD_small
  let k' : ℕ := k - 1
  have hk'_eq : k' + 1 = k := Nat.sub_add_cancel (by omega)
  have hk'_ge2 : 2 ≤ k' := by omega
  have hk'_ge1 : 1 ≤ k' := by omega
  have hk'_real : (k' : ℝ) = (k : ℝ) - 1 := by
    simp only [k']
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by rw [hk'_real]; exact hk1_pos
  have hkD : k' ≤ D := by
    have : k' ≤ 4 * k ^ 2 := by nlinarith
    omega
  -- Apply Lemma 4
  have hV' : IsVectorSunflowerFree (k := k' + 1) V := by
    rw [hk'_eq]; exact hV
  have hdeg := vector_sunflower_degree_counting hk'_ge1 hkD V hV'
  have hdeg_real : (V.card : ℝ) ≤
      ∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
        (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s) := by
    exact_mod_cast hdeg
  -- Elementary Markov parameter t = D / k'^2 > 1
  let t : ℝ := (D : ℝ) / ((k' : ℝ) ^ 2)
  have ht_gt1 : 1 < t := by
    dsimp only [t]
    rw [one_lt_div (by positivity)]
    have hk'sq : k' ^ 2 < D := by nlinarith
    exact_mod_cast hk'sq
  have ht_pos : 0 < t := by linarith
  have ht_pow_pos : 0 < t ^ ((n : ℝ) / (k' : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  -- Step A: t^(n / k') * sum ≤ (D * (1 + 1 / k'))^n
  have hmarkov :
      t ^ ((n : ℝ) / (k' : ℝ)) *
        (∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
          (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s)) ≤
      ((D : ℝ) * (1 + 1 / (k' : ℝ))) ^ n := by
    rw [Finset.mul_sum]
    have hterm_le : ∀ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
        t ^ ((n : ℝ) / (k' : ℝ)) *
          ((Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s)) ≤
        (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (t * (k' : ℝ)) ^ (n - s) := by
      intro s hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
      have hks : k' * s ≤ (k' - 1) * n := (Finset.mem_filter.mp hs).2
      have hns : n ≤ k' * (n - s) := by
        have h1 : k' * (n - s) + k' * s = k' * n := by
          rw [← mul_add, Nat.sub_add_cancel hs_le]
        have h2 : (k' - 1) * n + n = k' * n := by
          have hk'1 : k' - 1 + 1 = k' := Nat.sub_add_cancel hk'_ge1
          calc (k' - 1) * n + n = (k' - 1 + 1) * n := by ring
            _ = k' * n := by rw [hk'1]
        linarith
      have hexp_le : (n : ℝ) / (k' : ℝ) ≤ ((n - s : ℕ) : ℝ) := by
        rw [div_le_iff₀ hk'_pos]
        have hns_r : (n : ℝ) ≤ (k' : ℝ) * ((n - s : ℕ) : ℝ) := by exact_mod_cast hns
        linarith
      have hpow_le : t ^ ((n : ℝ) / (k' : ℝ)) ≤ t ^ (n - s) := by
        rw [← Real.rpow_natCast t (n - s)]
        exact Real.rpow_le_rpow_of_exponent_le ht_gt1.le hexp_le
      rw [mul_pow]
      have hnonneg : 0 ≤ (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s) := by
        positivity
      calc t ^ ((n : ℝ) / (k' : ℝ)) *
            ((Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s))
          ≤ t ^ (n - s) *
            ((Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s)) :=
            mul_le_mul_of_nonneg_right hpow_le hnonneg
        _ = (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (t ^ (n - s) * (k' : ℝ) ^ (n - s)) := by
            ring
    calc ∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
            t ^ ((n : ℝ) / (k' : ℝ)) *
              ((Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (k' : ℝ) ^ (n - s))
        ≤ ∑ s ∈ (Finset.range (n + 1)).filter (fun s => k' * s ≤ (k' - 1) * n),
            (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (t * (k' : ℝ)) ^ (n - s) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ s ∈ Finset.range (n + 1),
            (Nat.choose n s : ℝ) * ((D - k' : ℕ) : ℝ) ^ s * (t * (k' : ℝ)) ^ (n - s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => ?_
          positivity
      _ = (((D - k' : ℕ) : ℝ) + t * (k' : ℝ)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((D : ℝ) * (1 + 1 / (k' : ℝ))) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have hsub : ((D - k' : ℕ) : ℝ) = (D : ℝ) - (k' : ℝ) := by
            rw [Nat.cast_sub hkD]
          have htk : t * (k' : ℝ) = (D : ℝ) / (k' : ℝ) := by
            dsimp only [t]
            field_simp [hk'_pos.ne']
          rw [hsub, htk]
          have : (D : ℝ) * (1 + 1 / (k' : ℝ)) = (D : ℝ) + (D : ℝ) / (k' : ℝ) := by ring
          linarith
  -- Step B: 1 + 1 / k' ≤ 4 ^ (1 / k')
  have h1_le_4 : 1 + 1 / (k' : ℝ) ≤ (4 : ℝ) ^ (1 / (k' : ℝ)) := by
    have hexp1 : 1 + 1 / (k' : ℝ) ≤ Real.exp (1 / (k' : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k' : ℝ))]
    have hexp2 : Real.exp (1 / (k' : ℝ)) ≤ (4 : ℝ) ^ (1 / (k' : ℝ)) := by
      have he_lt4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (1 / (k' : ℝ))
          = (Real.exp 1) ^ (1 / (k' : ℝ)) := by
              rw [← Real.exp_mul, one_mul]
        _ ≤ (4 : ℝ) ^ (1 / (k' : ℝ)) :=
              Real.rpow_le_rpow (Real.exp_pos 1).le he_lt4 (by positivity)
    exact le_trans hexp1 hexp2
  -- Step C: combine and divide by t ^ (n / k')
  have hV_mul : t ^ ((n : ℝ) / (k' : ℝ)) * (V.card : ℝ) ≤ ((D : ℝ) * (1 + 1 / (k' : ℝ))) ^ n :=
    le_trans (mul_le_mul_of_nonneg_left hdeg_real ht_pow_pos.le) hmarkov
  have hV_div : (V.card : ℝ) ≤ ((D : ℝ) * (1 + 1 / (k' : ℝ))) ^ n / t ^ ((n : ℝ) / (k' : ℝ)) := by
    rw [le_div_iff₀ ht_pow_pos, mul_comm]
    exact hV_mul
  have ht_split : t ^ ((n : ℝ) / (k' : ℝ)) = (t ^ (1 / (k' : ℝ))) ^ n := by
    rw [← Real.rpow_natCast (t ^ (1 / (k' : ℝ))) n, ← Real.rpow_mul ht_pos.le]
    congr 1; ring
  rw [ht_split, ← div_pow] at hV_div
  refine le_trans hV_div (pow_le_pow_left₀ (by positivity) ?_ n)
  -- Show (D * (1 + 1 / k')) / t^(1 / k') ≤ (4 * k^2 / D)^(1 / (k - 1)) * D
  rw [← hk'_real]
  have ht_inv : ((t ^ (1 / (k' : ℝ)))⁻¹) = ((k' : ℝ) ^ 2 / (D : ℝ)) ^ (1 / (k' : ℝ)) := by
    dsimp only [t]
    rw [← Real.inv_rpow (by positivity), inv_div]
  calc ((D : ℝ) * (1 + 1 / (k' : ℝ))) / t ^ (1 / (k' : ℝ))
      = (1 + 1 / (k' : ℝ)) * (t ^ (1 / (k' : ℝ)))⁻¹ * (D : ℝ) := by ring
    _ ≤ (4 : ℝ) ^ (1 / (k' : ℝ)) * ((k' : ℝ) ^ 2 / (D : ℝ)) ^ (1 / (k' : ℝ)) * (D : ℝ) := by
        rw [ht_inv]
        refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
        exact mul_le_mul_of_nonneg_right h1_le_4 (by positivity)
    _ = (4 * (k' : ℝ) ^ 2 / (D : ℝ)) ^ (1 / (k' : ℝ)) * (D : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; ring
    _ ≤ (4 * (k : ℝ) ^ 2 / (D : ℝ)) ^ (1 / (k' : ℝ)) * (D : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        have hk'_le_k : (k' : ℝ) ≤ (k : ℝ) := by linarith
        nlinarith

end DegreeCounting

end WeakSunflower

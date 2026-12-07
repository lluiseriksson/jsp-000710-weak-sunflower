import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Sunflower.Defs

/-!
# Successive Interpolation Lemma (Lemma 3 of Bucić–He–Lee 2026)

Constructs a local function `q_c : ([D])^(k'+1) → ℚ` that equals `1` on monochromatic tuples,
is nonzero on rainbow tuples, vanishes elsewhere, and admits the low-degree decomposition
`q_c(a) = ∑_{i : Fin k'} ∑_{j < i.val + 1} (a_{i+1})^j * F_{i, j}(a)`,
where each `F_{i, j}` is independent of `a_{i+1}`.
-/

namespace WeakSunflower

open scoped BigOperators
open Polynomial

section Interpolation

variable {k' D : ℕ}

/-- Point indicator `e_{a₀}(t) = 1` if `t = a₀`, else `0`. -/
def ptInd (a0 t : Fin D) : ℚ :=
  if t = a0 then 1 else 0

/-- Tail product `Δ h a = ∏_{i ≥ h} e_{a₀}(a_{i+1})`. -/
def tailDelta (h : ℕ) (a : Fin (k' + 1) → Fin D) : ℚ :=
  ∏ i : Fin k', if h ≤ i.val then ptInd (a 0) (a i.succ) else 1

/-- Prefix rainbow predicate: entries `a 0, ..., a h` are pairwise distinct. -/
def PrefixRainbow (h : ℕ) (a : Fin (k' + 1) → Fin D) : Prop :=
  ∀ u v : Fin (k' + 1), u.val ≤ h → v.val ≤ h → a u = a v → u = v

noncomputable instance instDecidablePrefixRainbow (h : ℕ) (a : Fin (k' + 1) → Fin D) :
    Decidable (PrefixRainbow h a) :=
  Classical.propDecidable _

lemma prefixRainbow_zero (a : Fin (k' + 1) → Fin D) : PrefixRainbow 0 a := by
  intro u v hu hv _
  ext; omega

lemma prefixRainbow_full_iff (a : Fin (k' + 1) → Fin D) :
    PrefixRainbow k' a ↔ IsRainbow a := by
  constructor
  · intro h u v huv
    exact h u v (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt) huv
  · intro h u v _ _ huv
    exact h huv

lemma prefixRainbow_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {a : Fin (k' + 1) → Fin D}
    (h : PrefixRainbow h₂ a) : PrefixRainbow h₁ a :=
  fun u v hu hv huv => h u v (le_trans hu hle) (le_trans hv hle) huv

lemma tailDelta_zero (a : Fin (k' + 1) → Fin D) :
    tailDelta 0 a = ∏ i : Fin k', ptInd (a 0) (a i.succ) := by
  unfold tailDelta
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

lemma tailDelta_full (a : Fin (k' + 1) → Fin D) : tailDelta k' a = 1 := by
  unfold tailDelta
  refine Finset.prod_eq_one fun i _ => ?_
  have hlt : ¬ k' ≤ i.val := not_le.mpr i.isLt
  simp [hlt]

lemma tailDelta_step (h : Fin k') (a : Fin (k' + 1) → Fin D) :
    tailDelta h.val a = ptInd (a 0) (a h.succ) * tailDelta (h.val + 1) a := by
  unfold tailDelta
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
  rw [if_pos (le_refl h.val)]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
  have hnot : ¬ (h.val + 1 ≤ h.val) := by omega
  rw [if_neg hnot, one_mul]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i.val ≠ h.val := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
  by_cases hle : h.val ≤ i.val
  · have hle' : h.val + 1 ≤ i.val := by omega
    rw [if_pos hle, if_pos hle']
  · have hle' : ¬ h.val + 1 ≤ i.val := by omega
    rw [if_neg hle, if_neg hle']

lemma tailDelta_zero_of_mono {a : Fin (k' + 1) → Fin D} (hmono : IsMonochromatic a) :
    tailDelta 0 a = 1 := by
  rw [tailDelta_zero]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [ptInd, hmono i.succ 0]

lemma tailDelta_zero_of_not_mono {a : Fin (k' + 1) → Fin D} (hmono : ¬ IsMonochromatic a) :
    tailDelta 0 a = 0 := by
  rw [tailDelta_zero]
  have hex : ∃ i : Fin k', a i.succ ≠ a 0 := by
    by_contra hall
    push Not at hall
    apply hmono
    intro u v
    have hu : a u = a 0 := Fin.cases rfl hall u
    have hv : a v = a 0 := Fin.cases rfl hall v
    rw [hu, hv]
  rcases hex with ⟨i, hi⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [ptInd, hi]

/--
Interpolating polynomial `P_h(a_0, ..., a_{h}; t)` of degree at most `h` in `t`,
agreeing with `ptInd (a 0)` on `{a 0, ..., a h}` when `(a 0, ..., a h)` is rainbow.
-/
noncomputable def interpPoly (h : Fin k') (a : Fin (k' + 1) → Fin D) : Polynomial ℚ :=
  if PrefixRainbow h.val a then
    ∏ l : Fin h.val,
      C (((a 0).val : ℚ) - ((a ⟨l.val + 1, by omega⟩).val : ℚ))⁻¹ *
        (X - C ((a ⟨l.val + 1, by omega⟩).val : ℚ))
  else 0

lemma interpPoly_indep (h : Fin k') (a b : Fin (k' + 1) → Fin D)
    (hab : ∀ u : Fin (k' + 1), u.val ≤ h.val → a u = b u) :
    interpPoly h a = interpPoly h b := by
  have hpr : PrefixRainbow h.val a ↔ PrefixRainbow h.val b := by
    constructor <;> intro hp u v hu hv huv
    · exact hp u v hu hv (by rw [hab u hu, hab v hv]; exact huv)
    · exact hp u v hu hv (by rw [← hab u hu, ← hab v hv]; exact huv)
  unfold interpPoly
  by_cases hpa : PrefixRainbow h.val a
  · rw [if_pos hpa, if_pos (hpr.mp hpa)]
    refine Finset.prod_congr rfl fun l _ => ?_
    have h0 : a 0 = b 0 := hab 0 (Nat.zero_le _)
    have hl : a ⟨l.val + 1, by omega⟩ = b ⟨l.val + 1, by omega⟩ :=
      hab ⟨l.val + 1, by omega⟩ (by exact l.isLt)
    rw [h0, hl]
  · rw [if_neg hpa, if_neg (mt hpr.mpr hpa)]

lemma interpPoly_natDegree_le (h : Fin k') (a : Fin (k' + 1) → Fin D) :
    (interpPoly h a).natDegree ≤ h.val := by
  unfold interpPoly
  split_ifs
  · let f : Fin h.val → Polynomial ℚ := fun l =>
      C (((a 0).val : ℚ) - ((a ⟨l.val + 1, by omega⟩).val : ℚ))⁻¹ *
        (X - C ((a ⟨l.val + 1, by omega⟩).val : ℚ))
    change (∏ l : Fin h.val, f l).natDegree ≤ h.val
    refine le_trans (natDegree_prod_le Finset.univ f) ?_
    calc ∑ l : Fin h.val, (f l).natDegree
        ≤ ∑ _l : Fin h.val, 1 := by
          refine Finset.sum_le_sum fun l _ =>
            le_trans (natDegree_C_mul_le _ _) (natDegree_X_sub_C_le _)
      _ = h.val := by simp
  · simp

lemma interpPoly_eval_at_zero {h : Fin k'} {a : Fin (k' + 1) → Fin D}
    (hpr : PrefixRainbow h.val a) :
    (interpPoly h a).eval ((a 0).val : ℚ) = 1 := by
  unfold interpPoly
  rw [if_pos hpr, eval_prod]
  refine Finset.prod_eq_one fun l _ => ?_
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  have hne : ((a 0).val : ℚ) - ((a ⟨l.val + 1, by omega⟩).val : ℚ) ≠ 0 := by
    intro hsub
    have hval : (a 0).val = (a ⟨l.val + 1, by omega⟩).val := by
      exact_mod_cast sub_eq_zero.mp hsub
    have hfin : a 0 = a ⟨l.val + 1, by omega⟩ := Fin.ext hval
    have heq := hpr 0 ⟨l.val + 1, by omega⟩ (Nat.zero_le _) l.isLt hfin
    have : (0 : ℕ) = l.val + 1 := congrArg Fin.val heq
    omega
  exact inv_mul_cancel₀ hne

lemma interpPoly_eval_at_prev {h : Fin k'} {a : Fin (k' + 1) → Fin D}
    (hpr : PrefixRainbow h.val a) (l₀ : Fin h.val) :
    (interpPoly h a).eval ((a ⟨l₀.val + 1, by omega⟩).val : ℚ) = 0 := by
  unfold interpPoly
  rw [if_pos hpr, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  simp

lemma interpPoly_eval_ne_zero_of_fresh {h : Fin k'} {a : Fin (k' + 1) → Fin D}
    (hpr : PrefixRainbow h.val a)
    (hfresh : ∀ u : Fin (k' + 1), u.val ≤ h.val → a h.succ ≠ a u) :
    (interpPoly h a).eval ((a h.succ).val : ℚ) ≠ 0 := by
  unfold interpPoly
  rw [if_pos hpr, eval_prod, Finset.prod_ne_zero_iff]
  intro l _
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  refine mul_ne_zero (inv_ne_zero ?_) ?_
  · intro hsub
    have hval : (a 0).val = (a ⟨l.val + 1, by omega⟩).val := by
      exact_mod_cast sub_eq_zero.mp hsub
    have heq := hpr 0 ⟨l.val + 1, by omega⟩ (Nat.zero_le _) l.isLt (Fin.ext hval)
    have : (0 : ℕ) = l.val + 1 := congrArg Fin.val heq
    omega
  · intro hsub
    have hval : (a h.succ).val = (a ⟨l.val + 1, by omega⟩).val := by
      exact_mod_cast sub_eq_zero.mp hsub
    exact hfresh ⟨l.val + 1, by omega⟩ l.isLt (Fin.ext hval)

/-- Inductive remainder `R_h(a)` for `0 ≤ h ≤ k'`. -/
noncomputable def remR : ℕ → (Fin (k' + 1) → Fin D) → ℚ
  | 0, _ => 1
  | h + 1, a =>
      if hh : h < k' then
        remR h a *
          (ptInd (a 0) (a (Fin.mk h hh).succ) -
            (interpPoly ⟨h, hh⟩ a).eval ((a (Fin.mk h hh).succ).val : ℚ))
      else 0

lemma remR_indep (h : ℕ) (a b : Fin (k' + 1) → Fin D)
    (hab : ∀ u : Fin (k' + 1), u.val ≤ h → a u = b u) :
    remR h a = remR h b := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold remR
    split_ifs with hh
    · have hih := ih (fun u hu => hab u (Nat.le_succ_of_le hu))
      have h0 : a 0 = b 0 := hab 0 (Nat.zero_le _)
      have hs : a (Fin.mk h hh).succ = b (Fin.mk h hh).succ := hab (Fin.mk h hh).succ (le_refl _)
      have hp := interpPoly_indep ⟨h, hh⟩ a b (fun u hu => hab u (Nat.le_succ_of_le hu))
      rw [hih, h0, hs, hp]
    · rfl

lemma remR_ne_zero_iff (h : ℕ) (hh : h ≤ k') (a : Fin (k' + 1) → Fin D) :
    remR h a ≠ 0 ↔ PrefixRainbow h a := by
  induction h with
  | zero =>
    simp [remR, prefixRainbow_zero]
  | succ h ih =>
    have hlt : h < k' := Nat.lt_of_succ_le hh
    have hle : h ≤ k' := le_of_lt hlt
    unfold remR
    rw [dif_pos hlt]
    constructor
    · intro hne
      have h1 : remR h a ≠ 0 := left_ne_zero_of_mul hne
      have h2 : ptInd (a 0) (a (Fin.mk h hlt).succ) -
          (interpPoly ⟨h, hlt⟩ a).eval ((a (Fin.mk h hlt).succ).val : ℚ) ≠ 0 :=
        right_ne_zero_of_mul hne
      have hpr_h : PrefixRainbow h a := (ih hle).mp h1
      -- Show a (h+1) is distinct from a 0, ..., a h
      have hfresh : ∀ u : Fin (k' + 1), u.val ≤ h → a (Fin.mk h hlt).succ ≠ a u := by
        intro u hu heq
        by_cases hu0 : u.val = 0
        · have hu_eq : u = 0 := Fin.ext hu0
          subst hu_eq
          rw [heq, ptInd, if_pos rfl, interpPoly_eval_at_zero hpr_h, sub_self] at h2
          exact h2 rfl
        · let l₀ : Fin h := ⟨u.val - 1, by omega⟩
          have hu_eq : u = ⟨l₀.val + 1, by omega⟩ := by ext; simp [l₀]; omega
          rw [hu_eq] at heq
          have hne0 : a ⟨l₀.val + 1, by omega⟩ ≠ a 0 := by
            intro h0
            have := hpr_h ⟨l₀.val + 1, by omega⟩ 0 l₀.isLt (Nat.zero_le _) h0
            have : l₀.val + 1 = 0 := congrArg Fin.val this
            omega
          rw [heq, ptInd, if_neg hne0, interpPoly_eval_at_prev (h := ⟨h, hlt⟩) hpr_h l₀, sub_self] at h2
          exact h2 rfl
      intro u v hu hv huv
      by_cases hu' : u.val ≤ h
      · by_cases hv' : v.val ≤ h
        · exact hpr_h u v hu' hv' huv
        · have hv_eq : v = (Fin.mk h hlt).succ := by ext; simp; omega
          rw [hv_eq] at huv
          exact absurd huv.symm (hfresh u hu')
      · have hu_eq : u = (Fin.mk h hlt).succ := by ext; simp; omega
        by_cases hv' : v.val ≤ h
        · rw [hu_eq] at huv
          exact absurd huv (hfresh v hv')
        · have hv_eq : v = (Fin.mk h hlt).succ := by ext; simp; omega
          rw [hu_eq, hv_eq]
    · intro hpr_s
      have hpr_h : PrefixRainbow h a := prefixRainbow_mono (Nat.le_succ h) hpr_s
      have h1 : remR h a ≠ 0 := (ih hle).mpr hpr_h
      have hfresh : ∀ u : Fin (k' + 1), u.val ≤ h → a (Fin.mk h hlt).succ ≠ a u := by
        intro u hu heq
        have := hpr_s (Fin.mk h hlt).succ u (le_refl _) (Nat.le_succ_of_le hu) heq
        have : h + 1 = u.val := congrArg Fin.val this
        omega
      have hne0 : a (Fin.mk h hlt).succ ≠ a 0 := hfresh 0 (Nat.zero_le _)
      have h2 : ptInd (a 0) (a (Fin.mk h hlt).succ) -
          (interpPoly ⟨h, hlt⟩ a).eval ((a (Fin.mk h hlt).succ).val : ℚ) ≠ 0 := by
        rw [ptInd, if_neg hne0, zero_sub, neg_ne_zero]
        exact interpPoly_eval_ne_zero_of_fresh hpr_h hfresh
      exact mul_ne_zero h1 h2

/-- Explicit coefficient function `F_{i, j}` in the low-degree decomposition of `q_c`. -/
noncomputable def interpCoeff (i : Fin k') (j : ℕ) (a : Fin (k' + 1) → Fin D) : ℚ :=
  remR i.val a * (interpPoly i a).coeff j * tailDelta (i.val + 1) a

lemma interpCoeff_indep (i : Fin k') (j : ℕ) :
    IndepOf i.succ (interpCoeff (D := D) i j) := by
  intro a b hab
  unfold interpCoeff
  have hab_le : ∀ u : Fin (k' + 1), u.val ≤ i.val → a u = b u := by
    intro u hu
    apply hab u
    intro heq
    have : u.val = i.val + 1 := congrArg Fin.val heq
    omega
  have hR : remR i.val a = remR i.val b := remR_indep i.val a b hab_le
  have hP : interpPoly i a = interpPoly i b := interpPoly_indep i a b hab_le
  have hD : tailDelta (i.val + 1) a = tailDelta (i.val + 1) b := by
    unfold tailDelta
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl
    · have h0 : a 0 = b 0 := hab_le 0 (Nat.zero_le _)
      have hls : a l.succ = b l.succ := by
        apply hab l.succ
        intro heq
        have : l.val + 1 = i.val + 1 := congrArg Fin.val heq
        omega
      rw [h0, hls]
    · rfl
  rw [hR, hP, hD]

/-- Key inductive identity (Claim in Lemma 3 of Bucić–He–Lee 2026). -/
lemma tailDelta_decomp (h : ℕ) (hh : h ≤ k') (a : Fin (k' + 1) → Fin D) :
    tailDelta 0 a =
      (∑ i : Fin k', if i.val < h then
        ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
      else 0) + remR h a * tailDelta h a := by
  induction h with
  | zero =>
    simp [remR]
  | succ h ih =>
    have hlt : h < k' := Nat.lt_of_succ_le hh
    have hle : h ≤ k' := le_of_lt hlt
    rw [ih hle]
    let i₀ : Fin k' := ⟨h, hlt⟩
    -- Split the step term `remR h a * tailDelta h a`
    have hstep_delta : tailDelta h a = ptInd (a 0) (a i₀.succ) * tailDelta (h + 1) a :=
      tailDelta_step i₀ a
    have hpoly_eval :
        (interpPoly i₀ a).eval ((a i₀.succ).val : ℚ) =
        ∑ j ∈ Finset.range (h + 1),
          ((a i₀.succ).val : ℚ) ^ j * (interpPoly i₀ a).coeff j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (interpPoly_natDegree_le i₀ a))]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsplit :
        remR h a * tailDelta h a =
          (∑ j ∈ Finset.range (i₀.val + 1),
            ((a i₀.succ).val : ℚ) ^ j * interpCoeff i₀ j a) +
          remR (h + 1) a * tailDelta (h + 1) a := by
      rw [hstep_delta]
      have hrem : remR (h + 1) a =
          remR h a * (ptInd (a 0) (a i₀.succ) - (interpPoly i₀ a).eval ((a i₀.succ).val : ℚ)) := by
        simp only [remR, dif_pos hlt]
        rfl
      rw [hrem]
      have hsum :
          ∑ j ∈ Finset.range (i₀.val + 1),
            ((a i₀.succ).val : ℚ) ^ j * interpCoeff i₀ j a =
          remR h a * (interpPoly i₀ a).eval ((a i₀.succ).val : ℚ) * tailDelta (h + 1) a := by
        rw [hpoly_eval, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold interpCoeff
        ring
      rw [hsum]
      ring
    rw [hsplit, ← add_assoc]
    congr 1
    -- Absorb the `i₀` summand into the sum over `i.val < h + 1`
    have hsum_add :
        (∑ i : Fin k', if i.val < h then
          ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
        else 0) +
        (∑ j ∈ Finset.range (i₀.val + 1), ((a i₀.succ).val : ℚ) ^ j * interpCoeff i₀ j a) =
        ∑ i : Fin k', if i.val < h + 1 then
          ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
        else 0 := by
      have hlhs := Finset.add_sum_erase Finset.univ
        (fun i : Fin k' => if i.val < h then
          ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
        else 0) (Finset.mem_univ i₀)
      have hrhs := Finset.add_sum_erase Finset.univ
        (fun i : Fin k' => if i.val < h + 1 then
          ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
        else 0) (Finset.mem_univ i₀)
      rw [← hlhs, ← hrhs]
      have hi0_lt : ¬ (i₀.val < h) := by simp [i₀]
      have hi0_succ : i₀.val < h + 1 := by simp [i₀]
      rw [if_neg hi0_lt, zero_add, if_pos hi0_succ, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ h := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      by_cases h1 : i.val < h
      · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
      · have h2 : ¬ i.val < h + 1 := by omega
        rw [if_neg h1, if_neg h2]
    exact hsum_add

/-- The local sunflower tester function `q_c = Δ_0 - R_{k'}` (Lemma 3 of Bucić–He–Lee 2026). -/
noncomputable def localQ (a : Fin (k' + 1) → Fin D) : ℚ :=
  tailDelta 0 a - remR k' a

/-- Lemma 3 (support property): `localQ a ≠ 0 ↔ IsMonochromatic a ∨ IsRainbow a` (for `k' ≥ 1`). -/
lemma localQ_ne_zero_iff (hk' : 1 ≤ k') (a : Fin (k' + 1) → Fin D) :
    localQ a ≠ 0 ↔ IsMonochromatic a ∨ IsRainbow a := by
  unfold localQ
  have hR_iff : remR k' a ≠ 0 ↔ IsRainbow a := by
    rw [remR_ne_zero_iff k' (le_refl k') a, prefixRainbow_full_iff]
  by_cases hmono : IsMonochromatic a
  · rw [tailDelta_zero_of_mono hmono]
    have hnot_rain : ¬ IsRainbow a := by
      intro hrain
      have h01 : a 0 = a ⟨1, by omega⟩ := hmono 0 ⟨1, by omega⟩
      have := hrain h01
      have : (0 : ℕ) = 1 := congrArg Fin.val this
      omega
    have hR0 : remR k' a = 0 := by
      by_contra hne
      exact hnot_rain (hR_iff.mp hne)
    simp [hmono, hR0]
  · rw [tailDelta_zero_of_not_mono hmono]
    simp only [zero_sub, neg_ne_zero, hR_iff, hmono, false_or]

/-- Lemma 3 (low-degree decomposition): `localQ` expands with degree `< k'` in `a_{i+1}`. -/
lemma localQ_decomp (a : Fin (k' + 1) → Fin D) :
    localQ a =
      ∑ i : Fin k', ∑ j ∈ Finset.range (i.val + 1),
        ((a i.succ).val : ℚ) ^ j * interpCoeff i j a := by
  unfold localQ
  have h := tailDelta_decomp k' (le_refl k') a
  rw [tailDelta_full, mul_one] at h
  have hsum :
      (∑ i : Fin k', if i.val < k' then
        ∑ j ∈ Finset.range (i.val + 1), ((a i.succ).val : ℚ) ^ j * interpCoeff i j a
      else 0) =
      ∑ i : Fin k', ∑ j ∈ Finset.range (i.val + 1),
        ((a i.succ).val : ℚ) ^ j * interpCoeff i j a := by
    refine Finset.sum_congr rfl fun i _ => if_pos i.isLt
  rw [hsum] at h
  linarith

end Interpolation

end WeakSunflower

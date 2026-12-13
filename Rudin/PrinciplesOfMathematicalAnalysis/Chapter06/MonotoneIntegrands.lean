import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FinePartitions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_monotone_gap (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (H : MonotoneOn g (Icc a b))
    (A : ∀ x y, a ≤ x → x ≤ y → y ≤ b → CellSup f x y-CellInf f x y ≤ g y-g x)
    (T : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Uncut P x y → α y-α x ≤ m) :
    UpperSum f α P a b - LowerSum f α P a b ≤ m*(g b-g a) := by
  rw [helper_gap,← helper_telescoping P g m]
  apply helper_local_compare hab
  intro x y hx l hy U
  rw [mul_comm m]
  exact mul_le_mul (A x y hx l hy) (T x y hx l hy U)
    (definition_6_2_bounds hα hx l hy).2.1 (definition_6_2_bounds H hx l hy).2.1
noncomputable abbrev TelescopingMonotoneGap := @helper_monotone_gap

theorem theorem_6_9_increments (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (C : ContinuousOn α (Icc a b)) (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ → ℝ, u 0 = a ∧ u n = b ∧ ∀ i < n, u i ≤ u (i+1) ∧
      α (u (i+1)) - α (u i) = (α b-α a)/n := by
  induction n generalizing b with
  | zero => exact False.elim (by omega)
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨fun i => if i = 0 then a else b,by simp,by simp,fun i hi => ?_⟩
      have : i = 0 := by omega
      simp [this,hab]
    let d := (α b-α a)/((n:ℝ)+1)
    have A := hα (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr A) (by positivity)
    have e : d*((n:ℝ)+1) = α b-α a := div_mul_cancel₀ _ (by positivity)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hab C
      (show α b-d ∈ Icc (α a) (α b) from ⟨by nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) n)],by linarith⟩)
    have J := Icc_subset_Icc (le_refl a) ht.2
    obtain ⟨u,U,V,W⟩ := ih ht.1 (hα.mono J) (C.mono J) (Nat.pos_of_ne_zero h)
    refine ⟨fun i => if i ≤ n then u i else b,by simp [U],by simp,fun i hi => ?_⟩
    simp only [if_pos (Nat.le_of_lt_succ hi),Nat.cast_succ]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|k
    · simp [V,ht.2,ht',d]
    rw [if_pos (show i+1 ≤ n from k)]
    refine ⟨(W i k).1,(W i k).2.trans ?_⟩
    change _ = d
    rw [div_eq_iff (by positivity : (n:ℝ) ≠ 0)]
    linarith
noncomputable abbrev EqualIntegratorIncrements := @theorem_6_9_increments

theorem theorem_6_9 (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (C : ContinuousOn α (Icc a b)) (H : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    RSIntegrable f α a b := by
  obtain ⟨g,G,hg⟩ : ∃ g : ℝ → ℝ, MonotoneOn g (Icc a b) ∧
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, f u-f v ≤ g y-g x := by
    rcases H with H|H
    · refine ⟨f,H,fun x y hx l hy u hu v hv => ?_⟩
      have J := Icc_subset_Icc hx hy
      exact sub_le_sub (H (J hu) (J (right_mem_Icc.mpr l)) hu.2)
        (H (J (left_mem_Icc.mpr l)) (J hv) hv.1)
    refine ⟨fun t => -f t,fun _ hx _ hy h => neg_le_neg (H hx hy h),fun x y hx l hy u hu v hv => ?_⟩
    have J := Icc_subset_Icc hx hy
    rw [neg_sub_neg]
    exact sub_le_sub (H (J (left_mem_Icc.mpr l)) (J hu) hu.1)
      (H (J hv) (J (right_mem_Icc.mpr l)) hv.2)
  have B : BoundedOnInterval f a b := by
    refine ⟨g b-g a+|f a|,fun t ht => abs_le.mpr ?_⟩
    have E := hg a b le_rfl hab le_rfl
    constructor <;> linarith [E t ht a (left_mem_Icc.mpr hab),E a (left_mem_Icc.mpr hab) t ht,
      le_abs_self (f a),neg_le_abs (f a)]
  apply (theorem_6_6 hab hα B).mpr
  intro ε he
  obtain ⟨η,hη,E⟩ := helper_budget (g b-g a) he
  obtain ⟨δ,hδ,D⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous C) η hη
  obtain ⟨P,T⟩ := helper_fine a b hδ
  refine ⟨P,lt_of_le_of_lt (helper_monotone_gap hab hα G
    (fun x y hx l hy => helper_oscillation B hx l hy (hg x y hx l hy)) ?_) E⟩
  intro x y hx l hy U
  have J := D y ⟨hx.trans l,hy⟩ x ⟨hx,l.trans hy⟩
    (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]; exact T x y hx l hy U)
  rw [Real.dist_eq] at J
  exact (le_abs_self _).trans J.le
noncomputable abbrev MonotoneIntegrandContinuousIntegrator := @theorem_6_9

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06

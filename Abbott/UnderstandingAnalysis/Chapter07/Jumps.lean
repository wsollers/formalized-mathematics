import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Abbott.UnderstandingAnalysis.Chapter07.Fundamental
import Abbott.UnderstandingAnalysis.Chapter05.Oscillating
import Abbott.UnderstandingAnalysis.Chapter04.Jumps

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Chapter04

theorem exercise_7_5_11_a (h : RiemannIntegrable f a b) (k : c ∈ Ioo a b) (w : jump f c) :
    ¬ DifferentiableAt ℝ (fun y => ∫ z in a..y, f z) c := by
  obtain ⟨l,r,p,q,e⟩ := w
  have t := (riemannFacts h).2.2
  have m : StronglyMeasurableAtFilter f (𝓝 c) volume :=
    ⟨Ioc a b,Ioc_mem_nhds k.1 k.2,t.1.aestronglyMeasurable⟩
  have i := (riemannFacts (restrictRI h k.1 (Icc_subset_Icc_right k.2.le))).2.2
  have s : 𝓝[≤] c ⊓ ae volume ≤ 𝓝[<] c := by
    refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (le_principal_iff.mpr ?_)
    have z : ∀ᵐ y : ℝ ∂volume, y ≠ c := ae_iff.mpr (by simp)
    filter_upwards [mem_inf_of_left (self_mem_nhdsWithin : Iic c ∈ 𝓝[≤] c),mem_inf_of_right z]
      with y hy hz
    exact lt_of_le_of_ne hy hz
  have u := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (s := Iic c) (t := Iic c) i (m.filter_mono nhdsWithin_le_nhds) (p.mono_left s)
  have v := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (s := Ici c) (t := Ioi c) i (m.filter_mono nhdsWithin_le_nhds) (q.mono_left inf_le_left)
  intro d
  exact e ((u.derivWithin (uniqueDiffWithinAt_Iic c)).symm.trans
    ((d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic c)).trans
    ((d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici c)).symm.trans
    (v.derivWithin (uniqueDiffWithinAt_Ici c)))))
abbrev JumpPrimitive := @exercise_7_5_11_a

theorem exercise_7_5_11_b (u : ℕ → ℝ) (r : a < b) :
    let g := series (steps u)
    let F := fun y => ∫ z in a..y, g z
    ContinuousOn F (Icc a b) ∧ MonotoneOn F (Icc a b) ∧
      ∀ z ∈ Ioo a b ∩ range u, ¬ DifferentiableAt ℝ F z := by
  obtain ⟨_,m,d⟩ := theorem_P155L043 u
  have k := exercise_7_2_7 r (m.monotoneOn _)
  refine ⟨(theorem_7_5_1_ii k).1,?_,fun z hz =>
    exercise_7_5_11_a k hz.1 ((exercise_4_6_5 (Or.inl m)).mp (by rw [d]; exact hz.2))⟩
  intro x hx y hy hxy
  have t := (riemannFacts k).2.2
  have p : IntervalIntegrable (series (steps u)) volume a x :=
    t.mono_set (by rw [uIcc_of_le r.le,uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have q : IntervalIntegrable (series (steps u)) volume x y :=
    t.mono_set (by rw [uIcc_of_le r.le,uIcc_of_le hxy]; exact Icc_subset_Icc hx.1 hy.2)
  change (∫ z in a..x, series (steps u) z) ≤ ∫ z in a..y, series (steps u) z
  rw [← intervalIntegral.integral_add_adjacent_intervals p q]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg hxy (fun z _ => tsum_nonneg (fun n => (pulseBounds _ z n).1))
abbrev DenseCorners := @exercise_7_5_11_b

noncomputable def jumpStep (z : ℝ) : ℝ := if z < 0 then 1 else 2
theorem stepMono : Monotone jumpStep := by
  intro x y h; unfold jumpStep; split_ifs <;> linarith
theorem stepJump : jump jumpStep 0 := by
  refine ⟨1,2,?_,?_,by norm_num⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_pos (show y < 0 from hy)).symm
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (if_neg (not_lt.mpr (le_of_lt (show 0 < y from hy)))).symm

theorem exercise_7_5_1_b : (∀ x : ℝ, (∫ z in (-1:ℝ)..x, jumpStep z) = if x ≤ 0 then x+1 else 2*x+1) ∧
    ¬ DifferentiableAt ℝ (fun x => ∫ z in (-1:ℝ)..x, jumpStep z) 0 := by
  refine ⟨?_,exercise_7_5_11_a (b := 1) (exercise_7_2_7 (by norm_num) (stepMono.monotoneOn _))
    (by constructor <;> norm_num) stepJump⟩
  have p (x : ℝ) (hx : x ≤ 0) : (∫ z in (-1:ℝ)..x, jumpStep z) = x+1 := by
    have t : (∫ z in (-1:ℝ)..x, jumpStep z) = ∫ _z in (-1:ℝ)..x, (1:ℝ) :=
      intervalIntegral.integral_congr_uIoo (fun z hz => if_pos (hz.2.trans_le (max_le (by norm_num) hx)))
    simpa using t
  intro x; split
  · exact p _ ‹_›
  rename_i k
  have v := lt_of_not_ge k
  have r := (riemannFacts (exercise_7_2_7 (a := -1) (b := 0) (by norm_num) (stepMono.monotoneOn _))).2.2
  have s := (riemannFacts (exercise_7_2_7 v (stepMono.monotoneOn _))).2.2
  have t : (∫ z in (0:ℝ)..x, jumpStep z) = ∫ _z in (0:ℝ)..x, (2:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le v.le (fun z hz => if_neg hz.1.not_gt)
  rw [← intervalIntegral.integral_add_adjacent_intervals r s,p 0 le_rfl,t,intervalIntegral.integral_const]
  simp; ring
abbrev StepPrimitive := @exercise_7_5_1_b

theorem exercise_7_5_2_a : Differentiable ℝ (Chapter05.powerSin 2) ∧ ¬ ContinuousAt (deriv (Chapter05.powerSin 2)) 0 :=
  ⟨Chapter05.theorem_P158L013.1,fun h => Chapter05.theorem_P158L013.2
    ⟨_,h.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
abbrev DiscontinuousDerivative := @exercise_7_5_2_a

end Abbott.UnderstandingAnalysis.Chapter07

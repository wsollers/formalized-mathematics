import Trench.IntroductionToRealAnalysis.Chapter07.Balls
import Trench.IntroductionToRealAnalysis.Chapter07.Areas

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Real Set
open scoped Classical Topology

def signedHeight (x : Plane) :=
  if 0 ≤ x 1 then √(1-(x 0)^2-(x 1)^2) else -√(1-(x 0)^2-(x 1)^2)

theorem example_7_1_10 :
    let S := {x : Plane | (x 0)^2+(x 1)^2 = 1 ∧ 0 ≤ x 0}
    (∀ x ∈ S, signedHeight x = 0) ∧ OnRegion S signedHeight ∧ RegionInt S signedHeight = 0 := by
  intro S
  have z (x) (h : x ∈ S) : signedHeight x = 0 := by
    have e : 1-(x 0)^2-(x 1)^2 = 0 := by linarith [h.1]
    simp [signedHeight,e]
  have b : S ⊆ ballOne (Fin 2) := fun _ h => by simpa [ballOne,Fin.sum_univ_two] using h.1.le
  exact ⟨z,exercise_7_1_18_a (roundData.1.isBounded.subset b)
    ⟨0,le_rfl,fun x h => by simp [z x h]⟩ (example_7_1_3 (finite_empty : (∅ : Set Plane).Finite))
    (fun x hx => z x hx.1)⟩

theorem example_7_1_10_corrected :
    let S := {x : Plane | (x 0)^2+(x 1)^2 ≤ 1 ∧ 0 ≤ x 0}
    OnRegion S signedHeight := by
  intro S
  have e : S = ballOne (Fin 2) ∩ {x : Plane | 0 ≤ x 0} := by
    ext x; simp [S,ballOne,Fin.sum_univ_two]
  have c : IsCompact S := by
    rw [e]; exact roundData.1.inter_right (isClosed_le continuous_const (continuous_apply 0))
  have j : Jordan S := by
    rw [e]
    exact fromBoundary (roundData.1.isBounded.subset inter_subset_left)
      (null_frontier_inter (nullBoundary ballMeasure.1) (measure_mono_null
        ((frontier_le_subset_eq continuous_const (continuous_apply 0)).trans
          (fun _ hx => Eq.symm hx)) (Measure.pi_hyperplane (fun _ => volume) 0 0)))
  apply (regionChar j).mpr
  refine ⟨⟨1,zero_le_one,fun x _ => ?_⟩,?_⟩
  · have l : √(1-(x 0)^2-(x 1)^2) ≤ 1 :=
      sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]⟩
    simp only [signedHeight]; split <;> simpa [abs_of_nonneg (sqrt_nonneg _)] using l
  filter_upwards [avoids (Measure.pi_hyperplane (fun _ : Fin 2 => volume) 1 (0 : ℝ))]
    with x hx _
  have n : x 1 ≠ 0 := hx
  have h : ContinuousAt (fun y : Plane => √(1-(y 0)^2-(y 1)^2)) x := by fun_prop
  apply ContinuousAt.continuousWithinAt
  rcases n.lt_or_gt with z|z
  · apply h.neg.congr
    filter_upwards [(isOpen_lt (continuous_apply 1) continuous_const).mem_nhds z]
      with y hy using (if_neg (not_le.mpr hy)).symm
  apply h.congr
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 1)).mem_nhds z]
    with y hy using (if_pos (le_of_lt hy)).symm

lemma levelBand (f : Plane → ℝ) (a b : ℝ) (c : Continuous f)
    (h : ∀ t, volume {x | f x = t} = 0) :
    volume (frontier {x | f x ∈ Icc a b}) = 0 := by
  change volume (frontier ({x | a ≤ f x} ∩ {x | f x ≤ b})) = 0
  exact null_frontier_inter (measure_mono_null
    ((frontier_le_subset_eq continuous_const c).trans (fun _ hx => Eq.symm hx)) (h a))
    (measure_mono_null (frontier_le_subset_eq c continuous_const) (h b))

lemma twoGraphs (g : ℝ → ℝ) (c : Continuous g) :
    volume {x : Plane | (x 1)^2 = g (x 0)} = 0 := by
  apply measure_mono_null _ (measure_union_null
    (graphNull (fun t => √(g t)) c.sqrt) (graphNull (fun t => -√(g t)) c.sqrt.neg))
  intro x hx
  change (x 1)^2 = g (x 0) at hx
  change x 1 = √(g (x 0)) ∨ x 1 = -√(g (x 0))
  rw [← hx,sqrt_sq_eq_abs]
  rcases le_total 0 (x 1) with l|l
  · exact Or.inl (abs_of_nonneg l).symm
  exact Or.inr (by rw [abs_of_nonpos l,neg_neg])

def lobes := {x : Plane | (x 0)^2-(x 1)^2 ∈ Icc 1 2 ∧ (x 0)^2+(x 1)^2 ∈ Icc 3 4}

theorem exercise_7_3_21 :
    let S := column lobes (fun _ => 0) (fun _ => 1)
    let F := fun x : X (Fin 2 ⊕ Fin 1) =>
      base x 0 * base x 1 * height x * ((base x 0)^4-(base x 1)^4)
    OnRegion S F ∧ RegionInt S F = 0 := by
  intro S F
  have c : IsCompact lobes := by
    apply (isCompact_Icc (a := fun _ : Fin 2 => (-2 : ℝ)) (b := fun _ => 2)).of_isClosed_subset
    · exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : Plane => (x 0)^2-(x 1)^2))).inter
        (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : Plane => (x 0)^2+(x 1)^2)))
    intro x hx
    have e := hx.2.2
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have j : Jordan lobes := by
    apply fromBoundary c.isBounded
    refine null_frontier_inter (levelBand (fun x => (x 0)^2-(x 1)^2) 1 2 (by fun_prop) ?_)
      (levelBand (fun x => (x 0)^2+(x 1)^2) 3 4 (by fun_prop) ?_)
    · intro u
      apply measure_mono_null _ (twoGraphs (fun x => x^2-u) (by fun_prop))
      exact fun x hx => show (x 1)^2 = (x 0)^2-u by linarith [show (x 0)^2-(x 1)^2 = u from hx]
    intro u
    apply measure_mono_null _ (twoGraphs (fun x => u-x^2) (by fun_prop))
    exact fun x hx => show (x 1)^2 = u-(x 0)^2 by linarith [show (x 0)^2+(x 1)^2 = u from hx]
  have k : IsCompact S ∧ Jordan S := columnData c j continuousOn_const continuousOn_const
  have r := compactRegion k.1 k.2 (f := F) (by unfold F base height; fun_prop)
  let b : Fin 2 ⊕ Fin 1 → Bool := fun i => decide (i = .inl 0)
  have m (x) (hx : x ∈ S) : reflectAxis b x ∈ S := by
    simpa [S,column,lobes,base,height,reflectAxis,flipSign,b] using hx
  refine ⟨r,exercise_7_3_13_b b ?_ ?_ r⟩
  · exact Subset.antisymm (image_subset_iff.mpr (fun _ hx => m _ hx))
      fun x hx => ⟨_,m x hx,reflectTwice b x⟩
  intro x _
  simp [b,F,reflectAxis,base,height,flipSign] <;> ring <;> simp

theorem answer_7_3_21_counterexample :
    let S := column lobes (fun _ => 0) (fun _ => 1)
    RegionInt S (fun x => base x 0 * base x 1 * height x * ((base x 0)^4-(base x 1)^4))
      ≠ 21/64 := by
  intro S; rw [exercise_7_3_21.2]; norm_num

abbrev HeightOnLiteralArc := @example_7_1_10 -- 465:6-21
abbrev SignedHeightOnHalfDisc := @example_7_1_10_corrected -- 465:6-25
abbrev AllFourComponentsCancel := @exercise_7_3_21 -- 526:59-70
abbrev PositiveOneSectorAnswerFails := @answer_7_3_21_counterexample -- 575:128-128
end Trench.IntroductionToRealAnalysis.Chapter07

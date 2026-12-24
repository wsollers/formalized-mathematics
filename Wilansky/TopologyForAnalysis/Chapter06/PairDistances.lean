import Wilansky.TopologyForAnalysis.Chapter06.Suprema
import Mathlib.Analysis.Complex.Norm

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Chapter02
variable {X : Type*} {d e : X → X → ℝ}

private theorem ballOpen (valid : IsSemimetric d) (x : X) (r : ℝ) :
    IsOpen[DistanceTopology d] {y | d y x < r} := by
  intro y inside
  refine ⟨r - d y x,sub_pos.mpr inside,fun z near => ?_⟩
  exact (valid.triangle z y x).trans_lt (lt_sub_iff_add_lt.mp near)

theorem problem_6_2_102_a (first : IsSemimetric d) (second : IsSemimetric e) :
    IsSemimetric (d + e) ∧ DistanceTopology (d + e) = DistanceTopology d ⊓ DistanceTopology e := by
  have valid : IsSemimetric (d + e) := by
    refine ⟨fun x y => add_nonneg (first.nonnegative x y) (second.nonnegative x y),
      fun x y => congrArg₂ (· + ·) (first.symmetric x y) (second.symmetric x y),?_,?_⟩
    · intro x; simp [first.diagonal,second.diagonal]
    intro x y z
    simp only [Pi.add_apply]
    linarith [first.triangle x y z,second.triangle x y z]
  refine ⟨valid,le_antisymm (le_inf (problem_2_3_3 valid first 1 ?_)
    (problem_2_3_3 valid second 1 ?_)) ?_⟩
  · intro x y; simp [second.nonnegative]
  · intro x y; simp [first.nonnegative]
  letI := DistanceTopology d ⊓ DistanceTopology e
  intro U opened
  apply isOpen_iff_forall_mem_open.mpr
  intro x member
  obtain ⟨r,positive,inside⟩ := opened x member
  have left : IsOpen[DistanceTopology d ⊓ DistanceTopology e] {y | d y x < r/2} :=
    (inf_le_left : DistanceTopology d ⊓ DistanceTopology e ≤ DistanceTopology d) _
      (ballOpen first x _)
  have right : IsOpen[DistanceTopology d ⊓ DistanceTopology e] {y | e y x < r/2} :=
    (inf_le_right : DistanceTopology d ⊓ DistanceTopology e ≤ DistanceTopology e) _
      (ballOpen second x _)
  refine ⟨_,?_,left.inter right,by simp [first.diagonal,second.diagonal,positive]⟩
  rintro y ⟨a,b⟩
  exact inside y (show d y x + e y x < r by
    linarith [show d y x < r/2 from a,show e y x < r/2 from b])
abbrev SumDistanceInducesSup := @problem_6_2_102_a

private def pairLength (a b : ℝ) := Real.sqrt (a^2+b^2)
private theorem pairLengthNorm (a b : ℝ) : pairLength a b = ‖(⟨a,b⟩ : ℂ)‖ := by
  unfold pairLength
  rw [← Real.sqrt_sq (norm_nonneg (⟨a,b⟩ : ℂ)),Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

theorem problem_6_2_102_b (first : IsSemimetric d) (second : IsSemimetric e) :
    let combined := fun x y => Real.sqrt (d x y ^ 2 + e x y ^ 2)
    IsSemimetric combined ∧ DistanceTopology combined = DistanceTopology d ⊓ DistanceTopology e := by
  let combined := fun x y => pairLength (d x y) (e x y)
  have valid : IsSemimetric combined := by
    refine ⟨fun _ _ => Real.sqrt_nonneg _,?_,?_,?_⟩
    · intro x y; simp only [combined,first.symmetric x y,second.symmetric x y]
    · intro x; simp [combined,pairLength,first.diagonal,second.diagonal]
    intro x y z
    have bound : combined x z ≤ pairLength (d x y + d y z) (e x y + e y z) :=
      Real.sqrt_le_sqrt (add_le_add
        (pow_le_pow_left₀ (first.nonnegative x z) (first.triangle x y z) 2)
        (pow_le_pow_left₀ (second.nonnegative x z) (second.triangle x y z) 2))
    apply bound.trans
    simp only [combined,pairLengthNorm]
    exact norm_add_le (⟨d x y,e x y⟩ : ℂ) ⟨d y z,e y z⟩
  have sum := problem_6_2_102_a first second
  refine ⟨valid,?_⟩
  rw [← sum.2]
  apply le_antisymm
  · apply problem_2_3_3 valid sum.1 2
    intro x y
    have left : d x y ≤ combined x y := by
      simp only [combined,pairLengthNorm]
      exact Complex.re_le_norm (⟨d x y,e x y⟩ : ℂ)
    have right : e x y ≤ combined x y := by
      simp only [combined,pairLengthNorm]
      exact Complex.im_le_norm (⟨d x y,e x y⟩ : ℂ)
    simp only [Pi.add_apply]
    linarith
  apply problem_2_3_3 sum.1 valid 1
  intro x y
  rw [one_mul]
  exact Real.sqrt_le_iff.mpr ⟨sum.1.nonnegative x y,by
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (first.nonnegative x y) (second.nonnegative x y)]⟩
abbrev EuclideanPairDistanceInducesSup := @problem_6_2_102_b

end Wilansky.TopologyForAnalysis.Chapter06

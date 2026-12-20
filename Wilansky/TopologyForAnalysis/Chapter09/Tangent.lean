import Wilansky.TopologyForAnalysis.Chapter09.Category
import Wilansky.TopologyForAnalysis.Chapter05.TangentDisks

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology Chapter02 Chapter05 Chapter05.Tangent

private def rationals := range ((↑) : ℚ → ℝ)

theorem problem_9_3_201_separation :
    ¬ ∃ U V : Set Half, IsOpen[boundaryTopology] U ∧ IsOpen[boundaryTopology] V ∧
      liftPoint '' rationals ⊆ U ∧ liftPoint '' rationalsᶜ ⊆ V ∧ Disjoint U V := by
  rintro ⟨U, V, openU, openV, first, second, separate⟩
  let S (n : ℕ) := {a : ℝ | cap a (reciprocal n) ⊆ V}
  have exhausted : rationalsᶜ = ⋃ n, closure (S n) := by
    apply Subset.antisymm
    · intro a irrational
      obtain ⟨r, pos, inside⟩ := openV.2 a (second (mem_image_of_mem _ irrational))
      obtain ⟨n, below⟩ := smallReciprocal pos
      exact mem_iUnion.mpr ⟨n, subset_closure ((nested below.le).trans inside)⟩
    · intro a member rational
      obtain ⟨n, adherent⟩ := mem_iUnion.mp member
      obtain ⟨r, pos, inside⟩ := openU.2 a (first (mem_image_of_mem _ rational))
      let h := min r (reciprocal n)
      have positive : 0 < h := lt_min pos (reciprocalPositive n)
      obtain ⟨b, available, close⟩ := Metric.mem_closure_iff.mp adherent h positive
      let p : Half := ⟨(a,h), positive.le⟩
      have touches : p ∈ cap a h := by
        right
        change (a-a)^2 + h^2 - 2*h*h < 0
        nlinarith [sq_pos_of_pos positive]
      have intersects : p ∈ cap b h := by
        right
        change (a-b)^2 + h^2 - 2*h*h < 0
        rw [Real.dist_eq] at close
        nlinarith [sq_abs (a-b), mul_self_lt_mul_self (abs_nonneg _) close]
      exact disjoint_left.mp separate (inside (nested (min_le_left _ _) touches))
        (available (nested (min_le_right _ _) intersects))
  apply problem_9_3_11
  change IsGδ rationals
  rw [← compl_compl rationals, exhausted, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun _ => isClosed_closure.isOpen_compl
abbrev TangentBoundaryRationalsAndIrrationalsCannotBeSeparated := problem_9_3_201_separation

theorem problem_9_3_201 : ¬ @NormalSpace Half boundaryTopology := by
  letI : TopologicalSpace Half := boundaryTopology
  have closed (D : Set ℝ) : IsClosed (liftPoint '' D) :=
    isClosed_of_subset_discrete_closed (by rintro _ ⟨_, _, rfl⟩; exact rfl)
      problem_5_3_201_c.2 problem_5_3_201_c.1
  have one : Function.Injective liftPoint := fun _ _ same =>
    congrArg (fun p : Half => p.val.1) same
  intro normal
  exact problem_9_3_201_separation (normal_separation (closed _) (closed _)
    (disjoint_image_of_injective one disjoint_compl_right))
abbrev CategoryObstructionToTangentDiskNormality := problem_9_3_201

end Wilansky.TopologyForAnalysis.Chapter09

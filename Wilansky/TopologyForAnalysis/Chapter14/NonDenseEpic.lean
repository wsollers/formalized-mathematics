import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter01.Conventions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology Chapter01 Chapter06

private theorem irrationalAgreement {f g : ℝ → ℝ}
    (first : Continuous[rationalExtension,inferInstance] f)
    (second : Continuous[rationalExtension,inferInstance] g)
    (agree : ∀ x, Irrational x → f x = g x) : f = g := by
  funext x
  by_contra different
  let ε := dist (f x) (g x) / 2
  have pos : 0 < ε := half_pos (dist_pos.mpr different)
  let U := {y | ε < dist (f y) (g y)}
  have opened : IsOpen[rationalExtension] U := isOpen_lt continuous_const (first.dist second)
  have hit : x ∈ U := half_lt_self (dist_pos.mpr different)
  let S := range ((↑) : ℚ → ℝ)
  have inside : @closure ℝ rationalExtension U ⊆ {y | ε ≤ dist (f y) (g y)} :=
    closure_minimal (fun _ member => le_of_lt member) (isClosed_le continuous_const (first.dist second))
  have member : x ∈ @closure ℝ rationalExtension U := subset_closure hit
  rw [denseOpenClosure Rat.denseRange_cast opened] at inside member
  obtain ⟨z,inOpen⟩ := closure_nonempty_iff.mp (show (closure (interior (U ∪ Sᶜ))).Nonempty
    from ⟨x,member⟩)
  obtain ⟨y,near,irr⟩ := dense_irrational.inter_open_nonempty _ isOpen_interior ⟨z,inOpen⟩
  have small : ε ≤ dist (f y) (g y) := inside (subset_closure near)
  exact pos.not_ge (by simpa [agree y irr] using small)

theorem problem_14_3_12 :
    let i := (Subtype.val : IrrationalNumbers → ℝ)
    Continuous[inferInstance,rationalExtension] i ∧ ¬ Function.Surjective i ∧
      ¬ @DenseRange _ _ rationalExtension i ∧
      (∀ f g : ℝ → ℝ, Continuous[rationalExtension,rationalExtension] f →
        Continuous[rationalExtension,rationalExtension] g → f ∘ i = g ∘ i → f = g) ∧
      (∀ f g : ℝ → IrrationalNumbers, Continuous[rationalExtension,inferInstance] f →
        Continuous[rationalExtension,inferInstance] g → f ∘ i = g ∘ i → f = g) := by
  intro i
  have cont : Continuous[inferInstance,rationalExtension] i := by
    apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto i (𝓝 x) (@nhds ℝ rationalExtension x.val)
    rw [p111_l37 (show x.val ∉ range ((↑) : ℚ → ℝ) from x.property)]
    exact continuous_subtype_val.tendsto x
  have forget : Continuous[rationalExtension,inferInstance] (id : ℝ → ℝ) :=
    continuous_id_of_le inf_le_left
  refine ⟨cont,?_,?_,?_,?_⟩
  · intro onto
    obtain ⟨z,zero⟩ := onto 0
    exact z.property ⟨0,by rw [Rat.cast_zero]; exact zero.symm⟩
  · intro dense
    obtain ⟨_,⟨q,rfl⟩,z,same⟩ := mem_closure_iff.mp (dense 0) _
      (extraOpen _ (range ((↑) : ℚ → ℝ))) ⟨0,Rat.cast_zero⟩
    exact z.property ⟨q,same.symm⟩
  · intro f g first second same
    exact irrationalAgreement (forget.comp first) (forget.comp second)
      fun x irr => congrFun same ⟨x,irr⟩
  intro f g first second same
  have equal := irrationalAgreement (continuous_subtype_val.comp first)
    (continuous_subtype_val.comp second) (fun x irr => congrArg Subtype.val (congrFun same ⟨x,irr⟩))
  exact funext fun x => Subtype.ext (congrFun equal x)
abbrev IrrationalsEpicWithoutDenseImage := problem_14_3_12 -- 333:51-334:17 | The two possible target carriers reduce cancellation to real tests; any nonzero difference persists at an irrational.

end Wilansky.TopologyForAnalysis.Chapter14

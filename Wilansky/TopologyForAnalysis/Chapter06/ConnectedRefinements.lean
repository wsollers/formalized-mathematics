import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homeomorph.TransferInstance

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set TopologicalSpace Topology Function Real

theorem problem_6_7_117 {X : Type*} {t u : TopologicalSpace X} {S : Set X}
    (inhabited : S.Nonempty) (proper : S ≠ univ) (closed : IsClosed[t] S) (opened : IsOpen[u] S) :
    ¬ @PreconnectedSpace X (t ⊓ u) := by
  letI := t ⊓ u
  intro connected
  have both : IsClopen S := ⟨closed.mono inf_le_left,opened.mono inf_le_right⟩
  exact proper (both.eq_univ inhabited)
abbrev ComplementaryOpennessDisconnectsSup := @problem_6_7_117

abbrev Angles := Icc (-(π/2)) (π/2)
private def angle (n : ℤ) : Angles :=
  ⟨arctan n,(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
private theorem uniqueAngle : Injective angle := by
  intro m n same
  apply Int.cast_injective (α := ℝ)
  apply arctan_strictMono.injective
  exact congrArg (fun x : Angles => x.val) same
private def previous : Equiv.Perm ℤ where
  toFun n := n - 1
  invFun n := n + 1
  left_inv := fun n => by simp
  right_inv := fun n => by simp

open Classical in
def problem_6_7_205 : Equiv.Perm Angles :=
  previous.extendDomain (Equiv.ofInjective angle uniqueAngle)
abbrev ShiftIntegerAngles := problem_6_7_205
theorem problem_6_7_205_cut (x : Angles) : (ShiftIntegerAngles x).val < 0 ↔ x.val ≤ 0 := by
  classical
  by_cases marked : x ∈ range angle
  · obtain ⟨n,rfl⟩ := marked
    have shifted : ShiftIntegerAngles (angle n) = angle (n-1) :=
      previous.extendDomain_apply_image (Equiv.ofInjective angle uniqueAngle) n
    rw [shifted]
    change arctan ((n-1 : ℤ) : ℝ) < 0 ↔ arctan (n:ℝ) ≤ 0
    rw [arctan_lt_zero,arctan_le_zero]
    exact_mod_cast (show n - 1 < 0 ↔ n ≤ 0 by omega)
  have fixed : ShiftIntegerAngles x = x :=
    previous.extendDomain_apply_not_subtype (Equiv.ofInjective angle uniqueAngle) marked
  have different : x.val ≠ 0 := fun zero => marked ⟨0,Subtype.ext (by simp [angle,zero])⟩
  rw [fixed]
  exact ⟨le_of_lt,fun weak => lt_of_le_of_ne weak different⟩
abbrev ShiftOpensClosedHalf := problem_6_7_205_cut

private theorem transportedProperties {X Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    [CompactSpace Y] [MetrizableSpace Y] (e : X ≃ Y) :
    letI := e.topologicalSpace
    ConnectedSpace X ∧ CompactSpace X ∧ MetrizableSpace X := by
  letI := e.topologicalSpace
  let homeo := e.homeomorph
  exact ⟨homeo.connectedSpace_iff.mpr inferInstance,homeo.symm.compactSpace,
    homeo.isEmbedding.metrizableSpace⟩

theorem problem_6_7_118 :
    ∃ t u : TopologicalSpace Angles,
      (@ConnectedSpace Angles t ∧ @CompactSpace Angles t ∧ @MetrizableSpace Angles t) ∧
      (@ConnectedSpace Angles u ∧ @CompactSpace Angles u ∧ @MetrizableSpace Angles u) ∧
      ¬ @PreconnectedSpace Angles (t ⊓ u) := by
  haveI : ConnectedSpace Angles :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (show -(π/2) ≤ π/2 by linarith [pi_pos]))
  refine ⟨inferInstance,ShiftIntegerAngles.topologicalSpace,⟨inferInstance,inferInstance,inferInstance⟩,
    transportedProperties ShiftIntegerAngles,?_⟩
  refine problem_6_7_117 (t := inferInstance) (u := ShiftIntegerAngles.topologicalSpace)
    (S := {x : Angles | x.val ≤ 0}) ?_ ?_ ?_ ?_
  · exact ⟨angle 0,by simp [angle]⟩
  · intro full
    have member : angle 1 ∈ {x : Angles | x.val ≤ 0} := by rw [full]; trivial
    exact (arctan_pos.mpr (show 0 < ((1:ℤ):ℝ) by norm_num)).not_ge member
  · exact isClosed_le continuous_subtype_val continuous_const
  exact ⟨{x | x.val < 0},isOpen_lt continuous_subtype_val continuous_const,
    Set.ext problem_6_7_205_cut⟩
abbrev CompactMetricConnectedTopologiesDisconnect := problem_6_7_118

theorem problem_6_7_121 (I X : Type*) [Nonempty I] [TopologicalSpace X] [DiscreteTopology X] :
    DiscreteTopology (PowerDiagonal I X) := by
  let i := Classical.arbitrary I
  apply DiscreteTopology.of_continuous_injective
    ((continuous_apply i).comp (continuous_subtype_val (p := fun v : I → X => ∀ a b, v a = v b)))
  intro x y same
  exact Subtype.ext (funext fun j => (x.property j i).trans
    ((show x.val i = y.val i from same).trans (y.property i j)))
abbrev DiscretePowerDiagonal := problem_6_7_121

theorem problem_6_7_204_b : ∃ t u : TopologicalSpace Bool,
    @T2Space Bool (t ⊓ u) ∧ ¬ @ClosedGraph Bool Bool t u id := by
  refine ⟨inferInstance,⊤,t2Space_antitone inf_le_left (inferInstance : T2Space Bool),fun closed => ?_⟩
  have single := @problem_6_7_103_a Bool Bool inferInstance ⊤ id closed {true} isCompact_singleton
  rw [image_id] at single
  letI : TopologicalSpace Bool := ⊤
  rcases (isOpen_top_iff _).mp single.isOpen_compl with empty | full
  · exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by
      rw [compl_empty_iff.mp empty]; trivial)
  exact (show true ∈ ({true}ᶜ : Set Bool) by rw [full]; trivial) rfl
abbrev HausdorffSupWithoutClosedIdentityGraph := problem_6_7_204_b

end Wilansky.TopologyForAnalysis.Chapter06

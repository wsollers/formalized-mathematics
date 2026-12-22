import Kinsey.TopologyOfSurfaces.Chapter03.Examples
import Mathlib.Topology.ContinuousOn

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem definition_3_13 (f : X → Y) :
    Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) := continuous_def
abbrev ContinuousByOpenPreimages := @definition_3_13

def p048_l10 (x : ℝ) : Bool := if x < 0 then false else true
abbrev Jump := p048_l10

theorem p048_l14 :
    p048_l10 ⁻¹' {false} = Iio 0 ∧ p048_l10 ⁻¹' {true} = Ici 0 := by
  constructor <;> ext x <;> by_cases h : x < 0 <;> simp [p048_l10,h,← not_lt]
abbrev JumpFibers := p048_l14

theorem p048_l16 : IsOpen (Iio (0 : ℝ)) ∧ ¬ IsOpen (Ici (0 : ℝ)) ∧ ¬ Continuous p048_l10 := by
  have hn : ¬ IsOpen (Ici (0 : ℝ)) := by
    intro h
    have h0 : (0 : ℝ) ∈ interior (Ici 0) := h.interior_eq.symm ▸ self_mem_Ici
    rw [interior_Ici] at h0
    exact lt_irrefl _ (mem_Ioi.mp h0)
  refine ⟨isOpen_Iio,hn,fun h => hn ?_⟩
  rw [← p048_l14.2]
  exact (isOpen_discrete _).preimage h
abbrev UsualJumpDiscontinuous := p048_l16

theorem p048_l19 : IsOpen[lowerLine] (Iio (0 : ℝ)) ∧ IsOpen[lowerLine] (Ici (0 : ℝ)) ∧
    Continuous[lowerLine, inferInstance] p048_l10 := by
  letI := lowerLine
  have l : IsOpen[lowerLine] (Iio (0 : ℝ)) := by
    apply p046_l22_basis.isOpen_iff.mpr
    intro x hx
    have hneg := mem_Iio.mp hx
    exact ⟨Ico x 0,⟨x,0,hneg,rfl⟩,⟨le_rfl,hneg⟩,fun _ h => mem_Iio.mpr h.2⟩
  have r : IsOpen[lowerLine] (Ici (0 : ℝ)) := by
    apply p046_l22_basis.isOpen_iff.mpr
    intro x hx
    have he : x < x + 1 := by linarith
    exact ⟨Ico x (x+1),⟨x,x+1,he,rfl⟩,⟨le_rfl,he⟩,
      fun _ h => mem_Ici.mpr ((mem_Ici.mp hx).trans h.1)⟩
  refine ⟨l,r,continuous_def.mpr ?_⟩
  intro U _
  apply p046_l22_basis.isOpen_iff.mpr
  intro x hx
  obtain ⟨V,hV,hxV,hsub⟩ := p046_l22_basis.isOpen_iff.mp
    (show IsOpen[lowerLine] (p048_l10 ⁻¹' {p048_l10 x}) by
      cases p048_l10 x
      · rwa [p048_l14.1]
      · rwa [p048_l14.2]) x rfl
  exact ⟨V,hV,hxV,hsub.trans (preimage_mono (singleton_subset_iff.mpr hx))⟩
abbrev LowerLimitJumpContinuous := p048_l19

theorem exercise_3_8 [DiscreteTopology X] [DiscreteTopology Y] (f : X → Y) :
    Continuous f := continuous_of_discreteTopology
abbrev EveryDiscreteMapContinuous := @exercise_3_8

theorem exercise_3_9 (f : X → Y) :
    Continuous f ↔ ∀ C, IsClosed C → IsClosed (f ⁻¹' C) := continuous_iff_isClosed
abbrev ContinuousByClosedPreimages := @exercise_3_9

theorem exercise_3_10_1 {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) (f : A → Y) (g : B → Y) (hf : Continuous f) (hg : Continuous g)
    (agree : ∀ (x : X) (a : x ∈ A) (b : x ∈ B), f ⟨x,a⟩ = g ⟨x,b⟩) :
    ∃ F : X → Y, Continuous F ∧ (∀ x : A, F x = f x) ∧ ∀ x : B, F x = g x := by
  classical
  have rest (x : X) (h : x ∉ A) : x ∈ B :=
    (show x ∈ A ∪ B by rw [cover]; trivial).resolve_left h
  let F (x : X) := if h : x ∈ A then f ⟨x,h⟩ else g ⟨x,rest x h⟩
  have left (x : A) : F x = f x := by simp [F,x.property]
  have right (x : B) : F x = g x := by
    by_cases h : (x : X) ∈ A
    · simpa [F,h] using agree x h x.property
    · simp [F,h]
  have hA : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_restrict, show A.restrict F = f from funext left]
    exact hf
  have hB : ContinuousOn F B := by
    rw [continuousOn_iff_continuous_restrict, show B.restrict F = g from funext right]
    exact hg
  have h := hA.union_of_isClosed hB ha hb
  rw [cover, continuousOn_univ] at h
  exact ⟨F,h,left,right⟩
abbrev PasteClosedPieces := @exercise_3_10_1

theorem exercise_3_10_2 :
    Iio (0 : ℝ) ∪ Ici 0 = univ ∧ ¬ IsClosed (Iio (0 : ℝ)) ∧ IsClosed (Ici (0 : ℝ)) ∧
    ContinuousOn p048_l10 (Iio 0) ∧ ContinuousOn p048_l10 (Ici 0) ∧ ¬ Continuous p048_l10 := by
  refine ⟨eq_univ_iff_forall.mpr (fun x => lt_or_ge x 0),
    fun h => p048_l16.2.1 (by simpa using h.isOpen_compl), isClosed_Ici, ?_, ?_, p048_l16.2.2⟩
  · exact (continuousOn_const (c := false)).congr fun x hx => if_pos hx
  · exact (continuousOn_const (c := true)).congr fun x hx => if_neg (not_lt.mpr hx)
abbrev OneClosedPieceInsufficient := exercise_3_10_2

end
end Kinsey.TopologyOfSurfaces.Chapter03

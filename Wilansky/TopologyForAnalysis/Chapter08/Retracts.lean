import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter04.UniformContinuity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Chapter04
universe u v w
variable {X : Type u} [TopologicalSpace X]

def problem_8_5_111_def (X : Type u) [TopologicalSpace X] :=
  ∀ (Y : Type v) [TopologicalSpace Y] [T4Space Y] (e : X → Y), IsClosedEmbedding e →
    ∃ r : C(Y,X), ∀ x, r (e x) = x
abbrev AbsoluteRetract := @problem_8_5_111_def.{u,v}

theorem problem_8_5_114 (extension : ∀ (Y : Type v) [TopologicalSpace Y] [NormalSpace Y]
    (D : Set Y), IsClosed D → ∀ f : C(D,X), ∃ F : C(Y,X), F ∘ Subtype.val = f) :
    AbsoluteRetract.{u,v} X := by
  intro Y top normal e closed
  let h := closed.isEmbedding.toHomeomorph
  obtain ⟨r,agrees⟩ := extension Y (range e) closed.isClosed_range
    ⟨h.symm,h.symm.continuous⟩
  exact ⟨r,fun x => (congrFun agrees (h x)).trans (h.symm_apply_apply x)⟩
abbrev ExtensionPropertyImpliesAbsoluteRetract := @problem_8_5_114

theorem problem_8_5_111 {A : Type w} (i : C(X,Cube A)) (r : C(Cube A,X))
    (fixes : ∀ x, r (i x) = x) : AbsoluteRetract.{u,v} X := by
  apply problem_8_5_114
  intro Y top normal D closed f
  choose coordinates agrees using fun a => theorem_8_5_3 closed
    ⟨fun x => (i (f x) a).val,continuous_subtype_val.comp
      ((continuous_apply a).comp (i.continuous.comp f.continuous))⟩
  let extend : Y → Cube A := fun y a => projIcc _ _ zero_le_one (coordinates a y)
  have regular : Continuous extend := continuous_pi fun a =>
    continuous_projIcc.comp (coordinates a).continuous
  have original (x : D) : extend x.val = i (f x) := by
    funext a
    change projIcc _ _ zero_le_one (coordinates a x.val) = i (f x) a
    rw [show coordinates a x.val = (i (f x) a).val from congrFun (agrees a) x]
    exact projIcc_of_mem _ (i (f x) a).property
  exact ⟨⟨r ∘ extend,r.continuous.comp regular⟩,
    funext fun x => (congrArg r (original x)).trans (fixes _)⟩
abbrev CubeRetractsAbsolute := @problem_8_5_111

theorem problem_8_5_111_cube (A : Type u) : AbsoluteRetract.{u,v} (Cube A) :=
  problem_8_5_111 (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl)
abbrev CubesAreAbsoluteRetracts := @problem_8_5_111_cube

theorem problem_8_5_112 (n : ℕ) : AbsoluteRetract.{0,v} (Fin n → ℝ) := by
  intro Y top normal e closed
  obtain ⟨r,agrees⟩ := (ContinuousMap.id (Fin n → ℝ)).exists_extension' closed
  exact ⟨r,fun x => congrFun agrees x⟩
abbrev EuclideanSpacesAbsoluteRetracts := @problem_8_5_112

theorem problem_8_5_113 [CompactSpace X] [T2Space X] : AbsoluteRetract.{u,u} X ↔
    ∃ A : Type u, ∃ i : C(X,Cube A), ∃ r : C(Cube A,X), ∀ x, r (i x) = x := by
  constructor
  · intro absolute
    obtain ⟨r,fixes⟩ := absolute _ Evaluate
      (evaluationContinuous.isClosedEmbedding theorem_8_2_1.injective)
    exact ⟨C(X,unitInterval),⟨Evaluate,evaluationContinuous⟩,r,fixes⟩
  · rintro ⟨_,i,r,fixes⟩; exact problem_8_5_111 i r fixes
abbrev CompactAbsoluteRetractsExactlyCubeRetracts := @problem_8_5_113

theorem problem_8_5_116_bounded {M : Type*} [PseudoMetricSpace M]
    (uniform : ∀ f : C(M,ℝ), f ∈ BoundedContinuousFunctions M → UniformContinuous f) :
    USemimetric M := by
  intro A B left right apart close
  obtain ⟨g,zero,one,bounds⟩ := theorem_4_2_11 left right apart
  have bounded : g ∈ BoundedContinuousFunctions M :=
    ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact (bounds x).2⟩,⟨0,by rintro _ ⟨x,rfl⟩; exact (bounds x).1⟩⟩
  obtain ⟨_,⟨a,first,rfl⟩,_,⟨b,second,rfl⟩,near⟩ :=
    problem_4_2_112_a (uniform g bounded) close 1 one_pos
  rw [zero first,one second,Real.dist_eq] at near
  norm_num at near
abbrev BoundedRealUniformityForcesUSemimetric := @problem_8_5_116_bounded

end Wilansky.TopologyForAnalysis.Chapter08

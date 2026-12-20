import Laures.ABasicCourseInTopology.Chapter03.Regularity
import Laures.ABasicCourseInTopology.Chapter04.SeparationExamples
import Mathlib.Topology.DenseEmbedding

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Chapter03
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def p079_l26 (x : X) (f : C(X,I)) : I := f x
abbrev EvaluationPoint := @p079_l26

def p079_l33 (X : Type*) [TopologicalSpace X] := closure (range (p079_l26 (X := X)))
abbrev CubeClosure := p079_l33

def intoCube (x : X) : CubeClosure X := ⟨p079_l26 x, subset_closure (mem_range_self _)⟩

theorem denseRestriction {A B : Type*} [TopologicalSpace B] (g : A → B) :
    DenseRange (fun x => (⟨g x, subset_closure (mem_range_self x)⟩ : closure (range g))) := by
  apply Subtype.dense_iff.mpr
  rw [← range_comp]
  exact Subset.rfl

theorem p079_l38 (X : Type*) [TopologicalSpace X] :
    CompactSpace (CubeClosure X) ∧ Continuous (intoCube (X := X)) ∧
      DenseRange (intoCube (X := X)) :=
  ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact,
    (continuous_pi fun f : C(X,I) => f.continuous).subtype_mk _, denseRestriction p079_l26⟩
abbrev CompactEvaluationClosure := p079_l38

theorem p079_l25 [T35Space X] : IsEmbedding (intoCube (X := X)) := by
  obtain ⟨J, e, he⟩ := p062_l04_cube_corrected.mp (inferInstance : T35Space X)
  let q (z : CubeClosure X) (i : J) := z.val ⟨fun x => e x i, (continuous_apply i).comp he.continuous⟩
  have hq : Continuous q := continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  exact .of_comp (p079_l38 X).2.1 hq he
abbrev CompactificationEmbedding := @p079_l25

theorem p079_l39_corrected [CompactSpace Y] [T2Space Y] (f : C(X,Y)) :
    ∃! g : C(↥(CubeClosure X),Y), g ∘ intoCube = f := by
  obtain ⟨J, e, he⟩ := p062_l04_cube_corrected.mp (inferInstance : T35Space Y)
  let Q (z : C(X,I) → I) (i : J) :=
    z ⟨fun x => e (f x) i, (continuous_apply i).comp (he.continuous.comp f.continuous)⟩
  have hQ : Continuous Q := continuous_pi fun _ => continuous_apply _
  have hr : CubeClosure X ⊆ Q ⁻¹' range e := by
    apply closure_minimal _ ((isCompact_range he.continuous).isClosed.preimage hQ)
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  let g : C(↥(CubeClosure X),Y) :=
    ⟨fun z => he.toHomeomorph.symm ⟨Q z.val, hr z.property⟩,
     he.toHomeomorph.symm.continuous.comp ((hQ.comp continuous_subtype_val).subtype_mk _)⟩
  have hg : g ∘ intoCube = f := funext fun x => he.toHomeomorph.symm_apply_apply (f x)
  refine ⟨g, hg, fun k hk => ?_⟩
  exact DFunLike.coe_injective ((p079_l38 X).2.2.equalizer k.continuous g.continuous
    (hk.trans hg.symm))
abbrev UniqueCompactHausdorffExtension := @p079_l39_corrected

theorem p079_l39_counterexample : CompactSpace Clump ∧
    ∃ f : C(ℝ,Clump), ¬ ∃! g : C(↥(CubeClosure ℝ),Clump), g ∘ intoCube = f := by
  classical
  let a : Clump := WithTopology.toTopology ⊤ false
  let b : Clump := WithTopology.toTopology ⊤ true
  let S := range (intoCube (X := ℝ))
  have hn : ¬ S = univ := by
    intro h
    letI := (p079_l38 ℝ).1
    have he := (p079_l25 (X := ℝ)).toHomeomorphOfSurjective (range_eq_univ.mp h)
    exact figure_4_4_real.2.2.1 he.symm.compactSpace
  obtain ⟨z,hz⟩ := not_forall.mp (mt eq_univ_of_forall hn)
  let k : C(↥(CubeClosure ℝ),Clump) :=
    ⟨fun y => if y ∈ S then a else b,continuous_of_indiscreteTopology⟩
  refine ⟨inferInstance, ContinuousMap.const ℝ a, fun h => ?_⟩
  have he := h.unique (y₁ := ContinuousMap.const _ a) (y₂ := k) rfl
    (funext fun x => if_pos (show intoCube x ∈ S from mem_range_self x))
  have hab : a = b := (DFunLike.congr_fun he z).trans (if_neg hz)
  exact Bool.false_ne_true (congrArg WithTopology.ofTopology hab)
abbrev CompactWithoutUniqueness := p079_l39_counterexample

end Laures.ABasicCourseInTopology.Chapter04

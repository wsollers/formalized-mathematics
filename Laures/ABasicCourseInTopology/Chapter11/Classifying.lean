import Laures.ABasicCourseInTopology.Chapter11.Nerves
import Laures.ABasicCourseInTopology.Chapter11.Products
import Laures.ABasicCourseInTopology.Chapter06.Homotopy

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Limits Simplicial Opposite MonoidalCategory Chapter04
open scoped unitInterval ContinuousMap
universe u
variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private def intervalPoint (time : I) : Glued (Δ[1] : SSet.{u}) :=
  (gluedSimplex 1).symm (stdSimplexHomeomorphUnitInterval.symm time)

private lemma joinEndpoint {X : SSet.{u}} {degree : SimplexCategory}
    (simplex : X.obj (op degree)) (weights : GeometricSimplex degree.len) (index : Fin 2) :
    joinPoints (chart simplex weights)
      ((gluedSimplex 1).symm (stdSimplex.vertex index)) =
    chart (X := X ⊗ Δ[1]) (simplex, SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const degree ⦋1⦌ index)) weights := by
  apply (RealizationProduct _ _).injective
  apply forgetK.injective
  change splitPoints _ _ (joinPoints _ _) = splitPoints _ _ _
  rw [splitJoin]
  apply Prod.ext
  · rfl
  apply (gluedSimplex 1).injective
  rw [Homeomorph.apply_symm_apply]
  let collapse := SimplexCategory.const degree ⦋0⦌ 0
  let vertex := SimplexCategory.const ⦋0⦌ ⦋1⦌ index
  have point : stdSimplex.map collapse.toOrderHom weights = stdSimplex.vertex 0 :=
    Subsingleton.elim _ _
  have equal := stdSimplex.map_comp_apply collapse.toOrderHom vertex.toOrderHom weights
  rw [point, stdSimplex.map_vertex] at equal
  exact equal

def p240_l14 {first second : C ⥤ D} (transformation : first ⟶ second) :
    (mapGlued (nerveMap first)).Homotopy (mapGlued (nerveMap second)) where
  toFun pair := mapGlued (NerveHomotopy transformation)
    (joinPoints pair.2 (intervalPoint pair.1))
  continuous_toFun := by
    letI : LocalGeneration (SSet.toTop.obj (nerve C)) := RealizationLocallyGenerated _
    letI : LocalGeneration (Glued (nerve C)) :=
      theorem_4_5_5_a (gluedHomeomorph (nerve C)).symm.isQuotientMap
    have continuousTime : Continuous (intervalPoint.{u}) :=
      (gluedSimplex 1).symm.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
    let lifted := fun pair : Glued (nerve C) × ULift.{u} I =>
      pairK pair.1 (intervalPoint.{u} pair.2.down)
    letI : LocalGeneration (Glued (nerve C) × ULift.{u} I) := GeneratedTimesLocal
    have continuousPair : Continuous lifted := pairContinuous continuous_fst
      (continuousTime.comp (continuous_uliftDown.comp continuous_snd))
    exact (mapGlued (NerveHomotopy transformation)).continuous.comp
      ((GeneratedProductDescent _ _).comp
        (continuousPair.comp (continuous_snd.prodMk (continuous_uliftUp.comp continuous_fst))))
  map_zero_left point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
      change mapGlued _ (joinPoints (chart (X := nerve C) diagram weights) (intervalPoint 0)) = _
      have start : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 :=
        stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr rfl
      rw [intervalPoint, start, joinEndpoint]
      exact congrArg (fun label => chart (X := nerve D) (degree := degree) label weights)
        (CylinderEnds transformation (op degree) diagram).1
  map_one_left point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
      change mapGlued _ (joinPoints (chart (X := nerve C) diagram weights) (intervalPoint 1)) = _
      have finish : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 :=
        stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr rfl
      rw [intervalPoint, finish, joinEndpoint]
      exact congrArg (fun label => chart (X := nerve D) (degree := degree) label weights)
        (CylinderEnds transformation (op degree) diagram).2
abbrev ClassifyingHomotopy := @p240_l14

private lemma nerveIdentity (C : Type u) [SmallCategory C] :
    mapGlued (nerveMap (𝟭 C)) = ContinuousMap.id _ := by
  ext point
  induction point using Quot.ind with | _ piece => rfl

private lemma nerveComposite (first : C ⥤ D) (second : D ⥤ C) :
    mapGlued (nerveMap (first ⋙ second)) =
      (mapGlued (nerveMap second)).comp (mapGlued (nerveMap first)) := by
  ext point
  induction point using Quot.ind with | _ piece => rfl

def p241_l04 (equivalence : C ≌ D) : Glued (nerve C) ≃ₕ Glued (nerve D) where
  toFun := mapGlued (nerveMap equivalence.functor)
  invFun := mapGlued (nerveMap equivalence.inverse)
  left_inv := by
    rw [← nerveComposite, ← nerveIdentity]
    exact ⟨ClassifyingHomotopy equivalence.unitIso.inv⟩
  right_inv := by
    rw [← nerveComposite, ← nerveIdentity]
    exact ⟨ClassifyingHomotopy equivalence.counitIso.hom⟩
abbrev EquivalenceOfClassifyingSpaces := @p241_l04

theorem p241_l05 (object : C) (extreme : Nonempty (IsInitial object) ∨ Nonempty (IsTerminal object)) :
    ContractibleSpace (Glued (nerve C)) := by
  let center := chart (X := nerve C) (ComposableArrows.mk₀ object) (stdSimplex.vertex 0)
  let constant : C ⥤ C := (Functor.const C).obj object
  have collapse : mapGlued (nerveMap constant) = ContinuousMap.const _ center := by
    ext point
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
      have move := chart_reindex (X := nerve C) (SimplexCategory.const degree ⦋0⦌ 0)
        (ComposableArrows.mk₀ object) weights
      rw [Subsingleton.elim (stdSimplex.map _ weights) (stdSimplex.vertex (0 : Fin 1))] at move
      exact move
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center, ?_⟩
  rw [← collapse, ← nerveIdentity]
  rcases extreme with initialWitness | terminalWitness
  · obtain ⟨initial⟩ := initialWitness
    let maps : constant ⟶ 𝟭 C :=
      { app := initial.to, naturality := fun _ _ _ => initial.hom_ext _ _ }
    exact ⟨(ClassifyingHomotopy maps).symm⟩
  · obtain ⟨terminal⟩ := terminalWitness
    let maps : 𝟭 C ⟶ constant :=
      { app := terminal.from, naturality := fun _ _ _ => terminal.hom_ext _ _ }
    exact ⟨ClassifyingHomotopy maps⟩
abbrev ContractibleFromExtremeObject := @p241_l05

end Laures.ABasicCourseInTopology.Chapter11

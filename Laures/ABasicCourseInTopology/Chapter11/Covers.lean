import Laures.ABasicCourseInTopology.Chapter11.Resolutions
import Laures.ABasicCourseInTopology.Chapter11.Nerves
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Topology Set
universe u
variable {X J : Type u} [TopologicalSpace X] (cover : J → Set X)

def p241_l26 : C((Σ index, ↥(cover index)), X) :=
  ⟨fun entry => entry.2.val, continuous_sigma (fun _ => continuous_subtype_val)⟩
abbrev CoverProjection := @p241_l26

theorem coverProjection_surjective (covers : ⋃ index, cover index = univ) :
    Function.Surjective (CoverProjection cover) := by
  intro point
  obtain ⟨index,member⟩ := mem_iUnion.mp (covers.symm ▸ mem_univ point :
    point ∈ ⋃ index, cover index)
  exact ⟨⟨index, point, member⟩, rfl⟩

def doubleOverlap :
    (Σ first, Σ second, ↥(cover first ∩ cover second)) ≃ DoubleFiber (CoverProjection cover) where
  toFun entry := ⟨(⟨entry.1, entry.2.2.val, entry.2.2.property.1⟩,
    ⟨entry.2.1, entry.2.2.val, entry.2.2.property.2⟩), rfl⟩
  invFun pair := ⟨pair.val.1.1, pair.val.2.1, pair.val.1.2.val, pair.val.1.2.property,
    (show pair.val.1.2.val = pair.val.2.2.val from pair.property).symm ▸ pair.val.2.2.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨first, left, leftIn⟩, ⟨second, right, rightIn⟩⟩, same⟩
    change left = right at same
    subst right
    rfl

def p241_l32 :
    (Σ first, Σ second, ↥(cover first ∩ cover second)) ≃ₜ DoubleFiber (CoverProjection cover) := by
  apply (doubleOverlap cover).toHomeomorphOfContinuousOpen
  · refine continuous_sigma fun first => continuous_sigma fun second => ?_
    have left : Continuous (fun point : ↥(cover first ∩ cover second) =>
        (⟨point.val, point.property.1⟩ : cover first)) := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val
    have right : Continuous (fun point : ↥(cover first ∩ cover second) =>
        (⟨point.val, point.property.2⟩ : cover second)) := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val
    apply Continuous.subtype_mk
    exact ((continuous_sigmaMk (σ := fun index => ↥(cover index)) (i := first)).comp left).prodMk
      ((continuous_sigmaMk (σ := fun index => ↥(cover index)) (i := second)).comp right)
  · refine isOpenMap_sigma.mpr fun first => isOpenMap_sigma.mpr fun second => ?_
    intro subset opened
    obtain ⟨ambient, ambientOpen, rfl⟩ := isOpen_induced_iff.mp opened
    let left := @Sigma.mk J (fun index => ↥(cover index)) first ''
      ((Subtype.val : cover first → X) ⁻¹' ambient)
    let right := Set.range (@Sigma.mk J (fun index => ↥(cover index)) second)
    have leftOpen : IsOpen left := isOpenMap_sigmaMk _ (ambientOpen.preimage continuous_subtype_val)
    have rightOpen : IsOpen right := isOpenMap_sigmaMk.isOpen_range
    convert (leftOpen.prod rightOpen).preimage
      (continuous_subtype_val (p := fun pair => CoverProjection cover pair.1 =
        CoverProjection cover pair.2)) using 1
    ext pair
    constructor
    · rintro ⟨point, member, rfl⟩
      exact ⟨⟨_, member, rfl⟩, ⟨_, rfl⟩⟩
    · rintro ⟨⟨leftPoint, member, leftEq⟩, ⟨rightPoint, rightEq⟩⟩
      have same : leftPoint.val = rightPoint.val := by
        have equality := pair.property
        rw [← leftEq, ← rightEq] at equality
        exact equality
      refine ⟨⟨leftPoint.val, leftPoint.property, same.symm ▸ rightPoint.property⟩, member, ?_⟩
      apply Subtype.ext
      have sameRight : (⟨leftPoint.val, same.symm ▸ rightPoint.property⟩ : cover second) =
          rightPoint := Subtype.ext same
      exact Prod.ext leftEq ((congrArg (@Sigma.mk J (fun index => ↥(cover index)) second)
        sameRight).trans rightEq)
abbrev PairwiseIntersections := @p241_l32

def p242_l21 (indices : Set J) : Set X := ⋂ index ∈ indices, cover index
abbrev CoverIntersection := @p242_l21

theorem p242_l26 (index : J) : CoverIntersection cover {index} = cover index := by
  simp [CoverIntersection, p242_l21]
abbrev SingletonIntersection := @p242_l26

abbrev p242_l27 := {region : Set X // region.Nonempty ∧
  ∃ indices : Set J, indices.Finite ∧ CoverIntersection cover indices = region}
abbrev IntersectionPoset := @p242_l27

def p242_l28_corrected : SSet.{u} where
  obj degree := {tuple : Fin (degree.unop.len + 1) → J //
    ∃ point, ∀ position, point ∈ cover (tuple position)}
  map restriction := ↾fun tuple => ⟨tuple.val ∘ restriction.unop.toOrderHom, by
    obtain ⟨point, belongs⟩ := tuple.property
    exact ⟨point, fun position => belongs _⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev OrderedCoverNerve := @p242_l28_corrected

theorem p242_l30 {m n : ℕ} (restriction : ⦋m⦌ ⟶ ⦋n⦌)
    (simplex : OrderedCoverNerve cover _⦋n⦌) :
    ((OrderedCoverNerve cover).map restriction.op simplex).val =
      simplex.val ∘ restriction.toOrderHom := rfl
abbrev CoverNerveReindexing := @p242_l30

theorem p242_l28_counterexample :
    let repeated : Bool → Set Unit := fun _ => Set.univ
    ¬ Nonempty ((nerve (IntersectionPoset repeated)) _⦋0⦌ ≃ OrderedCoverNerve repeated _⦋0⦌) := by
  intro repeated
  rintro ⟨equivalence⟩
  let point (index : Bool) : OrderedCoverNerve repeated _⦋0⦌ :=
    ⟨fun _ => index, (), fun _ => trivial⟩
  have unique (first second : IntersectionPoset repeated) : first = second := by
    apply Subtype.ext
    obtain ⟨⟨⟩,memberFirst⟩ := first.property.1
    obtain ⟨⟨⟩,memberSecond⟩ := second.property.1
    exact Set.ext fun ⟨⟩ => ⟨fun _ => memberSecond, fun _ => memberFirst⟩
  have same : point true = point false :=
    equivalence.symm.injective (nerveEquiv.injective (unique _ _))
  exact Bool.false_ne_true.symm (congrArg (fun simplex => simplex.val 0) same)
abbrev RepeatedCoverDistinguishesNerves := p242_l28_counterexample

end Laures.ABasicCourseInTopology.Chapter11

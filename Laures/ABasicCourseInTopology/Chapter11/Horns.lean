import Laures.ABasicCourseInTopology.Chapter11.Faces
import Laures.ABasicCourseInTopology.Chapter11.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Topology.Order.Lattice

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
open scoped SSet.modelCategoryQuillen
universe u

abbrev p236_l17 {n : ℕ} (index : Fin (n + 1)) :=
  SSet.stdSimplex.face.{u} ({index}ᶜ : Finset _)
abbrev OppositeFace := @p236_l17

theorem p236_l19_counterexample :
    (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex) ≠ OppositeFace 0 := by
  intro equal
  let vertex := (SSet.stdSimplex.obj₀Equiv.{u} (n := 2)).symm 0
  have member : vertex ∈ Λ[2, 0].obj (op ⦋0⦌) := by rw [SSet.horn_obj_zero]; trivial
  rw [equal, OppositeFace, p236_l17, SSet.stdSimplex.mem_face_iff] at member
  have impossible : (0 : Fin 3) ∈ ({0}ᶜ : Finset (Fin 3)) := member 0
  simp at impossible
abbrev HornContainsItsDistinguishedVertex := p236_l19_counterexample

-- The omitted vertex is different from the index because of Errata Laures-041.
theorem p236_l19_corrected {n degree : ℕ} (index : Fin (n + 1))
    (simplex : (Δ[n] _⦋degree⦌ : Type u)) :
    simplex ∈ Λ[n, index].obj _ ↔ ∃ other ≠ index, other ∉ Set.range simplex := by
  rw [SSet.mem_horn_iff_notMem_range]
  exact ⟨fun ⟨vertex, different, absent⟩ => ⟨vertex, different, absent⟩,
    fun ⟨vertex, different, absent⟩ => ⟨vertex, different, absent⟩⟩
abbrev HornOmitsAnotherVertex := @p236_l19_corrected

abbrev p236_l23 {X Y : SSet.{u}} (projection : X ⟶ Y) :=
  HomotopicalAlgebra.Fibration projection
abbrev KanFibration := @p236_l23
abbrev p236_l28 := SSet.KanComplex.{u}
abbrev FibrantSimplicialSet := p236_l28

-- A fork has two edges with a common initial point, but no edge from 1 to 2.
def forkMap {n : ℕ} (high low : Fin (n + 1)) : (Λ[2, 0] : SSet.{u}) ⟶ Δ[n] where
  app degree := ↾fun simplex =>
    let vertices := SSet.stdSimplex.asOrderHom simplex.val
    SSet.stdSimplex.objMk ⟨fun point =>
      if vertices point = 0 then 0 else if vertices point = 1 then high else low, by
      intro first last ordered
      obtain ⟨missing, different, absent⟩ :=
        (p236_l19_corrected 0 simplex.val).mp simplex.property
      have fork : ∀ a b c : Fin 3, a ≤ b → c ≠ 0 → a ≠ c → b ≠ c → a = 0 ∨ a = b := by
        decide
      rcases fork _ _ missing (vertices.monotone ordered) different
          (fun equality => absent ⟨first, equality⟩) (fun equality => absent ⟨last, equality⟩)
          with initial | same
      · simp only [if_pos initial]
        exact Fin.zero_le _
      · simp only [same, le_refl]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem figure_11_3 {n : ℕ} (high low : Fin (n + 1)) (reversed : low < high) :
    ¬ ∃ extension : (Δ[2] : SSet.{u}) ⟶ Δ[n],
      forkMap high low = Λ[2, 0].ι ≫ extension := by
  rintro ⟨extension, extendsFork⟩
  obtain ⟨arrow, rfl, _⟩ := exercise_11_1_171 extension
  let vertex (point : Fin 3) : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm point, by rw [SSet.horn_obj_zero]; trivial⟩
  have value (point : Fin 3) := congrArg (fun transformation :
      (Λ[2, 0] : SSet.{u}) ⟶ Δ[n] => transformation.app (op ⦋0⦌) (vertex point) 0) extendsFork
  have first : high = arrow.toOrderHom 1 := value 1
  have last : low = arrow.toOrderHom 2 := value 2
  exact reversed.not_ge (first.trans_le ((arrow.toOrderHom.monotone
    (show (1 : Fin 3) ≤ 2 by decide)).trans_eq last.symm))
abbrev ReversedForkCannotExtend := @figure_11_3

theorem p236_l32 (n : ℕ) : ¬ SSet.KanComplex (Δ[n + 1] : SSet.{u}) := by
  intro fibrant
  exact figure_11_3 1 (0 : Fin (n + 2)) (by simp [Fin.lt_def])
    (SSet.KanComplex.hornFilling (forkMap 1 0))
abbrev PositiveSimplexNotFibrant := p236_l32

variable {n : ℕ} (index : Fin (n + 2))

private def otherVertices := Finset.univ.erase index
private theorem othersNonempty : (otherVertices index).Nonempty := by
  obtain ⟨other, different⟩ := exists_ne index
  exact ⟨other, by simp [otherVertices, different]⟩

private def minimumWeight (point : GeometricSimplex (n + 1)) :=
  (otherVertices index).inf' (othersNonempty index) point.val

private theorem minimumNonneg (point : GeometricSimplex (n + 1)) :
    0 ≤ minimumWeight index point :=
  Finset.le_inf' (othersNonempty index) point.val (fun vertex _ => stdSimplex.zero_le point vertex)

private def redistributed (point : GeometricSimplex (n + 1)) (vertex : Fin (n + 2)) :=
  point vertex - minimumWeight index point +
    (if vertex = index then (n + 2 : ℝ) * minimumWeight index point else 0)

def hornRetraction : C(GeometricSimplex (n + 1), Walls ({index}ᶜ : Set (Fin (n + 2)))) where
  toFun point := ⟨⟨redistributed index point, by
    intro vertex
    by_cases distinguished : vertex = index
    · simp only [redistributed, distinguished, if_true]
      nlinarith [stdSimplex.zero_le point index, minimumNonneg index point,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (minimumNonneg index point)]
    · simp only [redistributed, if_neg distinguished, add_zero]
      exact sub_nonneg.mpr (Finset.inf'_le _ (by simp [otherVertices, distinguished])), by
    simp [redistributed, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, stdSimplex.sum_eq_one]
    ring⟩, by
    obtain ⟨vertex, member, minimum⟩ :=
      Finset.exists_mem_eq_inf' (othersNonempty index) point.val
    have other := (Finset.mem_erase.mp member).1
    refine ⟨vertex, other, ?_⟩
    change redistributed index point vertex = 0
    have attained : minimumWeight index point = point vertex := minimum
    rw [redistributed, if_neg other, attained, sub_self, add_zero]⟩
  continuous_toFun := by
    have continuousMin : Continuous (minimumWeight index) :=
      Continuous.finset_inf'_apply (f := fun vertex (point : GeometricSimplex (n + 1)) =>
        point.val vertex) (othersNonempty index)
        (fun vertex _ => (continuous_apply vertex).comp continuous_subtype_val)
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro vertex
    simp only [redistributed]
    have coordinate : Continuous (fun point : GeometricSimplex (n + 1) => point.val vertex) :=
      (continuous_apply vertex).comp continuous_subtype_val
    apply (coordinate.sub continuousMin).add
    split
    · exact continuous_const.mul continuousMin
    · exact continuous_const

lemma hornRetraction_fixed (point : Walls ({index}ᶜ : Set (Fin (n + 2)))) :
    hornRetraction index point.val = point := by
  obtain ⟨vertex, other, zero⟩ := point.property
  have minimum : minimumWeight index point.val = 0 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩)).trans_eq zero)
      (minimumNonneg index point.val)
  apply Subtype.ext
  apply stdSimplex.ext
  funext coordinate
  change redistributed index point.val coordinate = _
  simp [redistributed, minimum]

def retractGlued : gluing.obj (Δ[n + 1] : SSet.{u}) ⟶ gluing.obj (Λ[n + 1, index] : SSet) :=
  TopCat.ofHom ⟨fun point => (RealizedHorn index).symm
    (hornRetraction index (barycentricProjection (n + 1) point)),
    (RealizedHorn index).symm.continuous.comp ((hornRetraction index).continuous.comp
      (barycentricProjection (n + 1)).continuous)⟩

theorem retractGlued_left :
    gluing.{u}.map Λ[n + 1, index].ι ≫ retractGlued index = 𝟙 _ := by
  ext point
  change (RealizedHorn index).symm (hornRetraction index ((RealizedHorn index) point).val) = point
  rw [hornRetraction_fixed, Homeomorph.symm_apply_apply]

theorem p236_l34 (space : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj space) := by
  apply SSet.KanComplex.iff.mpr
  intro n index family compatible
  let extension := gluingAdjunction.homEquiv _ space
    (retractGlued index ≫ (gluingAdjunction.homEquiv _ space).symm compatible.desc)
  have restrict : Λ[n + 1, index].ι ≫ extension = compatible.desc := by
    apply (gluingAdjunction.homEquiv _ space).symm.injective
    rw [gluingAdjunction.homEquiv_naturality_left_symm]
    simp only [extension, Equiv.symm_apply_apply, ← Category.assoc, retractGlued_left,
      Category.id_comp]
  refine ⟨extension, fun vertex other => ?_⟩
  rw [← SSet.horn.ι_ι index vertex other, Category.assoc, restrict, compatible.ι_desc]
abbrev SingularSetIsKan := p236_l34

end Laures.ABasicCourseInTopology.Chapter11

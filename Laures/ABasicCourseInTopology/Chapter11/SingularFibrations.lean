import Laures.ABasicCourseInTopology.Chapter11.Comparison
import Laures.ABasicCourseInTopology.Chapter11.Cells
import Laures.ABasicCourseInTopology.Chapter09.Fibrations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Set Chapter09
open scoped SSet.modelCategoryQuillen unitInterval
universe u

variable {n : ℕ} (index : Fin (n + 2))

-- All coordinates except the distinguished one determine a point of the simplex.
private def extendFree (free : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  index.insertNth (α := fun _ => ℝ) (1 - ∑ i, free i) free

private lemma extendFreeRest (free : Fin (n + 1) → ℝ) : extendFree index free index = 1 - ∑ i, free i :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _

private lemma extendFreeAt (free : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    extendFree index free (index.succAbove i) = free i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _

private def complete (free : Fin (n + 1) → ℝ) (nonneg : ∀ i, 0 ≤ free i) (small : ∑ i, free i ≤ 1) :
    GeometricSimplex (n + 1) :=
  ⟨extendFree index free, by
    intro vertex
    cases vertex using index.succAboveCases with
    | x => rw [extendFreeRest]; exact sub_nonneg.mpr small
    | p i => rw [extendFreeAt]; exact nonneg i, by
    rw [Fin.sum_univ_succAbove _ index,extendFreeRest]
    simp_rw [extendFreeAt]
    exact sub_add_cancel _ _⟩

private lemma completeContinuous {Z : Type*} [TopologicalSpace Z] {free : Z → Fin (n + 1) → ℝ}
    (continuous : Continuous free) (nonneg : ∀ z i, 0 ≤ free z i) (small : ∀ z, ∑ i, free z i ≤ 1) :
    Continuous (fun z => complete index (free z) (nonneg z) (small z)) := by
  have each (i : Fin (n + 1)) : Continuous fun z => free z i := (continuous_apply i).comp continuous
  apply Continuous.subtype_mk
  apply continuous_pi
  intro vertex
  cases vertex using index.succAboveCases with
  | x =>
    simp_rw [extendFreeRest]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => each i)
  | p i => simp_rw [extendFreeAt]; exact each i

private lemma freeSum (z : GeometricSimplex (n + 1)) : ∑ i, z (index.succAbove i) ≤ 1 := by
  have total := stdSimplex.sum_eq_one z
  rw [Fin.sum_univ_succAbove _ index] at total
  linarith [stdSimplex.zero_le z index]

private lemma sameFree {y z : GeometricSimplex (n + 1)}
    (same : ∀ i, y (index.succAbove i) = z (index.succAbove i)) : y = z := by
  apply stdSimplex.ext
  funext vertex
  cases vertex using index.succAboveCases with
  | x =>
    have left := stdSimplex.sum_eq_one y
    have right := stdSimplex.sum_eq_one z
    rw [Fin.sum_univ_succAbove _ index] at left right
    rw [Finset.sum_congr rfl fun i _ => same i] at left
    linarith
  | p i => exact same i

private lemma coordinateContinuous (vertex : Fin (n + 2)) :
    Continuous (fun z : GeometricSimplex (n + 1) => z vertex) :=
  (continuous_apply vertex).comp continuous_subtype_val

private def least (free : Fin (n + 1) → ℝ) := Finset.univ.inf' Finset.univ_nonempty free

private lemma leastLe (free : Fin (n + 1) → ℝ) (i) : least free ≤ free i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private lemma leastAttained (free : Fin (n + 1) → ℝ) : ∃ i, least free = free i := by
  obtain ⟨i,_,same⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty free
  exact ⟨i,same⟩

private lemma leastContinuous : Continuous (least (n := n)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => continuous_apply i

private def height (z : GeometricSimplex (n + 1)) := least fun i => z (index.succAbove i)

private lemma heightBounds (z : GeometricSimplex (n + 1)) : 0 ≤ height index z ∧ height index z ≤ 1 := by
  obtain ⟨i,same⟩ := leastAttained fun i => z (index.succAbove i)
  rw [height,same]
  exact ⟨stdSimplex.zero_le z _,stdSimplex.le_one z _⟩

private lemma heightContinuous : Continuous (height index) :=
  leastContinuous.comp (continuous_pi fun _ => coordinateContinuous _)

private lemma heightOnHorn (w : Walls ({index}ᶜ : Set (Fin (n + 2)))) : height index w.val = 0 := by
  obtain ⟨vertex,other,zero⟩ := w.property
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (show vertex ≠ index from other)
  exact le_antisymm ((leastLe _ i).trans_eq zero) (heightBounds index w.val).1

-- Lower every free coordinate by the same amount until one of them vanishes.
private def sunkFree (z : I × GeometricSimplex (n + 1)) (i : Fin (n + 1)) : ℝ :=
  z.2 (index.succAbove i) - max (height index z.2 - z.1.val) 0

private lemma sunkNonneg (z : I × GeometricSimplex (n + 1)) (i) : 0 ≤ sunkFree index z i := by
  have low : height index z.2 ≤ z.2 (index.succAbove i) := leastLe _ i
  have := z.1.property.1
  exact sub_nonneg.mpr (max_le (by linarith) (stdSimplex.zero_le _ _))

private lemma sunkContinuous : Continuous (sunkFree index) :=
  continuous_pi fun _ => ((coordinateContinuous _).comp continuous_snd).sub
    ((((heightContinuous index).comp continuous_snd).sub continuous_fst.subtype_val).max continuous_const)

private def sink : C(I × GeometricSimplex (n + 1),GeometricSimplex (n + 1)) :=
  ⟨_,completeContinuous index (sunkContinuous index) (sunkNonneg index) fun z =>
    (Finset.sum_le_sum fun _ _ => sub_le_self _ (le_max_right _ _)).trans (freeSum index z.2)⟩

private lemma sinkFree (t : I) (z : GeometricSimplex (n + 1)) (i) :
    sink index (t,z) (index.succAbove i) =
      z (index.succAbove i) - max (height index z - t.val) 0 := extendFreeAt index (sunkFree index (t,z)) i

private lemma sinkInHorn (z : GeometricSimplex (n + 1)) :
    ∃ vertex ∈ ({index}ᶜ : Set (Fin (n + 2))), sink index (0,z) vertex = 0 := by
  obtain ⟨i,same⟩ := leastAttained fun i => z (index.succAbove i)
  refine ⟨index.succAbove i,Fin.succAbove_ne index i,?_⟩
  have nonneg := (heightBounds index z).1
  rw [sinkFree,Icc.coe_zero,sub_zero,max_eq_left nonneg,height,same,sub_self]

private lemma sinkStops {t : I} {z : GeometricSimplex (n + 1)} (late : height index z ≤ t.val) :
    sink index (t,z) = z := by
  apply sameFree index
  intro i
  rw [sinkFree,max_eq_right (sub_nonpos.mpr late),sub_zero]

private def toBox : C(GeometricSimplex (n + 1),Box (n + 1)) :=
  ⟨fun z i => ⟨z (index.succAbove i),stdSimplex.zero_le _ _,stdSimplex.le_one _ _⟩,
    continuous_pi fun _ => (coordinateContinuous _).subtype_mk _⟩

private def boxTotal (c : Box (n + 1)) : ℝ := max 1 (∑ i, (c i).val)
private lemma boxPositive (c : Box (n + 1)) : 0 < boxTotal c := zero_lt_one.trans_le (le_max_left _ _)
private def boxFree (c : Box (n + 1)) (i : Fin (n + 1)) : ℝ := (c i).val / boxTotal c

private lemma boxContinuous : Continuous (boxFree (n := n)) := by
  have total : Continuous (boxTotal (n := n)) :=
    continuous_const.max (continuous_finsetSum _ fun i _ => (continuous_apply i).subtype_val)
  exact continuous_pi fun i => (continuous_apply i).subtype_val.div total fun c => (boxPositive c).ne'

private def fromBox : C(Box (n + 1),GeometricSimplex (n + 1)) :=
  ⟨_,completeContinuous index boxContinuous
    (fun c i => div_nonneg (c i).property.1 (boxPositive c).le) fun c => by
      simp_rw [boxFree]
      rw [← Finset.sum_div]
      exact (div_le_one (boxPositive c)).mpr (le_max_right _ _)⟩

private lemma fromToBox (z : GeometricSimplex (n + 1)) : fromBox index (toBox index z) = z := by
  apply sameFree index
  intro i
  refine (extendFreeAt index (boxFree (toBox index z)) i).trans ?_
  change z (index.succAbove i) / max 1 (∑ i, z (index.succAbove i)) = _
  rw [max_eq_left (freeSum index z),div_one]

def LiftsSimplexHorns {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y) :=
  ∀ (n : ℕ) (index : Fin (n + 2)) (filling : C(GeometricSimplex (n + 1),Y))
    (prescribed : C(Walls ({index}ᶜ : Set (Fin (n + 2))),X)),
    (∀ w, p (prescribed w) = filling w.val) →
      ∃ lift : C(GeometricSimplex (n + 1),X),
        (∀ z, p (lift z) = filling z) ∧ ∀ w : Walls ({index}ᶜ : Set (Fin (n + 2))), lift w.val = prescribed w

theorem fibrationLiftsSimplexHorns {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (fibration : SerreFibration p) : LiftsSimplexHorns p := by
  intro n index filling prescribed agrees
  let sunk : C(GeometricSimplex (n + 1),Walls ({index}ᶜ : Set (Fin (n + 2)))) :=
    ⟨fun z => ⟨sink index (0,z),sinkInHorn index z⟩,
      ((sink index).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨lift,over,initial⟩ := fibration.2 (n + 1) (prescribed.comp (sunk.comp (fromBox index)))
    ((filling.comp (sink index)).comp
      ⟨fun z => (z.1,fromBox index z.2),continuous_fst.prodMk ((fromBox index).continuous.comp continuous_snd)⟩)
    (fun c => (agrees (sunk (fromBox index c))).symm)
  let stop : C(GeometricSimplex (n + 1),I) :=
    ⟨fun z => ⟨height index z,heightBounds index z⟩,(heightContinuous index).subtype_mk _⟩
  refine ⟨⟨fun z => lift (stop z,toBox index z),
    lift.continuous.comp (stop.continuous.prodMk (toBox index).continuous)⟩,fun z => ?_,fun w => ?_⟩
  · refine (congrFun over (stop z,toBox index z)).trans ?_
    change filling (sink index (stop z,fromBox index (toBox index z))) = filling z
    rw [fromToBox,sinkStops index (le_refl (height index z))]
  · have started : stop w.val = 0 := Subtype.ext (heightOnHorn index w)
    change lift (stop w.val,toBox index w.val) = prescribed w
    rw [started,initial]
    refine congrArg prescribed (Subtype.ext ?_)
    change sink index (0,fromBox index (toBox index w.val)) = w.val
    rw [fromToBox,sinkStops index (heightOnHorn index w).le]

private def slope (n : ℕ) : ℝ := 2 * (n + 1)
private lemma slopePositive (n : ℕ) : 0 < slope n := by unfold slope; positivity

-- Move the cylinder along the diagonal; its height becomes the least free coordinate.
private def raise (z : I × Box n) : Fin (n + 1) → ℝ :=
  Fin.cons z.1.val fun i => (z.2 i).val + z.1.val

private lemma raiseBounds (z : I × Box n) (i) : z.1.val ≤ raise z i ∧ raise z i ≤ 2 := by
  have low := z.1.property.1
  have high := z.1.property.2
  cases i using Fin.cases with
  | zero => exact ⟨le_rfl,by change z.1.val ≤ 2; linarith⟩
  | succ j =>
    have below := (z.2 j).property.1
    have above := (z.2 j).property.2
    change z.1.val ≤ (z.2 j).val + z.1.val ∧ (z.2 j).val + z.1.val ≤ 2
    constructor <;> linarith

private lemma raiseContinuous : Continuous (raise (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst.subtype_val
  | succ j => exact ((continuous_apply j).comp continuous_snd).subtype_val.add continuous_fst.subtype_val

private def embed : C(I × Box n,GeometricSimplex (n + 1)) :=
  ⟨_,completeContinuous 0 (free := fun z i => raise z i / slope n)
    (continuous_pi fun i => ((continuous_apply i).comp raiseContinuous).div_const _)
    (fun z i => div_nonneg (z.1.property.1.trans (raiseBounds z i).1) (slopePositive n).le) fun z => by
      rw [← Finset.sum_div,div_le_one (slopePositive n)]
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => (raiseBounds z i).2).trans_eq ?_
      simp [slope]
      ring⟩

private def flatten : C(GeometricSimplex (n + 1),I × Box n) :=
  ⟨fun z => (projIcc 0 1 zero_le_one (slope n * height 0 z),
      fun i => projIcc 0 1 zero_le_one (slope n * (z i.succ.succ - z 1))),
    (continuous_projIcc.comp (continuous_const.mul (heightContinuous 0))).prodMk
      (continuous_pi fun _ => continuous_projIcc.comp
        (continuous_const.mul ((coordinateContinuous _).sub (coordinateContinuous _))))⟩

private lemma embedFree (z : I × Box n) (i : Fin (n + 1)) : embed z i.succ = raise z i / slope n :=
  extendFreeAt 0 (fun i => raise z i / slope n) i

private lemma embedHeight (z : I × Box n) : height 0 (embed z) = z.1.val / slope n := by
  apply le_antisymm
  · exact (leastLe _ 0).trans_eq (embedFree z 0)
  · obtain ⟨i,same⟩ := leastAttained fun i => embed z (Fin.succAbove 0 i)
    rw [height,same]
    change _ ≤ embed z i.succ
    rw [embedFree]
    exact div_le_div_of_nonneg_right (raiseBounds z i).1 (slopePositive n).le

private lemma flattenEmbed (z : I × Box n) : flatten (embed z) = z := by
  have nonzero := (slopePositive n).ne'
  apply Prod.ext
  · change projIcc 0 1 zero_le_one (slope n * height 0 (embed z)) = z.1
    rw [embedHeight,mul_div_cancel₀ _ nonzero]
    exact projIcc_val _ z.1
  · funext i
    change projIcc 0 1 zero_le_one (slope n * (embed z i.succ.succ - embed z (Fin.succ 0))) = z.2 i
    rw [embedFree,embedFree,← sub_div,mul_div_cancel₀ _ nonzero]
    change projIcc 0 1 zero_le_one ((z.2 i).val + z.1.val - z.1.val) = z.2 i
    rw [add_sub_cancel_right]
    exact projIcc_val _ (z.2 i)

theorem simplexHornsGiveFibration {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (continuous : Continuous p) (lifts : LiftsSimplexHorns p) : SerreFibration p := by
  refine ⟨continuous,fun n initial motion start => ?_⟩
  have bottom (w : Walls ({0}ᶜ : Set (Fin (n + 2)))) : (flatten w.val).1 = 0 := by
    change projIcc 0 1 zero_le_one (slope n * height 0 w.val) = 0
    rw [heightOnHorn,mul_zero]
    exact projIcc_left (zero_le_one' ℝ)
  obtain ⟨lift,over,extendsHorn⟩ := lifts n 0 (motion.comp flatten)
    ⟨fun w => initial (flatten w.val).2,
      initial.continuous.comp (flatten.continuous.comp continuous_subtype_val).snd⟩
    (fun w => (start _).symm.trans (congrArg motion (Prod.ext (bottom w).symm rfl)))
  refine ⟨lift.comp embed,funext fun z => ?_,fun point => ?_⟩
  · exact (over (embed z)).trans (congrArg motion (flattenEmbed z))
  · have inHorn : embed (0,point) (Fin.succ 0) = 0 := by
      rw [embedFree]
      exact zero_div _
    exact (extendsHorn ⟨embed (0,point),Fin.succ 0,Fin.succ_ne_zero _,inHorn⟩).trans
      (congrArg (fun z => initial z.2) (flattenEmbed (0,point)))

theorem p236_l35 {source target : TopCat.{u}} (projection : source ⟶ target) :
    KanFibration (SingularFunctor.map projection) ↔ SerreFibration projection := by
  have translate : KanFibration (SingularFunctor.map projection) ↔
      ∀ n : ℕ, ∀ index : Fin (n + 2),
        HasLiftingProperty (gluing.map Λ[n + 1, index].ι) projection := by
    rw [KanFibration, p236_l23, SSet.modelCategoryQuillen.fibration_iff]
    constructor
    · intro lifts n index
      exact (gluingAdjunction.hasLiftingProperty_iff _ projection).mpr
        (lifts _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ index))
    · intro lifts left right inclusion member
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at member
      obtain ⟨n, ⟨index⟩⟩ := member
      exact (gluingAdjunction.hasLiftingProperty_iff _ projection).mp (lifts n index)
  let wall {n : ℕ} (index : Fin (n + 2)) :
      C(Glued (Λ[n + 1, index] : SSet.{u}),Walls ({index}ᶜ : Set (Fin (n + 2)))) := RealizedHorn index
  let solid (n : ℕ) : C(Glued (Δ[n + 1] : SSet.{u}),GeometricSimplex (n + 1)) := gluedSimplex (n + 1)
  let cowall {n : ℕ} (index : Fin (n + 2)) :
      C(Walls ({index}ᶜ : Set (Fin (n + 2))),Glued (Λ[n + 1, index] : SSet.{u})) := (RealizedHorn index).symm
  let cosolid (n : ℕ) : C(GeometricSimplex (n + 1),Glued (Δ[n + 1] : SSet.{u})) := (gluedSimplex (n + 1)).symm
  have atHorn {n : ℕ} (index : Fin (n + 2)) (point : Glued (Λ[n + 1, index] : SSet.{u})) :
      cosolid n (wall index point).val = mapGlued Λ[n + 1, index].ι point :=
    (gluedSimplex (n + 1)).symm_apply_apply (mapGlued Λ[n + 1, index].ι point)
  rw [translate]
  constructor
  · intro lifts
    refine simplexHornsGiveFibration projection.hom.continuous fun n index filling prescribed agrees => ?_
    let top : gluing.obj (Λ[n + 1, index] : SSet.{u}) ⟶ source := TopCat.ofHom (prescribed.comp (wall index))
    let bottom : gluing.obj (Δ[n + 1] : SSet.{u}) ⟶ target := TopCat.ofHom (filling.comp (solid n))
    have square : CommSq top (gluing.map Λ[n + 1, index].ι) projection bottom :=
      ⟨TopCat.hom_ext (ContinuousMap.ext fun point => agrees (wall index point))⟩
    obtain ⟨⟨lift,left,right⟩⟩ := ((lifts n index).sq_hasLift square).exists_lift
    refine ⟨lift.hom.comp (cosolid n),fun z => ?_,fun w => ?_⟩
    · refine (ConcreteCategory.congr_hom right (cosolid n z)).trans ?_
      exact congrArg filling ((gluedSimplex (n + 1)).apply_symm_apply z)
    · obtain ⟨point,rfl⟩ := (RealizedHorn.{u} index).surjective w
      exact (congrArg lift (atHorn index point)).trans (ConcreteCategory.congr_hom left point)
  · intro fibration n index
    refine ⟨fun {top bottom} square => ⟨?_⟩⟩
    obtain ⟨lift,over,extendsHorn⟩ := fibrationLiftsSimplexHorns fibration n index
      (bottom.hom.comp (cosolid n)) (top.hom.comp (cowall index)) (by
        intro w
        obtain ⟨point,rfl⟩ := (RealizedHorn.{u} index).surjective w
        have back : cowall index (wall index point) = point := (RealizedHorn index).symm_apply_apply point
        refine (congrArg (fun z => projection (top z)) back).trans ?_
        exact (ConcreteCategory.congr_hom square.w point).trans (congrArg bottom (atHorn index point)).symm)
    refine ⟨⟨TopCat.ofHom (lift.comp (solid n)),?_,?_⟩⟩
    · refine TopCat.hom_ext (ContinuousMap.ext fun point => ?_)
      refine (extendsHorn (wall index point)).trans ?_
      exact congrArg top ((RealizedHorn index).symm_apply_apply point)
    · refine TopCat.hom_ext (ContinuousMap.ext fun point => ?_)
      refine (over (solid n point)).trans ?_
      exact congrArg bottom ((gluedSimplex (n + 1)).symm_apply_apply point)
abbrev FibrationIffSingularKan := @p236_l35

end Laures.ABasicCourseInTopology.Chapter11

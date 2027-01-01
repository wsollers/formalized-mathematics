import Laures.ABasicCourseInTopology.Chapter11.Triangulation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Set MeasureTheory Topology
universe u
variable {X : SSet.{u}} {k n : ℕ}

namespace CutTest

-- Move all the cuts to the left by the same amount. On the reference
-- simplex the i-th sample stays in the i-th interval throughout the test.
structure Window (k : ℕ) where
  weights : GeometricSimplex k
  width : ℝ
  positive : 0 < width
  small : ∀ i, width ≤ weights i

variable (w : Window k)

private lemma lower (i : Fin (k + 1)) : w.width ≤ cumulative w.weights i :=
  (w.small i).trans (Finset.single_le_sum (f := w.weights.val)
    (s := Finset.univ.filter fun j => j ≤ i)
    (fun j _ => stdSimplex.zero_le w.weights j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))

private lemma upper (t : ↥(Ico 0 w.width)) (i : Fin (k + 1)) :
    cumulative w.weights i - t.val ≤ 1 :=
  (sub_le_self _ t.property.1).trans
    ((cumulativeMono _ (Fin.le_last i)).trans_eq (cumulativeLast _))

private def sample (t : ↥(Ico 0 w.width)) (x : GeometricSimplex n) : ⦋k⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => selector x _ (upper w t i), by
    intro i j h
    apply (select_le _ _ _).mpr
    exact (sub_le_sub (cumulativeMono w.weights h) (le_refl t.val)).trans
      ((select_le x (upper w t j) _).mp le_rfl)⟩

private lemma sampleSelf (t : ↥(Ico 0 w.width)) : sample w t w.weights = 𝟙 ⦋k⦌ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change selector w.weights _ (upper w t i) = i
  refine le_antisymm ((select_le _ _ _).mpr (sub_le_self _ t.property.1)) ?_
  by_contra! earlier
  cases i using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le _)) earlier
  | succ j =>
    have reached := (select_le w.weights (upper w t j.succ) j.castSucc).mp
      (Fin.le_castSucc_iff.mpr earlier)
    rw [cumulativeSucc] at reached
    linarith [t.property.2, w.small j.succ]

private def reading (t : ↥(Ico 0 w.width)) : Glued X → X _⦋k⦌ :=
  Quot.lift (fun p : Pieces X => X.map (sample w t p.2).op p.1.2) (by
    intro a b related
    cases related with
    | reindex arrow label x =>
      have natural : sample w t (stdSimplex.map arrow.toOrderHom x) =
          sample w t x ≫ arrow := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact selectorImage arrow.toOrderHom x
          (sub_pos.mpr (t.property.2.trans_le (lower w i))) (upper w t i)
      change X.map (sample w t x).op (X.map arrow.op label) =
        X.map (sample w t (stdSimplex.map arrow.toOrderHom x)).op label
      rw [natural]
      exact (ConcreteCategory.congr_hom (X.map_comp arrow.op (sample w t x).op) label).symm)

private def errors (label : X _⦋k⦌) (p : Glued X) : Set ℝ :=
  {t | ∃ h : t ∈ Ico 0 w.width, reading w ⟨t,h⟩ p ≠ label}

private lemma bounded (label : X _⦋k⦌) (p : Glued X) :
    volume (errors w label p) < ⊤ :=
  lt_of_le_of_lt (measure_mono (show errors w label p ⊆ Icc 0 w.width from
    fun _ ⟨h,_⟩ => ⟨h.1,h.2.le⟩)) isCompact_Icc.measure_lt_top

private def neighborhood (label : X _⦋k⦌) : Set (Glued X) :=
  {p | volume.real (errors w label p) < w.width / 2}

private lemma center (label : X _⦋k⦌) : chart label w.weights ∈ neighborhood w label := by
  have none : errors w label (chart label w.weights) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro t ⟨h,wrong⟩
    apply wrong
    change X.map (sample w ⟨t,h⟩ w.weights).op label = label
    rw [sampleSelf]
    exact X.map_id_apply _ _
  change volume.real (errors w label (chart label w.weights)) < _
  rw [none,measureReal_empty]
  exact half_pos w.positive

private lemma apart {a b : X _⦋k⦌} (different : a ≠ b) :
    Disjoint (neighborhood w a) (neighborhood w b) := by
  apply disjoint_left.mpr
  intro p first second
  have cover : Ico 0 w.width ⊆ errors w a p ∪ errors w b p := by
    intro t ht
    by_cases same : reading w ⟨t,ht⟩ p = a
    · exact .inr ⟨ht,fun h => different (same.symm.trans h)⟩
    · exact .inl ⟨ht,same⟩
  have bound := (measureReal_mono cover
    (measure_union_lt_top (bounded w a p) (bounded w b p)).ne).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Ico_of_le w.positive.le,sub_zero] at bound
  exact (not_lt_of_ge bound) ((add_lt_add first second).trans_eq (add_halves _))

-- A reading can change only if a moving cut passes one of the samples.
private def swept (x y : GeometricSimplex n) (ij : Fin (k + 1) × Fin (n + 1)) :=
  uIcc (cumulative w.weights ij.1 - cumulative x ij.2)
    (cumulative w.weights ij.1 - cumulative y ij.2)

private lemma stable (x y : GeometricSimplex n) (t : ↥(Ico 0 w.width))
    (miss : t.val ∉ ⋃ ij, swept w x y ij) : sample w t x = sample w t y := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change selector x _ (upper w t i) = selector y _ (upper w t i)
  have agree (j : Fin (n + 1)) :
      selector x _ (upper w t i) ≤ j ↔ selector y _ (upper w t i) ≤ j := by
    rw [select_le, select_le]
    have outside : t.val ∉ uIcc (cumulative w.weights i - cumulative x j)
        (cumulative w.weights i - cumulative y j) :=
      fun hit => miss (mem_iUnion.mpr ⟨(i,j),hit⟩)
    constructor
    · intro h
      by_contra! bad
      exact outside (mem_uIcc_of_le (by linarith) (by linarith))
    · intro h
      by_contra! bad
      exact outside (mem_uIcc_of_ge (by linarith) (by linarith))
  exact le_antisymm ((agree _).mpr le_rfl) ((agree _).mp le_rfl)

private lemma opened (label : X _⦋k⦌) : IsOpen (neighborhood w label) := by
  apply (isQuotientMap_quot_mk (r := Identification X)).isCoinducing.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  rintro ⟨⟨n⟩,simplex⟩
  change IsOpen ((chart simplex) ⁻¹' neighborhood w label)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let cost (y : GeometricSimplex n) := volume.real (errors w label (chart simplex x)) +
    ∑ ij, volume.real (swept w x y ij)
  have cont : Continuous cost := by
    unfold cost
    refine continuous_const.add (continuous_finsetSum _ ?_)
    intro ij _
    simp only [swept, Real.volume_real_interval]
    have coord : Continuous (fun y : GeometricSimplex n => cumulative y ij.2) := by
      unfold cumulative
      exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
    exact ((continuous_const.sub coord).sub continuous_const).abs
  have atCenter : cost x < w.width / 2 := by
    simpa [cost, swept, Real.volume_real_interval] using
      (show volume.real (errors w label (chart simplex x)) < w.width / 2 from hx)
  refine Filter.mem_of_superset ((isOpen_lt cont continuous_const).mem_nhds atCenter) ?_
  intro y hy
  have cover : errors w label (chart simplex y) ⊆
      errors w label (chart simplex x) ∪ ⋃ ij, swept w x y ij := by
    rintro t ⟨ht,wrong⟩
    by_cases hit : t ∈ ⋃ ij, swept w x y ij
    · exact .inr hit
    refine .inl ⟨ht,?_⟩
    change X.map (sample w ⟨t,ht⟩ x).op simplex ≠ label
    rw [stable w x y ⟨t,ht⟩ hit]
    exact wrong
  have compact : IsCompact (⋃ ij, swept w x y ij) := isCompact_iUnion fun _ => isCompact_uIcc
  exact lt_of_le_of_lt ((measureReal_mono cover (measure_union_lt_top
    (bounded w label _) compact.measure_lt_top).ne).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl
        (measureReal_iUnion_fintype_le (swept w x y))))) hy

theorem hausdorff (X : SSet.{u}) : T2Space (Glued X) := by
  constructor
  intro p q distinct
  obtain ⟨⟨a,x⟩,rfl⟩ := (QuotientOfNondegenerateCells X).surjective p
  obtain ⟨⟨b,y⟩,rfl⟩ := (QuotientOfNondegenerateCells X).surjective q
  obtain ⟨k,z,cutsEq,pos⟩ := SortedCutDifferences x y
  obtain ⟨i,_,least⟩ := Finset.univ.exists_min_image z.val Finset.univ_nonempty
  let test : Window k := ⟨z,z i,pos i,fun j => least j (Finset.mem_univ j)⟩
  let f : ⦋k⦌ ⟶ ⦋a.dim⦌ := SimplexCategory.Hom.mk (cutProjection z x)
  let g : ⦋k⦌ ⟶ ⦋b.dim⦌ := SimplexCategory.Hom.mk (cutProjection z y)
  have left : chart (X.map f.op a.simplex) z = assemble (X := X) ⟨a,x⟩ := by
    rw [chart_reindex]
    exact congrArg (chart a.simplex) (cutProjection_recovers z pos x
      (by rw [cutsEq]; exact Finset.subset_union_left))
  have right : chart (X.map g.op b.simplex) z = assemble (X := X) ⟨b,y⟩ := by
    rw [chart_reindex]
    exact congrArg (chart b.simplex) (cutProjection_recovers z pos y
      (by rw [cutsEq]; exact Finset.subset_union_right))
  have different : X.map f.op a.simplex ≠ X.map g.op b.simplex := by
    intro same
    rw [same] at left
    exact distinct (left.symm.trans right)
  refine ⟨neighborhood test (X.map f.op a.simplex),neighborhood test (X.map g.op b.simplex),
    opened test _,opened test _,?_,?_,apart test different⟩
  · rw [← left]; exact center test _
  · rw [← right]; exact center test _

end CutTest

theorem p233_l10 (X : SSet.{u}) : T2Space (SSet.toTop.obj X) := by
  letI := CutTest.hausdorff X
  exact (gluedHomeomorph X).t2Space
abbrev HausdorffRealization := p233_l10

end Laures.ABasicCourseInTopology.Chapter11

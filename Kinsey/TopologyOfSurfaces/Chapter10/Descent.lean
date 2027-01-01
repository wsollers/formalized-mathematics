import Kinsey.TopologyOfSurfaces.Chapter10.Antipodes
import Kinsey.TopologyOfSurfaces.Chapter06.Torsion
import Kinsey.TopologyOfSurfaces.Chapter07.DoubleCovers
import Kinsey.TopologyOfSurfaces.Chapter07.Geometry
import Kinsey.TopologyOfSurfaces.Chapter07.Cellular
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Chapter03 Chapter04 Chapter06 Chapter07 Set Topology
noncomputable section

theorem figure_10_6 : Continuous lines ∧ Function.Surjective lines ∧
    ∀ x y, lines x = lines y ↔ x = y ∨ x = opposite y := figure_7_20
abbrev AntipodalProjectiveFibers := figure_10_6

namespace ProjectiveCells

def arc (s : unitInterval) := equator (spinHalf s)
def seam (z : Circle) := project (Chapter01.rim z)

def upper : Fin 3 → Set Globe :=
  ![{equator 1},arc '' Ioo 0 1,{x | 0 < x.val.2}]

def upstairs : Cells (Fin 3 × Bool) Globe where
  dim i := i.1.val
  core i := if i.2 then opposite '' upper i.1 else upper i.1
  faces i := {j | j.1 < i.1}

def downstairs : Cells (Fin 3) ProjectivePlane where
  dim i := i.val
  core := ![{seam 1},range seam \ {seam 1},project '' {z | ‖z.val‖ < 1}]
  faces i := {j | j < i}

lemma onNorth (z : Chapter01.Disc) : lines (north z) = project z := by
  rw [lines,capPoint,if_pos (show 0 ≤ (north z).val.2 from Real.sqrt_nonneg _)]
  rfl

lemma onEquator (z : Circle) : lines (equator z) = seam z := by
  rw [lines,capPoint,if_pos (show 0 ≤ (equator z).val.2 from le_rfl)]
  rfl

lemma seam_eq (z w : Circle) : seam z = seam w ↔ doubleAngle z = doubleAngle w := by
  rw [seam,seam,figure_4_29.1,double_fiber]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact .inl (Circle.coe_injective (congrArg (fun p : Chapter01.Disc => p.val) h))
    · exact .inr (Circle.coe_injective h)
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr ⟨Circle.norm_coe _,rfl⟩

lemma arc_image : lines '' (arc '' Ioo 0 1) = range seam \ {seam 1} := by
  have start : spinHalf 0 = 1 := by simp [spinHalf]
  have wrap (s : unitInterval) : doubleAngle (spinHalf s) = loopMap s := spin_square s
  have marked (s : unitInterval) : seam (spinHalf s) = seam 1 ↔ Chapter03.ends s 0 := by
    rw [seam_eq,wrap,← loop_ker,← wrap 0,start]
  ext y
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    rw [arc,onEquator]
    refine ⟨mem_range_self _,fun h => ?_⟩
    rcases (marked s).mp h with e|⟨e,_⟩|⟨e,_⟩
    · exact hs.1.ne' e
    · exact hs.1.ne' e
    · exact hs.2.ne e
  · rintro ⟨⟨z,rfl⟩,hne⟩
    obtain ⟨s,hs⟩ := loop_surj (doubleAngle z)
    have eq := (seam_eq (spinHalf s) z).mpr ((wrap s).trans hs)
    have ne : ¬ Chapter03.ends s 0 := fun h => hne (eq.symm.trans ((marked s).mpr h))
    have inside : s ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1) (fun h => ne (.inl h.symm)),
       lt_of_le_of_ne (show s ≤ (1 : unitInterval) from s.property.2) (fun h => ne (.inr (.inr ⟨h,rfl⟩)))⟩
    exact ⟨_,⟨s,inside,rfl⟩,(onEquator _).trans eq⟩

lemma upper_image (i : Fin 3) : lines '' upper i = downstairs.core i := by
  fin_cases i
  · change lines '' {equator 1} = {seam 1}
    rw [image_singleton,onEquator]
  · exact arc_image
  · change lines '' {x | 0 < x.val.2} = project '' {z | ‖z.val‖ < 1}
    rw [← north_core,image_image]
    simp only [onNorth]

end ProjectiveCells

open ProjectiveCells in
theorem p210_l02 :
    definition_7_1_a upstairs downstairs lines ∧
    (∀ i, lines '' upstairs.core i = downstairs.core i.1) ∧
    (∀ z, lines (north z) = project z) ∧
    (∀ z, north (Chapter01.rim z) = equator z ∧ lines (equator z) = seam z) ∧
    arc 0 = equator 1 ∧ arc 1 = opposite (equator 1) := by
  have images (i : Fin 3 × Bool) : lines '' upstairs.core i = downstairs.core i.1 := by
    rcases i with ⟨i,b⟩
    cases b
    · exact upper_image i
    · change lines '' (opposite '' upper i) = downstairs.core i
      have pair (x : Globe) : lines (opposite x) = lines x := (figure_10_6.2.2 _ _).mpr (.inr rfl)
      rw [image_image]
      simp only [pair]
      exact upper_image i
  refine ⟨⟨figure_10_6.1,fun i => ⟨i.1,images i,le_rfl⟩⟩,images,onNorth,
    fun z => ⟨Subtype.ext ?_,onEquator z⟩,by simp [arc,spinHalf],?_⟩
  · simp [north,Chapter01.rim,shrink,equator]
  · have h : spinHalf 1 = -1 := by
      apply Circle.coe_injective
      simp [spinHalf,Circle.coe_exp,Complex.exp_pi_mul_I]
    apply Subtype.ext
    simp [arc,h,equator,opposite]
abbrev AntipodalCellProjection := p210_l02

theorem figure_10_7 : Continuous doubleAngle ∧ Function.Surjective doubleAngle ∧
    ∀ z w, doubleAngle z = doubleAngle w ↔ z = w ∨ z = -w :=
  ⟨double_cont,double_surj,double_fiber⟩
abbrev SquaringIdentifiesExactlyAntipodes := figure_10_7

theorem p210_l10 :
    oppositeEnds (1,1) = 0 ∧ total (1,1) = 2 ∧
    (∀ s : unitInterval, doubleAngle (spinHalf s) = loopMap s ∧
      doubleAngle (-spinHalf s) = loopMap s) := by
  refine ⟨by simp [oppositeEnds],by simp [total],fun s => ⟨spin_square s,?_⟩⟩
  exact ((double_fiber _ _).mpr (.inr rfl)).trans (spin_square s)
abbrev BothSemicirclesWindOnce := p210_l10

theorem p210_l12 {Y : Type} [TopologicalSpace Y] (u : Globe → Y)
    (hu : Continuous u) (he : ∀ x, u (opposite x) = u x) :
    ∃! g : ProjectivePlane → Y, Continuous g ∧ g ∘ lines = u := by
  letI : CompactSpace Globe := exercise_4_4_sphere.1
  choose s hs using figure_10_6.2.1
  have e : (u ∘ s) ∘ lines = u := by
    funext x
    rcases (figure_10_6.2.2 _ x).mp (hs (lines x)) with h|h
    · exact congrArg u h
    · exact (congrArg u h).trans (he x)
  have q := IsQuotientMap.of_surjective_continuous figure_10_6.2.1 figure_10_6.1
  refine ⟨u ∘ s,⟨q.continuous_iff.mpr (by rw [e]; exact hu),e⟩,fun g hg => ?_⟩
  funext y
  exact (congrArg g (hs y)).symm.trans (congrFun hg.2 (s y))
abbrev EvenMapsDescendUniquely := @p210_l12

theorem p210_l15 (f : Globe → Circle) (h : definition_10_7 opposite Neg.neg f) :
    ∃! g : ProjectivePlane → Circle, Continuous g ∧ g ∘ lines = doubleAngle ∘ f := by
  apply p210_l12 _ (double_cont.comp h.1)
  exact fun x => (double_fiber _ _).mpr (.inr (h.2 x))
abbrev ProjectiveSquareCommutes := p210_l15

theorem p211_l05 : oppositeEnds (1,0) = (-1,1) ∧ total (1,0) = 1 ∧
    (0 : ℤ →ₗ[ℤ] ℤ) (total (1,0)) = 0 ∧ residue 2 (total (1,0)) ≠ 0 := by
  simp [oppositeEnds,total,residue]
abbrev OpenArcProjectsToNonzeroCycle := p211_l05

theorem p211_l09 (g : ZMod 2 →+ ℤ) : g = 0 := by
  have double : ∀ z : ZMod 2, z+z = 0 := by decide
  apply AddMonoidHom.ext
  intro z
  have h := g.map_add z z
  rw [double,map_zero] at h
  change g z = 0
  omega
abbrev ProjectiveFirstGroupMapsTrivially := p211_l09

theorem p211_l13_counterexample :
    ∃ p : _root_.Path (1 : Circle) 1, Function.Surjective (p.trans p.symm) ∧
      (p.trans p.symm).Homotopic (_root_.Path.refl 1) := by
  let p : _root_.Path (1 : Circle) 1 :=
    ⟨⟨loopMap,loop_cont⟩,by simp [loopMap,Wrap,p057_l14],
      by simp [loopMap,Wrap,p057_l14,Circle.exp_two_pi]⟩
  refine ⟨p,?_,_root_.Path.Homotopic.trans_symm p⟩
  rw [← Set.range_eq_univ,_root_.Path.trans_range,
    Set.range_eq_univ.mpr (show Function.Surjective p from loop_surj),univ_union]
abbrev WholeCircuitWithCancellingReturn := p211_l13_counterexample

-- Opposite ends of the half loop: changed because of Errata Kinsey-045.
theorem p211_l18 (z : Pair) (h : oppositeEnds z = (-1,1) ∨ oppositeEnds z = (1,-1)) :
    oppositeEnds z ≠ 0 ∧ Odd (total z) ∧ total z ≠ 0 := by
  simp [oppositeEnds,Prod.ext_iff] at h
  refine ⟨by simp [oppositeEnds,Prod.ext_iff]; omega,?_,by simp [total]; omega⟩
  rcases h with h|h
  · exact ⟨z.2,by simp [total]; omega⟩
  · exact ⟨z.1,by simp [total]; omega⟩
abbrev AntipodalEndpointChainHasOddWinding := p211_l18

theorem p211_l24 (f : Pair →ₗ[ℤ] Pair) (g : ℤ →ₗ[ℤ] ℤ)
    (comm : ∀ z, total (f z) = g (total z)) (bounds : g 2 = 0)
    (ends : oppositeEnds (f (1,0)) = (-1,1) ∨ oppositeEnds (f (1,0)) = (1,-1)) : False := by
  have h := g.map_add 1 1
  norm_num at h
  apply (p211_l18 _ ends).2.2
  rw [comm,show total (1,0) = 1 by simp [total]]
  omega
abbrev NoCompatibleCellularSquare := p211_l24

end
end Kinsey.TopologyOfSurfaces.Chapter10

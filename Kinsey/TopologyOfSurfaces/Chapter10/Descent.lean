import Kinsey.TopologyOfSurfaces.Chapter10.Antipodes
import Kinsey.TopologyOfSurfaces.Chapter06.Torsion
import Kinsey.TopologyOfSurfaces.Chapter07.DoubleCovers
import Kinsey.TopologyOfSurfaces.Chapter07.Geometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Chapter03 Chapter04 Chapter06 Chapter07 Set Topology
noncomputable section

theorem figure_10_6 : Continuous lines ∧ Function.Surjective lines ∧
    ∀ x y, lines x = lines y ↔ x = y ∨ x = opposite y := figure_7_20
abbrev AntipodalProjectiveFibers := figure_10_6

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

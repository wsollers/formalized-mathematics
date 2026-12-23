import Zorich.MathematicalAnalysis2.Chapter09.Subspaces
import Zorich.MathematicalAnalysis2.Chapter09.Topologies

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace
open Zorich.MathematicalAnalysis1.Chapter07

section Subspaces

variable {X : Type*} [TopologicalSpace X] (Y : Set X)

-- PDF 30:13–19. The preimage under inclusion is a subset of Y.
-- Its image in X is the literal intersection in the displayed formula.
def p030_l13 : Set (Set Y) := {U | ∃ G : Set X, IsOpen G ∧ U = Subtype.val ⁻¹' G}

theorem p030_l17 (U : Set Y) :
    U ∈ p030_l13 Y ↔ ∃ G : Set X, IsOpen G ∧ Subtype.val '' U = Y ∩ G := by
  constructor
  · rintro ⟨G, opened, rfl⟩
    refine ⟨G, opened, ?_⟩
    ext x
    constructor
    · rintro ⟨y, member, rfl⟩
      exact ⟨y.property, member⟩
    · exact fun pair => ⟨⟨x,pair.1⟩, pair.2, rfl⟩
  · rintro ⟨G, opened, identity⟩
    refine ⟨G, opened, ?_⟩
    ext x
    constructor
    · intro member
      have inside := mem_image_of_mem (Subtype.val : Y → X) member
      rw [identity] at inside
      exact inside.2
    · intro inside
      have member : x.val ∈ Subtype.val '' U := by
        rw [identity]
        exact ⟨x.property, inside⟩
      obtain ⟨y, belongs, equal⟩ := member
      exact Subtype.ext equal ▸ belongs

-- PDF 30:20–21. Union and finite intersection commute with taking
-- traces. For the empty intersection the trace of X is the whole of Y.
theorem p030_l20 : definition_9_2_1 (p030_l13 Y) := by
  refine ⟨⟨∅,isOpen_empty,rfl⟩, ⟨univ,isOpen_univ,rfl⟩, ?_, ?_⟩
  · intro A sub
    choose G opened identity using fun U : A =>
      (show ∃ G : Set X, IsOpen G ∧ U.val = Subtype.val ⁻¹' G from sub U.property)
    refine ⟨⋃ U, G U, isOpen_iUnion opened, ?_⟩
    rw [sUnion_eq_iUnion, preimage_iUnion]
    exact iUnion_congr identity
  · intro A sub finite
    haveI := finite.to_subtype
    choose G opened identity using fun U : A =>
      (show ∃ G : Set X, IsOpen G ∧ U.val = Subtype.val ⁻¹' G from sub U.property)
    refine ⟨⋂ U, G U, isOpen_iInter_of_finite opened, ?_⟩
    rw [sInter_eq_iInter, preimage_iInter]
    exact iInter_congr identity

-- PDF 30:22–24. Invoke the relative ball criterion from §9.1.3.
theorem p030_l22 {M : Type*} [MetricSpace M] (E : Set M) :
    p030_l13 E = metricOpens (dist : E → E → ℝ) := by
  ext U
  exact (p024_l18 U).symm.trans (definition_9_1_3 U)

-- PDF 30:25–26. The subtype topology has exactly the above open sets.
theorem definition_9_2_9 (U : Set Y) : IsOpen U ↔ U ∈ p030_l13 Y := by
  change (∃ G : Set X, IsOpen G ∧ Subtype.val ⁻¹' G = U) ↔ _
  exact exists_congr fun G => and_congr_right fun _ => eq_comm

-- PDF 30:27–28. Reuse the open segment of §9.1 Example 14.
theorem p030_l27 :
    ∃ E : Set (Point 2), (univ : Set E) ∈ p030_l13 E ∧ ¬ IsOpen E :=
  ⟨p024_l28, (definition_9_2_9 _ _).mp p024_l32.1, p024_l32.2⟩

end Subspaces

-- PDF 30:29–36. Products of open sets form the specified base.
def p030_l30 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Set (Set (X × Y)) :=
  {R | ∃ U V, IsOpen U ∧ IsOpen V ∧ R = U ×ˢ V}

theorem definition_9_2_10 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    IsTopologicalBasis (p030_l30 X Y) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨U,V,first,second,rfl⟩
    exact first.prod second
  · rintro ⟨x,y⟩ G member opened
    obtain ⟨U,V,first,second,inside,inside',sub⟩ := isOpen_prod_iff.mp opened x y member
    exact ⟨_, ⟨U,V,first,second,rfl⟩, ⟨inside,inside'⟩, sub⟩

-- PDF 30:37–41. Identify each square with a product of intervals.
def planeSquare (a : Point 2) (r : ℝ) :=
  {x : Point 2 | x 0 ∈ ball (a 0) r ∧ x 1 ∈ ball (a 1) r}

theorem p030_l40 (a : Point 2) (r : ℝ) :
    (fun x : ℝ × ℝ => !₂[x.1,x.2]) ⁻¹' planeSquare a r =
      Ioo (a 0-r) (a 0+r) ×ˢ Ioo (a 1-r) (a 1+r) := by
  rw [← Real.ball_eq_Ioo, ← Real.ball_eq_Ioo]
  rfl

-- A square of half-side r/2 centered at a lies in the Euclidean
-- ball of radius r. Thus the open sets are unions of such squares.
theorem p030_l39 :
    IsTopologicalBasis {G | ∃ a : Point 2, ∃ r > 0, G = planeSquare a r} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨a,r,_,rfl⟩
    exact ((p022_l29 (a 0) r).preimage (show Continuous fun x : Point 2 => x 0 by fun_prop)).inter
      ((p022_l29 (a 1) r).preimage (show Continuous fun x : Point 2 => x 1 by fun_prop))
  · intro a G member opened
    obtain ⟨r, positive, inside⟩ := (definition_9_1_3 G).mp opened a member
    have half := half_pos positive
    refine ⟨planeSquare a (r/2), ⟨a, r/2, half, rfl⟩,
      ⟨mem_ball_self half, mem_ball_self half⟩, ?_⟩
    rintro x ⟨first, second⟩
    apply inside
    rw [mem_ball, p430_l08, Fin.sum_univ_two, Real.sqrt_lt (by positivity) positive.le]
    rw [mem_ball, Real.dist_eq, abs_lt] at first second
    have small (d : ℝ) (bounds : -(r/2) < d ∧ d < r/2) : d^2 < (r/2)^2 := by
      nlinarith [mul_pos (sub_pos.mpr bounds.2) (sub_pos.mpr bounds.1)]
    nlinarith [small _ first, small _ second]

def example_9_2_9 : (ℝ × ℝ) ≃ₜ Point 2 where
  toFun x := !₂[x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv x := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply p030_l39.continuous_iff.mpr
    rintro _ ⟨a,r,_,rfl⟩
    rw [p030_l40]
    exact isOpen_Ioo.prod isOpen_Ioo
  continuous_invFun := by fun_prop

-- PDF 30:42–44. The two same-sign quadrants form one open set.
-- A rectangle containing both selected points also contains (1,−1).
theorem p030_l42 : ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G ∉ p030_l30 ℝ ℝ := by
  let G := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∪ (Iio 0 ×ˢ Iio 0)
  refine ⟨G, (isOpen_Ioi.prod isOpen_Ioi).union (isOpen_Iio.prod isOpen_Iio), ?_⟩
  rintro ⟨U,V,_,_,identity⟩
  have first : (1,1) ∈ G := by norm_num [G]
  have second : (-1,-1) ∈ G := by norm_num [G]
  have missing : (1,-1) ∉ G := by norm_num [G]
  rw [identity] at first second missing
  exact missing ⟨first.1,second.2⟩

abbrev RelativeOpenFamily := @p030_l13
abbrev SubspaceTrace := @p030_l17
abbrev RelativeTopologyAxioms := @p030_l20
abbrev MetricSubspaceAgreement := @p030_l22
abbrev TopologicalSubspace := @definition_9_2_9
abbrev RelativeOpenNotAmbient := @p030_l27
abbrev OpenRectangles := @p030_l30
abbrev ProductOpenBase := @definition_9_2_10
abbrev SquareAsIntervals := @p030_l40
abbrev EuclideanSquareBase := @p030_l39
abbrev RealPlaneProduct := example_9_2_9
abbrev NonrectangularOpenSet := @p030_l42

end
end Zorich.MathematicalAnalysis2.Chapter09

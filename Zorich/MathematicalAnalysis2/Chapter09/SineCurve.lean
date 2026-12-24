import Zorich.MathematicalAnalysis2.Chapter09.ConnectedExamples
import Zorich.MathematicalAnalysis2.Chapter09.Weight

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Real Set

-- PDF 37:27–28. Keep the printed existence of a single neighborhood
-- separate from existence inside every prescribed neighborhood.
def p037_l27 (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, ∃ V, definition_9_2_5 x V ∧ definition_9_4_2 V

def p037_l27_corrected (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, ∀ U, definition_9_2_5 x U → ∃ V ⊆ U, definition_9_2_5 x V ∧ definition_9_4_2 V

theorem exercise_9_4_4_b_obstruction (X : Type*) [TopologicalSpace X]
    (connected : definition_9_4_1 X) : p037_l27 X := by
  have whole : IsPreconnected (univ : Set X) :=
    preconnectedSpace_iff_univ.mp (preconnectedSpace_iff_clopen.mpr connected)
  exact fun x => ⟨univ,⟨isOpen_univ,mem_univ x⟩,(connected_iff_preconnected _).mpr whole⟩

-- PDF 37:29. Singletons form a base of connected neighborhoods.
theorem exercise_9_4_4_a :
    p037_l27 Bool ∧ p037_l27_corrected Bool ∧ ¬ definition_9_4_1 Bool := by
  have singleton (x : Bool) : definition_9_2_5 x {x} ∧ definition_9_4_2 {x} :=
    ⟨⟨isOpen_discrete _,rfl⟩,(connected_iff_preconnected _).mpr isPreconnected_singleton⟩
  refine ⟨fun x => ⟨_,singleton x⟩,
    fun x _ contains => ⟨{x},singleton_subset_iff.mpr contains.2,singleton x⟩,?_⟩
  intro connected
  rcases connected {true} (isClopen_discrete _) with empty | full
  · exact (singleton_nonempty true).ne_empty empty
  have impossible : false ∈ ({true} : Set Bool) := by rw [full]; trivial
  simp at impossible

namespace SineCurve

def graph (x : ℝ) := (x,sin (1/x))
def segment : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Icc (-1) 1}
def curve : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ p.2 = sin (1/p.1)} ∪ segment

lemma origin : ((0,0) : ℝ × ℝ) ∈ curve := .inr ⟨rfl,by norm_num⟩

lemma rightPoint {x : ℝ} (positive : 0 < x) : graph x ∈ curve := .inl ⟨positive.ne',rfl⟩

-- Every height occurs arbitrarily near zero on the positive side.
lemma oscillates {y ε : ℝ} (height : y ∈ Icc (-1) 1) (positive : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ sin (1/x) = y := by
  obtain ⟨n,large⟩ := exists_nat_gt ((1/ε-arcsin y)/(2*π))
  rw [div_lt_iff₀ (by positivity : 0 < 2*π)] at large
  let u := arcsin y + n*(2*π)
  have above : 1/ε < u := by unfold u; linarith
  have pos := (one_div_pos.mpr positive).trans above
  refine ⟨1/u,one_div_pos.mpr pos,(one_div_lt pos positive).mpr above,?_⟩
  unfold u
  rw [one_div_one_div,sin_add_nat_mul_two_pi,sin_arcsin height.1 height.2]

lemma graphConnected {I : Set ℝ} (interval : I.OrdConnected) (off : ∀ x ∈ I, x ≠ 0) :
    definition_9_4_2 (graph '' I) := by
  apply (connected_iff_preconnected _).mpr
  apply ((connected_iff_preconnected _).mp (p036_l37 interval)).image
  have inverse : ContinuousOn (fun x : ℝ => 1/x) I :=
    continuousOn_const.div continuousOn_id off
  exact continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn inverse)

lemma accumulates {y : ℝ} (height : y ∈ Icc (-1) 1) : (0,y) ∈ closure (graph '' Ioi 0) := by
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨x,above,near,atHeight⟩ := oscillates height positive
  refine ⟨graph x,mem_image_of_mem _ above,?_⟩
  rw [one_div] at atHeight
  simp [graph,Prod.dist_eq,Real.dist_eq,atHeight,abs_of_pos above,near,positive]

lemma connected : definition_9_4_2 curve := by
  let A := graph '' Ioi 0 ∪ segment
  let B := insert ((0,0) : ℝ × ℝ) (graph '' Iio 0)
  have first : definition_9_4_2 A := by
    apply betweenClosure (graphConnected ordConnected_Ioi (fun _ h => ne_of_gt h))
      subset_union_left
    rintro p (point | ⟨zero,height⟩)
    · exact subset_closure point
    simpa only [← zero,Prod.mk.eta] using accumulates height
  have second : definition_9_4_2 B := by
    apply betweenClosure (graphConnected ordConnected_Iio (fun _ h => ne_of_lt h))
      (subset_insert _ _)
    rintro p (rfl | point)
    · apply Metric.mem_closure_iff.mpr
      intro ε positive
      obtain ⟨x,above,near,atHeight⟩ := oscillates (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) positive
      refine ⟨graph (-x),mem_image_of_mem _ (neg_neg_of_pos above),?_⟩
      rw [one_div] at atHeight
      simp [graph,Prod.dist_eq,Real.dist_eq,atHeight,abs_of_pos above,near,positive]
    exact subset_closure point
  have union : curve = A ∪ B := by
    ext p
    constructor
    · rintro (⟨nonzero,height⟩ | vertical)
      · have onGraph : graph p.1 = p := Prod.ext rfl height.symm
        rcases lt_or_gt_of_ne nonzero with below | above
        · exact .inr (.inr ⟨p.1,below,onGraph⟩)
        exact .inl (.inl ⟨p.1,above,onGraph⟩)
      exact .inl (.inr vertical)
    rintro ((⟨x,above,rfl⟩ | vertical) | rfl | ⟨x,below,rfl⟩)
    · exact rightPoint above
    · exact .inr vertical
    · exact origin
    exact .inl ⟨ne_of_lt below,rfl⟩
  rw [union,connected_iff_preconnected]
  exact IsPreconnected.union (0,0) (.inr ⟨rfl,by norm_num⟩) (mem_insert _ _)
    ((connected_iff_preconnected _).mp first) ((connected_iff_preconnected _).mp second)

-- A connected subset reaching from the left or the vertical segment to a point
-- on the right must take every height. Project onto the horizontal axis.
lemma allHeights {S : Set (ℝ × ℝ)} (inside : S ⊆ curve) (connectedSet : definition_9_4_2 S)
    {p q : ℝ × ℝ} (start : p ∈ S) (axis : p.1 ≤ 0) (finish : q ∈ S) (right : 0 < q.1)
    {y : ℝ} (height : y ∈ Icc (-1) 1) : ∃ r ∈ S, r.2 = y := by
  have projected : definition_9_4_2 (Prod.fst '' S) :=
    (connected_iff_preconnected _).mpr
      (((connected_iff_preconnected _).mp connectedSet).image _ continuous_fst.continuousOn)
  obtain ⟨x,above,below,value⟩ := oscillates height right
  obtain ⟨r,member,same⟩ := p036_l31 projected p.1 (mem_image_of_mem _ start) q.1
    (mem_image_of_mem _ finish) x (axis.trans_lt above) below
  refine ⟨r,member,?_⟩
  rcases inside member with onGraph | vertical
  · exact onGraph.2.trans (by rw [same,value])
  exact (above.ne (vertical.1.symm.trans same)).elim

lemma notLocal : ¬ p037_l27_corrected curve := by
  intro localBasis
  let a : curve := ⟨(0,0),origin⟩
  let U := {p : curve | p.val.2 < 1}
  have neighborhood : definition_9_2_5 a U :=
    ⟨isOpen_Iio.preimage continuous_subtype_val.snd,show (0:ℝ) < 1 from zero_lt_one⟩
  obtain ⟨V,sub,⟨opened,contains⟩,small⟩ := localBasis a U neighborhood
  let S := Subtype.val '' V
  have inside : S ⊆ curve := by rintro _ ⟨p,_,rfl⟩; exact p.property
  have connectedSet : definition_9_4_2 S :=
    (connected_iff_preconnected _).mpr
      (((connected_iff_preconnected _).mp small).image _ continuous_subtype_val.continuousOn)
  obtain ⟨G,ordinary,trace⟩ := (definition_9_2_9 curve V).mp opened
  rw [trace] at contains
  obtain ⟨q,near,x,above,equal⟩ := mem_closure_iff.mp
    (accumulates (by norm_num : (0:ℝ) ∈ Icc (-1) 1)) G ordinary contains
  have finish : q ∈ S := by
    subst q
    exact ⟨⟨_,rightPoint above⟩,by rw [trace]; exact near,rfl⟩
  have right : 0 < q.1 := equal ▸ (show 0 < (graph x).1 from above)
  rw [← trace] at contains
  have start : a.val ∈ S := mem_image_of_mem _ contains
  obtain ⟨_,⟨r,member,rfl⟩,top⟩ := allHeights inside connectedSet start le_rfl finish right
    (by norm_num : (1:ℝ) ∈ Icc (-1) 1)
  exact (show r.val.2 < 1 from sub member).ne top

end SineCurve

-- PDF 37:30–33. Both sides x ≠ 0 occur in the printed problem.
theorem exercise_9_4_4_b_corrected :
    definition_9_4_2 SineCurve.curve ∧ ¬ p037_l27_corrected SineCurve.curve :=
  ⟨SineCurve.connected,SineCurve.notLocal⟩

abbrev SingleConnectedNeighborhood := @p037_l27
abbrev ConnectedNeighborhoodBasis := @p037_l27_corrected
abbrev EveryConnectedSpaceMeetsPrintedDefinition := @exercise_9_4_4_b_obstruction
abbrev LocallyConnectedDiscretePair := @exercise_9_4_4_a
abbrev TwoSidedSineCurve := @exercise_9_4_4_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter09

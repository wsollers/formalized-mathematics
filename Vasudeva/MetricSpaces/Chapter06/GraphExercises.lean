import Vasudeva.MetricSpaces.Chapter06.FiniteTopology
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Filter Metric Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_6_5_1_a (A : Set X) (B : Set Y) :
    interior (A ×ˢ B) = interior A ×ˢ interior B := interior_prod_eq A B
abbrev InteriorOfRectangle := @exercise_6_5_1_a

theorem p222_l08 (x : X) (y : Y) {r : ℝ} (positive : 0 < r) (A : Set X) (B : Set Y) :
    ball (x,y) r ⊆ A ×ˢ B ↔ ball x r ⊆ A ∧ ball y r ⊆ B := by
  rw [← ball_prod_same]
  refine ⟨fun fits => ⟨?_, ?_⟩, fun both => Set.prod_mono both.1 both.2⟩
  · intro a close
    have member : (a,y) ∈ A ×ˢ B := fits ⟨close, mem_ball_self positive⟩
    exact member.1
  · intro b close
    have member : (x,b) ∈ A ×ˢ B := fits ⟨mem_ball_self positive, close⟩
    exact member.2
abbrev RectangleBallCriterion := @p222_l08

private lemma puncture (x : X) (y : Y) (A : Set X) (B : Set Y) :
    (A ×ˢ B) \ {(x,y)} = ((A \ {x}) ×ˢ B) ∪ (A ×ˢ (B \ {y})) := by
  ext ⟨a,b⟩
  simp only [Set.mem_sdiff, mem_prod, mem_singleton_iff, Prod.mk.injEq, mem_union]
  tauto

theorem p222_l10 (x : X) (y : Y) (r : ℝ) (A : Set X) (B : Set Y) :
    (ball (x,y) r \ {(x,y)}) ∩ (A ×ˢ B) =
      (((ball x r \ {x}) ∩ A) ×ˢ (ball y r ∩ B)) ∪
      ((ball x r ∩ A) ×ˢ ((ball y r \ {y}) ∩ B)) := by
  rw [← ball_prod_same, puncture]
  ext ⟨a,b⟩
  simp only [mem_union, mem_inter_iff, mem_prod]
  tauto
abbrev PuncturedRectangleIntersection := @p222_l10

private lemma accumulationViaClosure (A : Set X) (x : X) :
    x ∈ derivedSet A ↔ x ∈ closure (A \ {x}) := by
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, mem_closure_iff_clusterPt]

theorem exercise_6_5_1_b (A : Set X) (B : Set Y) :
    derivedSet (A ×ˢ B) = (derivedSet A ×ˢ closure B) ∪ (closure A ×ˢ derivedSet B) := by
  ext ⟨x,y⟩
  rw [accumulationViaClosure, puncture, closure_union, closure_prod_eq, closure_prod_eq]
  simp only [mem_union, mem_prod, accumulationViaClosure]
abbrev DerivedSetOfRectangle := @exercise_6_5_1_b

theorem exercise_6_5_2 [CompactSpace X] : IsClosedMap (Prod.snd : X × Y → Y) :=
  isClosedMap_snd_of_compactSpace
abbrev ClosedProjectionAlongCompactFactor := @exercise_6_5_2

theorem p222_l20 [CompactSpace X] [Nonempty X] {F : Set (X × Y)} (closed : IsClosed F)
    {y : Y} (outside : y ∉ Prod.snd '' F) :
    ∃ (radius : X → ℝ) (centers : Finset X) (r : ℝ), 0 < r ∧
      (∀ x, 0 < radius x ∧ Disjoint (ball x (radius x) ×ˢ ball y (radius x)) F) ∧
      (∀ a, ∃ x ∈ centers, a ∈ ball x (radius x)) ∧
      (⋂ x ∈ centers, ball y (radius x)) = ball y r ∧ Disjoint (ball y r) (Prod.snd '' F) := by
  have atPoint (x : X) : (x,y) ∈ Fᶜ := fun member => outside ⟨(x,y), member, rfl⟩
  choose radius positive avoids using fun x => Metric.isOpen_iff.mp closed.isOpen_compl _ (atPoint x)
  obtain ⟨centers, cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ball x (radius x)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (positive x)⟩)
  have covers (a : X) : ∃ x ∈ centers, a ∈ ball x (radius x) := by
    obtain ⟨x, selected, close⟩ := mem_iUnion₂.mp (cover (mem_univ a))
    exact ⟨x, selected, close⟩
  obtain ⟨x, selected, _⟩ := covers (Classical.arbitrary X)
  have inhabited : centers.Nonempty := ⟨x, selected⟩
  let r := centers.inf' inhabited radius
  refine ⟨radius, centers, r, (Finset.lt_inf'_iff _).mpr fun i _ => positive i,
    fun i => ⟨positive i, ?_⟩, covers, ?_, ?_⟩
  · rw [ball_prod_same]
    exact Set.disjoint_left.mpr fun _ near inside => avoids i near inside
  · ext z
    simp only [mem_iInter, mem_ball, r, Finset.lt_inf'_iff]
  · apply Set.disjoint_left.mpr
    rintro _ near ⟨⟨a,b⟩, inside, rfl⟩
    obtain ⟨i, used, close⟩ := covers a
    have both : (a,b) ∈ ball i (radius i) ×ˢ ball y (radius i) :=
      ⟨close, ball_subset_ball (Finset.inf'_le radius used) near⟩
    rw [ball_prod_same] at both
    exact avoids i both inside
abbrev FiniteTubeAvoidingClosedSet := @p222_l20

def graph (f : X → Y) := {p : X × Y | p.2 = f p.1}

theorem exercise_6_5_3_a {f : X → Y} (regular : Continuous f) : IsClosed (graph f) :=
  isClosed_eq continuous_snd (regular.comp continuous_fst)
abbrev ContinuousMapClosedGraph := @exercise_6_5_3_a

theorem p222_l34 {f : X → Y} (regular : Continuous f) {p : X × Y}
    (limit : p ∈ closure (graph f)) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 p.1) ∧ Tendsto (f ∘ u) atTop (𝓝 p.2) ∧ p.2 = f p.1 := by
  obtain ⟨pairs, onGraph, tends⟩ := mem_closure_iff_seq_limit.mp limit
  have second : Tendsto (f ∘ Prod.fst ∘ pairs) atTop (𝓝 p.2) :=
    ((continuous_snd.tendsto p).comp tends).congr'
      (Eventually.of_forall fun n => onGraph n)
  have first := (continuous_fst.tendsto p).comp tends
  exact ⟨_, first, second, tendsto_nhds_unique second ((regular.tendsto p.1).comp first)⟩
abbrev LimitOfGraphPairs := @p222_l34

theorem p222_l51 {f : X → Y} (closed : IsClosed (graph f)) {F : Set Y} (closedF : IsClosed F) :
    IsClosed (Prod.snd ⁻¹' F ∩ graph f) ∧
    Prod.fst '' (Prod.snd ⁻¹' F ∩ graph f) = f ⁻¹' F := by
  refine ⟨(closedF.preimage continuous_snd).inter closed, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨a,b⟩, ⟨member, equation⟩, rfl⟩
    change b = f a at equation
    change f a ∈ F
    rw [← equation]
    exact member
  · exact fun member => ⟨(x, f x), ⟨member, rfl⟩, rfl⟩
abbrev GraphProjectionRealizesPreimage := @p222_l51

theorem exercise_6_5_3_b [CompactSpace Y] {f : X → Y} (closed : IsClosed (graph f)) :
    Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro F closedF
  obtain ⟨intersection, identity⟩ := p222_l51 closed closedF
  rw [← identity]
  exact isClosedMap_fst_of_compactSpace _ intersection
abbrev CompactTargetClosedGraphCriterion := @exercise_6_5_3_b

theorem exercise_6_5_4 : Continuous (fun p : X × X => dist p.1 p.2) :=
  continuous_fst.dist continuous_snd
abbrev JointContinuityOfDistance := @exercise_6_5_4

theorem p222_l59 (p q : X × X) :
    |dist p.1 p.2 - dist q.1 q.2| ≤ dist p.1 q.1 + dist p.2 q.2 ∧
    dist p.1 q.1 + dist p.2 q.2 ≤ 2 * dist p q := by
  rw [← Real.dist_eq, Prod.dist_eq, two_mul]
  exact ⟨dist_dist_dist_le _ _ _ _, add_le_add (le_max_left _ _) (le_max_right _ _)⟩
abbrev DistanceVariationBound := @p222_l59

end Vasudeva.MetricSpaces.Chapter06

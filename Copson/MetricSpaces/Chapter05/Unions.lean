import Copson.MetricSpaces.Chapter05.Criteria
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Homeomorph.Lemmas

open Set
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter05

section Sets

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {A B C D : Set X}

theorem p070_l03 (connected : IsPreconnected A) : IsPreconnected (closure A) :=
  connected.closure
abbrev ClosurePreservesConnectedness := @p070_l03

theorem p070_l11 (connected : IsPreconnected A) (contains : A ⊆ B) (within : B ⊆ closure A) :
    IsPreconnected B :=
  connected.subset_closure contains within
abbrev ConnectedBetweenSetAndClosure := @p070_l11

theorem p070_l24 (connected : IsPreconnected A) (apart : Separated C D) (cover : A ⊆ C ∪ D) :
    A ⊆ C ∨ A ⊆ D := by
  obtain ⟨U, V, openU, openV, left, right, disjoint⟩ := separated_iff_neighborhoods.mp apart
  rcases connected.subset_or_subset openU openV disjoint
      (cover.trans (union_subset_union left right)) with first | second
  · exact Or.inl fun _ member => (cover member).resolve_right fun inside =>
      disjoint_left.mp disjoint (first member) (right inside)
  · exact Or.inr fun _ member => (cover member).resolve_left fun inside =>
      disjoint_left.mp disjoint (left inside) (second member)
abbrev ConnectedSetLiesOnOneSide := @p070_l24

theorem p070_l20 (first : IsPreconnected A) (second : IsPreconnected B)
    (touch : ¬ Separated A B) : IsPreconnected (A ∪ B) := by
  by_contra disconnected
  obtain ⟨U, V, openU, openV, disjoint, cover, ⟨u, memberU, left⟩, ⟨v, memberV, right⟩⟩ :=
    (p069_l32 _).mp disconnected
  have apart := (p068_l30 openU openV).mpr disjoint
  rcases p070_l24 first apart (subset_union_left.trans cover) with firstU | firstV <;>
    rcases p070_l24 second apart (subset_union_right.trans cover) with secondU | secondV
  · exact disjoint_left.mp disjoint (union_subset firstU secondU memberV) right
  · exact touch (p068_l23 firstU secondV apart)
  · exact touch (p068_l23 firstV secondU (separated_symm apart))
  · exact disjoint_left.mp disjoint left (union_subset firstV secondV memberU)
abbrev UnionOfNonseparatedConnectedSets := @p070_l20

theorem p071_l02 (meet : (A ∩ B).Nonempty) : ¬ Separated A B :=
  fun apart => meet.ne_empty (p068_l06 apart).inter_eq
abbrev IntersectionPreventsSeparation := @p071_l02

theorem p070_l33 (first : IsPreconnected A) (second : IsPreconnected B)
    (meet : (A ∩ B).Nonempty) : IsPreconnected (A ∪ B) :=
  p070_l20 first second (p071_l02 meet)
abbrev UnionOfMeetingConnectedSets := @p070_l33

theorem p071_l07 (first : IsPreconnected A) (second : IsPreconnected B)
    (meet : (A ∩ B).Nonempty) {part : Set (A ∪ B : Set X)} (clopen : IsClopen part)
    (occupied : part.Nonempty) : part = univ :=
  (p069_l18 _).mp (p070_l33 first second meet) part clopen occupied
abbrev ClopenPartOfOverlappingUnion := @p071_l07

theorem p071_l20 {ι : Type*} {family : ι → Set X} (connected : ∀ i, IsPreconnected (family i))
    (common : (⋂ i, family i).Nonempty) : IsPreconnected (⋃ i, family i) :=
  isPreconnected_iUnion common connected
abbrev CommonPointUnion := @p071_l20

theorem p071_l28 (links : ∀ x ∈ A, ∀ y ∈ A, ∃ B, B ⊆ A ∧ x ∈ B ∧ y ∈ B ∧ IsPreconnected B) :
    IsPreconnected A :=
  isPreconnected_of_forall_pair links
abbrev PairwiseConnectedSubsetsSuffice := @p071_l28

theorem p072_l02 (connected : IsPreconnected A) {f : X → Y} (continuous : ContinuousOn f A) :
    IsPreconnected (f '' A) :=
  connected.image f continuous
abbrev ContinuousImageConnected := @p072_l02

end Sets

section Products

variable (X Y : Type*) [MetricSpace X] [MetricSpace Y] [PreconnectedSpace X] [PreconnectedSpace Y]

private lemma connectedProduct (exponent : ℝ≥0∞) [Fact (1 ≤ exponent)] :
    PreconnectedSpace (WithLp exponent (X × Y)) := by
  apply preconnectedSpace_iff_univ.mpr
  let equivalence := WithLp.homeomorphProd exponent X Y
  rw [← equivalence.symm.surjective.range_eq, ← image_univ]
  exact p072_l02 isPreconnected_univ equivalence.symm.continuous.continuousOn

theorem p071_l37 : PreconnectedSpace (WithLp 2 (X × Y)) ∧
    ∀ x y : X × Y, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) := by
  refine ⟨connectedProduct X Y 2, fun x y => ?_⟩
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] <;> rfl
abbrev QuadraticProductConnected := p071_l37

theorem p072_l03 : PreconnectedSpace (WithLp 1 (X × Y)) ∧
    ∀ x y : X × Y, dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) =
      dist x.1 y.1 + dist x.2 y.2 := by
  refine ⟨connectedProduct X Y 1, fun x y => ?_⟩
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp
abbrev SumProductConnected := p072_l03

theorem p072_l04 : PreconnectedSpace (X × Y) ∧
    ∀ x y : X × Y, dist x y = max (dist x.1 y.1) (dist x.2 y.2) :=
  ⟨inferInstance, fun _ _ => Prod.dist_eq⟩
abbrev MaximumProductConnected := p072_l04

end Products
end Copson.MetricSpaces.Chapter05

import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- 16.26.1 · Homotopy on the standard unit interval. -/
abbrev p211_l37 (f g : C(X, Y)) := ContinuousMap.Homotopic f g
abbrev HomotopicMaps := @p211_l37

/-- 16.26.1 · Homotopy is an equivalence relation on continuous maps. -/
theorem p211_l43 (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] :
    Equivalence (fun f g : C(M, N) => HomotopicMaps f g) := ContinuousMap.Homotopic.equivalence
abbrev HomotopyEquivalenceRelation := @p211_l43

/-- 16.27.5 · The vertex group of the path groupoid. -/
abbrev p223_l43 (x : X) := FundamentalGroup X x
abbrev LoopGroup := @p223_l43

/-- 16.27.5 · Path connectivity gives isomorphic groups at any two base points. -/
theorem p223_l45 [PathConnectedSpace X] (x y : X) : Nonempty (LoopGroup x ≃* LoopGroup y) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩
abbrev BasepointIndependence := @p223_l45

/-- 16.27.6 · A continuous map preserves multiplication on loop classes. -/
theorem p224_l16 (f : C(X, Y)) (x : X) (a b : LoopGroup x) :
    FundamentalGroup.map f x (a * b) = FundamentalGroup.map f x a * FundamentalGroup.map f x b :=
  map_mul _ _ _
abbrev InducedHomomorphism := @p224_l16

/-- 16.28.1 · Lifts on a connected domain agreeing at one point coincide. -/
theorem p227_l27 [PreconnectedSpace Z] {p : Y → X} (hp : IsCoveringMap p) {a b : Z → Y}
    (ha : Continuous a) (hb : Continuous b) (h : p ∘ a = p ∘ b) (z : Z) (hz : a z = b z) :
    a = b := hp.eq_of_comp_eq ha hb h z hz
abbrev LiftUniqueness := @p227_l27

/-- 16.28.2(i) · A path lifts uniquely from a prescribed point of its starting fiber. -/
theorem p227_l39 {p : Y → X} (hp : IsCoveringMap p) (γ : C(I, X)) (y : Y) (h : γ 0 = p y) :
    ∃! δ : C(I, Y), p ∘ δ = γ ∧ δ 0 = y := by
  obtain ⟨δ, hd, h0⟩ := hp.exists_path_lifts γ y h
  refine ⟨δ, ⟨hd, h0⟩, ?_⟩
  rintro ε ⟨he, he0⟩
  exact DFunLike.coe_injective (LiftUniqueness hp ε.continuous δ.continuous
    (he.trans hd.symm) 0 (he0.trans h0.symm))
abbrev UniquePathLift := @p227_l39

/-- 16.29.1 · Continuous lift clause from a given simply connected locally path connected space. -/
theorem p234_l14 [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] {p : Y → X}
    (hp : IsCoveringMap p) (q : C(Z, X)) (z : Z) (y : Y) (h : p y = q z) :
    ∃! f : C(Z, Y), f z = y ∧ p ∘ f = q := hp.existsUnique_continuousMap_lifts q z y h
abbrev UniversalCoverComparison := @p234_l14

/-- 16.30.1 · Uniqueness of a continuous lifted multiplication after fixing its base value. -/
theorem p239_l09 [PreconnectedSpace Z] [Mul X] {p : Z → X} (hp : IsCoveringMap p)
    {m n : Z × Z → Z} (hm : Continuous m) (hn : Continuous n)
    (pm : ∀ a b, p (m (a, b)) = p a * p b) (pn : ∀ a b, p (n (a, b)) = p a * p b)
    (e : Z) (em : m (e, e) = e) (en : n (e, e) = e) : m = n :=
  LiftUniqueness hp hm hn (funext fun q => (pm q.1 q.2).trans (pn q.1 q.2).symm)
    (e, e) (em.trans en.symm)
abbrev UniqueLiftedMultiplication := @p239_l09

end Dieudonne.TreatiseOnAnalysis3.Chapter16

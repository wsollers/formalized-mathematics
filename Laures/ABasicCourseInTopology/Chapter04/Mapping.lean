import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Filter
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def p080_l06 (k V W : Type*) [Field k] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] : Module k (V →ₗ[k] W) := inferInstance
abbrev LinearHomVectorSpace := p080_l06

def p080_l23 (K : Set X) (V : Set Y) := {f : C(X,Y) | MapsTo f K V}
abbrev Window := @p080_l23

theorem definition_4_4_1 (U : Set C(X,Y)) :
    IsOpen U ↔ ∀ f ∈ U, ∃ S : Set (Set X × Set Y), S.Finite ∧
      (∀ K V, (K,V) ∈ S → IsCompact K ∧ IsOpen V ∧ f ∈ p080_l23 K V) ∧
      {g : C(X,Y) | ∀ K V, (K,V) ∈ S → g ∈ p080_l23 K V} ⊆ U := by
  simp only [isOpen_iff_mem_nhds, ContinuousMap.mem_nhds_iff, p080_l23, mem_setOf_eq]
abbrev FiniteCompactOpenWindows := @definition_4_4_1

theorem p080_l32 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    (inferInstance : TopologicalSpace C(X,Y)) =
      TopologicalSpace.generateFrom (image2 p080_l23 {K : Set X | IsCompact K}
        {V : Set Y | IsOpen V}) := rfl
abbrev CompactOpenSubbasis := p080_l32

def example_4_4_2 (n : ℕ) (Y : Type*) [TopologicalSpace Y] :
    C(Fin n,Y) ≃ₜ (Fin n → Y) := ContinuousMap.homeoFnOfDiscrete
abbrev MapsOnFiniteDiscrete := example_4_4_2

theorem p080_l39 {n : ℕ} (U : Fin n → Set Y) (K : Set (Fin n)) (V : Set Y) :
    (example_4_4_2 n Y) ⁻¹' Set.pi univ U = ⋂ j, p080_l23 {j} (U j) ∧
      (example_4_4_2 n Y).symm ⁻¹' p080_l23 K V = ⋂ j ∈ K, (Function.eval j) ⁻¹' V := by
  constructor
  · ext f
    simp [Set.pi, p080_l23, MapsTo, example_4_4_2]
  · ext f
    simp [p080_l23, MapsTo, example_4_4_2, Function.eval]
abbrev TuplePreimages := @p080_l39

theorem p081_l16 (f : C(I,I)) : ∃ x, f x = x :=
  intermediate_value_univ₂ f.continuous continuous_id (a := ⊤) (b := ⊥) le_top bot_le
abbrev IntervalHasFixedPoint := p081_l16

def nearFixed (ε : ℝ) (x : I) := p080_l23 {x} (Metric.ball x ε)

theorem p081_l18 {ε : ℝ} (he : 0 < ε) :
    (∀ x, IsOpen (nearFixed ε x)) ∧ univ ⊆ ⋃ x, nearFixed ε x := by
  refine ⟨fun _ => ContinuousMap.isOpen_setOf_mapsTo isCompact_singleton Metric.isOpen_ball, ?_⟩
  intro f _
  obtain ⟨x, hx⟩ := p081_l16 f
  exact mem_iUnion.mpr ⟨x, by
    intro y hy
    rw [mem_singleton_iff.mp hy, hx]
    exact Metric.mem_ball_self he⟩
abbrev ApproximateFixedPointCover := @p081_l18

theorem p081_l20 {ε : ℝ} (he : ε < 1/2) (S : Finset I) :
    ¬ univ ⊆ ⋃ x ∈ S, nearFixed ε x := by
  let A := {x : I | x ∈ S ∧ 1/2 ≤ (x : ℝ)}
  let B := {x : I | x ∈ S ∧ (x : ℝ) < 1/2}
  have ha : IsClosed A := (S.finite_toSet.subset (fun _ h => h.1 : A ⊆ S)).isClosed
  have hb : IsClosed B := (S.finite_toSet.subset (fun _ h => h.1 : B ⊆ S)).isClosed
  obtain ⟨g, hg, hg', hI⟩ := exists_continuous_zero_one_of_isClosed ha hb
    (disjoint_left.mpr fun _ hx hy => hy.2.not_ge hx.2)
  let f : C(I,I) := ⟨fun x => ⟨g x,hI x⟩, g.continuous.subtype_mk _⟩
  intro h
  obtain ⟨x, hx, hf⟩ := mem_iUnion₂.mp (h (mem_univ f))
  have hlt : |g x - (x : ℝ)| < ε := by
    have hdist : dist (f x) x < ε := hf (mem_singleton x)
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    exact hdist
  rcases le_or_gt (1/2 : ℝ) x.val with h | h
  · have hz : g x = 0 := hg (show x ∈ A from ⟨hx,h⟩)
    linarith [(abs_lt.mp hlt).1]
  · have hz : g x = 1 := hg' (show x ∈ B from ⟨hx,h⟩)
    linarith [(abs_lt.mp hlt).2]
abbrev FiniteFixedPointAvoidance := @p081_l20

theorem example_4_4_3 : ¬ CompactSpace C(I,I) := by
  intro h
  obtain ⟨ho, hu⟩ := p081_l18 (by norm_num : (0 : ℝ) < 1/4)
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover _ ho hu
  exact p081_l20 (by norm_num : (1 : ℝ)/4 < 1/2) S hs
abbrev NoncompactIntervalMaps := example_4_4_3

theorem theorem_4_4_4 [CompactSpace X] [T2Space X] {M : Type*} [MetricSpace M]
    (f g : C(X,M)) : dist f g = ⨆ x, dist (f x) (g x) :=
  ContinuousMap.dist_eq_iSup
abbrev UniformDistance := @theorem_4_4_4

theorem p082_l09 [CompactSpace X] [T2Space X] {M : Type*} [MetricSpace M]
    (U : Set C(X,M)) : IsOpen U ↔
      ∀ f ∈ U, ∃ ε > (0 : ℝ), ∀ g : C(X,M), (∀ x, dist (g x) (f x) < ε) → g ∈ U := by
  rw [Metric.isOpen_iff]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  exact exists_congr fun ε => and_congr_right fun he =>
    ⟨fun h g hg => h ((ContinuousMap.dist_lt_iff he).mpr hg),
     fun h g hg => h g ((ContinuousMap.dist_lt_iff he).mp hg)⟩
abbrev UniformOpenSets := @p082_l09

theorem theorem_4_4_5_post (f : C(Y,Z)) :
    Continuous (fun g : C(X,Y) => f.comp g) := ContinuousMap.continuous_postcomp f
abbrev ContinuousPostcomposition := @theorem_4_4_5_post

theorem theorem_4_4_5_pre (f : C(X,Y)) :
    Continuous (fun g : C(Y,Z) => g.comp f) := ContinuousMap.continuous_precomp f
abbrev ContinuousPrecomposition := @theorem_4_4_5_pre

theorem p082_l37 (f : C(X,Y)) (g : C(Y,Z)) (K : Set X) (V : Set Z) :
    (fun h : C(X,Y) => g.comp h) ⁻¹' p080_l23 K V = p080_l23 K (g ⁻¹' V) ∧
    (fun h : C(Y,Z) => h.comp f) ⁻¹' p080_l23 K V = p080_l23 (f '' K) V := by
  refine ⟨rfl, ?_⟩
  ext h
  exact ⟨fun hh _ ⟨_, hK, he⟩ => he ▸ hh hK, fun hh _ hx => hh (mem_image_of_mem f hx)⟩
abbrev CompositionWindows := @p082_l37

def definition_4_4_6 (f : C(X × Y,Z)) (x : X) : C(Y,Z) := f.curry x
abbrev AdjointMap := @definition_4_4_6

theorem theorem_4_4_7 (f : C(X × Y,Z)) : Continuous (definition_4_4_6 f) :=
  f.curry.continuous
abbrev ContinuousAdjoint := @theorem_4_4_7

theorem figure_4_8 (f : C(X × Y,Z)) {L : Set Y} (hL : IsCompact L) {W : Set Z}
    (hW : IsOpen W) (x : X) (h : ∀ y ∈ L, f (x,y) ∈ W) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ MapsTo f (U ×ˢ L) W :=
  ⟨definition_4_4_6 f ⁻¹' p080_l23 L W,
    (ContinuousMap.isOpen_setOf_mapsTo hL hW).preimage (theorem_4_4_7 f),
    fun _ hy => h _ hy, fun _ hy => hy.1 hy.2⟩
abbrev AdjointTube := @figure_4_8

theorem p084_l06 : Function.Injective (ContinuousMap.curry : C(X × Y,Z) → C(X,C(Y,Z))) := by
  intro f g h
  ext ⟨x,y⟩
  exact congrArg (fun k : C(X,C(Y,Z)) => k x y) h
abbrev AdjointInjective := @p084_l06

theorem theorem_4_4_8 [LocallyCompactSpace Y] :
    Function.Bijective (ContinuousMap.curry : C(X × Y,Z) → C(X,C(Y,Z))) :=
  ⟨p084_l06, fun g => ⟨g.uncurry, by ext; rfl⟩⟩
abbrev LocalExponentialLaw := @theorem_4_4_8

theorem corollary_4_4_9 [LocallyCompactSpace X] :
    Continuous (fun p : C(X,Y) × X => p.1 p.2) := continuous_eval
abbrev LocalEvaluation := @corollary_4_4_9

theorem p084_l28 [LocallyCompactSpace X] :
    (⟨fun p => p.1 p.2, corollary_4_4_9⟩ : C(C(X,Y) × X,Y)).curry =
      ContinuousMap.id C(X,Y) := by
  ext f x
  rfl
abbrev EvaluationAdjoint := @p084_l28

theorem p085_l09 [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    Continuous (fun p : (C(Y,Z) × C(X,Y)) × X => p.1.1 (p.1.2 p.2)) :=
  continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
abbrev IteratedEvaluation := @p085_l09

theorem corollary_4_4_10 [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    Continuous (fun p : C(Y,Z) × C(X,Y) => p.1.comp p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ p085_l09
abbrev LocalComposition := @corollary_4_4_10

theorem quotientFromTruth {p : X → Y} (hc : Continuous p) (hs : Function.Surjective p)
    (h : ∀ g : Y → Prop, Continuous (g ∘ p) → Continuous g) : IsQuotientMap p := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨hs, fun U => ⟨fun hu => hu.preimage hc, fun hu => ?_⟩⟩
  exact isOpen_compl_iff.mp (continuous_Prop.mp (h (· ∈ Uᶜ) (continuous_Prop.mpr hu.isOpen_compl)))

theorem corollary_4_4_11 [LocallyCompactSpace Y] {p : X → Z} (hp : IsQuotientMap p) :
    IsQuotientMap (Prod.map p (id : Y → Y)) :=
  quotientFromTruth (hp.continuous.prodMap continuous_id)
    (fun ⟨z,y⟩ => by obtain ⟨x,rfl⟩ := hp.surjective z; exact ⟨(x,y),rfl⟩)
    (fun _ h => hp.continuous_lift_prod_left h)
abbrev ProductIdentification := @corollary_4_4_11

end Laures.ABasicCourseInTopology.Chapter04

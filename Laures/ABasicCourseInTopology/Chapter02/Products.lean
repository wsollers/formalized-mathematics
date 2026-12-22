import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Topology.Category.LightProfinite.Sequence

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology TopologicalSpace Set Filter
universe u v w

section Family
variable {M : Type u} {ι : Type v} {A : ι → Type w} [tA : ∀ i, TopologicalSpace (A i)]

def p033_l33 (f : ∀ i, M → A i) : Set (Set M) :=
  {U | ∃ i, ∃ V : Set (A i), IsOpen V ∧ f i ⁻¹' V = U}
abbrev InitialSubbasis := @p033_l33

theorem p033_l39 :
    ∃ U ∈ InitialSubbasis (A := fun _ : Bool => Bool)
        (fun i p => if i then (p : Bool × Bool).1 else p.2),
      ∃ V ∈ InitialSubbasis (A := fun _ : Bool => Bool)
        (fun i p => if i then (p : Bool × Bool).1 else p.2),
      U ∩ V ∉ InitialSubbasis (A := fun _ : Bool => Bool)
        (fun i p => if i then (p : Bool × Bool).1 else p.2) := by
  refine ⟨{p | p.1 = true}, ?_, {p | p.2 = true}, ?_, ?_⟩
  · exact ⟨true, {true}, isOpen_discrete _, rfl⟩
  · exact ⟨false, {true}, isOpen_discrete _, rfl⟩
  · rintro ⟨i,V,_,e⟩
    have h := Set.ext_iff.mp e (true,true)
    cases i
    · have h' := Set.ext_iff.mp e (false,true)
      simp at h h'
      exact h' h
    · have h' := Set.ext_iff.mp e (true,false)
      simp at h h'
      exact h' h
abbrev CylindersNeedIntersections := p033_l39

abbrev definition_2_2_1 (f : ∀ i, M → A i) := ⨅ i, induced (f i) (tA i)
abbrev FamilyInduced := @definition_2_2_1

theorem p034_l04 (f : ∀ i, M → A i) :
    FamilyInduced f = generateFrom (InitialSubbasis f) := by
  apply le_antisymm
  · apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ ⟨i,V,hV,rfl⟩
    have hc : Continuous[FamilyInduced f,tA i] (f i) :=
      continuous_iff_le_induced.mpr (iInf_le _ i)
    exact continuous_def.mp hc V hV
  · refine le_iInf fun i => continuous_iff_le_induced.mp (continuous_def.mpr ?_)
    exact fun V hV => GenerateOpen.basic _ ⟨i,V,hV,rfl⟩
abbrev GeneratedByCylinders := @p034_l04

theorem p034_l05 (f : ∀ i, M → A i) :
    @IsTopologicalBasis M (FamilyInduced f)
      ((fun a => ⋂₀ a) '' {a : Set (Set M) | a.Finite ∧ a ⊆ InitialSubbasis f}) :=
  isTopologicalBasis_of_subbasis (t := FamilyInduced f) (p034_l04 f)
abbrev FiniteCylinderBasis := @p034_l05

theorem p034_l06 (f : ∀ i, M → A i) (t : TopologicalSpace M) :
    t ≤ FamilyInduced f ↔ ∀ i, Continuous[t,tA i] (f i) := by
  simp only [FamilyInduced, definition_2_2_1, le_iInf_iff, continuous_iff_le_induced]
abbrev CoarsestForFamily := @p034_l06

theorem initial_test (f : ∀ i, M → A i) {T : Type*} (s : TopologicalSpace T) (g : T → M) :
    Continuous[s,FamilyInduced f] g ↔ ∀ i, Continuous[s,tA i] (f i ∘ g) := by
  simp only [FamilyInduced, definition_2_2_1, continuous_iInf_rng, continuous_induced_rng]

theorem theorem_2_2_2 (f : ∀ i, M → A i) (t : TopologicalSpace M) :
    t = FamilyInduced f ↔ ∀ (T : Type u) (s : TopologicalSpace T) (g : T → M),
      Continuous[s,t] g ↔ ∀ i, Continuous[s,tA i] (f i ∘ g) := by
  constructor
  · rintro rfl T s g
    exact initial_test f s g
  · intro h
    have tests (s : TopologicalSpace M) : s ≤ t ↔ s ≤ FamilyInduced f :=
      continuous_id_iff_le.symm.trans ((h M s id).trans
        ((initial_test f s id).symm.trans continuous_id_iff_le))
    exact le_antisymm ((tests t).mp le_rfl) ((tests _).mpr le_rfl)
abbrev InitialUniversalProperty := @theorem_2_2_2

theorem definition_2_2_4 (A : ι → Type w) [∀ i, TopologicalSpace (A i)] :
    (inferInstance : TopologicalSpace (∀ i, A i)) =
      FamilyInduced (A := A) (fun i x => x i) := rfl
abbrev DependentProductTopology := @definition_2_2_4

theorem p035_l19 {T : Type*} [TopologicalSpace T] (f : ∀ i, C(T,A i)) :
    ∃! g : C(T,∀ i, A i), ∀ i t, g t i = f i t := by
  refine ⟨⟨fun t i => f i t,continuous_pi fun i => (f i).continuous⟩,fun _ _ => rfl,?_⟩
  exact fun g hg => ContinuousMap.ext fun t => funext fun i => hg i t
abbrev ProductUniversalProperty := @p035_l19
end Family

section Binary
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem figure_2_4 (U : Set X) (V : Set Y) :
    (Prod.fst ⁻¹' U : Set (X × Y)) = U ×ˢ univ ∧
    (Prod.snd ⁻¹' V : Set (X × Y)) = univ ×ˢ V ∧
    Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' V = U ×ˢ V := by
  exact ⟨by ext; simp, by ext; simp, rfl⟩
abbrev IntersectCoordinateStrips := @figure_2_4

theorem example_2_2_3 (S : Set (X × Y)) :
    IsOpen S ↔ ∀ x y, (x,y) ∈ S → ∃ U V, IsOpen U ∧ IsOpen V ∧
      x ∈ U ∧ y ∈ V ∧ U ×ˢ V ⊆ S := isOpen_prod_iff
abbrev OpenRectangleTest := @example_2_2_3

theorem example_2_2_3_metric {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : A × B) :
    dist x y = max (dist x.1 y.1) (dist x.2 y.2) ∧
    (inferInstance : MetricSpace (A × B)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      induced Prod.fst (inferInstance : TopologicalSpace A) ⊓
      induced Prod.snd (inferInstance : TopologicalSpace B) := ⟨rfl, rfl⟩
abbrev MaxDistanceProduct := @example_2_2_3_metric
end Binary

abbrev IntervalFunctions := Icc (0 : ℝ) 1 → ℝ

theorem example_2_2_5 (u : ℕ → IntervalFunctions) (f : IntervalFunctions) :
    Tendsto u atTop (𝓝 f) ↔ ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
  tendsto_pi_nhds
abbrev PointwiseProductConvergence := example_2_2_5

open LightProfinite OnePoint

theorem p035_l22 (u : ℕ → IntervalFunctions) (f : IntervalFunctions) :
    ∃ g : range natUnionInftyEmbedding → IntervalFunctions,
      g ⟨0,∞,rfl⟩ = f ∧ (∀ n : ℕ, g ⟨1 / (n + 1 : ℝ),↑n,rfl⟩ = u n) ∧
      (Continuous g ↔ ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) := by
  let e := isClosedEmbedding_natUnionInftyEmbedding.isEmbedding.toHomeomorph
  let h : OnePoint ℕ → IntervalFunctions := OnePoint.rec f u
  have he (x : OnePoint ℕ) : (h ∘ e.symm) (e x) = h x := by simp
  refine ⟨h ∘ e.symm, he ∞, fun n => he (↑n), ?_⟩
  have hc : Continuous (h ∘ e.symm) ↔ Continuous h := by
    constructor
    · intro H
      simpa [Function.comp_def] using H.comp e.continuous
    · exact fun H => H.comp e.symm.continuous
  exact hc.trans ((OnePoint.continuous_iff_from_nat h).trans (example_2_2_5 u f))
abbrev ReciprocalSequenceTestSpace := p035_l22

end Laures.ABasicCourseInTopology.Chapter02

import Tao.Analysis2.Chapter03.LimitLaws
import Tao.Analysis2.Chapter03.UniformMetric

/-! Exercise 3.4.4. Finite intersections of evaluation cylinders (PDF 64). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter
open scoped Classical

variable {X Y : Type*} {ρ : Y → Y → ℝ}

theorem p063_l44 (X : Type*) (ρ : Y → Y → ℝ) :
    ∃ B : Set (X → Y), B = BoundedFunctions X ρ ∧ ∀ f, f ∈ B ↔ BoundedRangeIn ρ f := by
  -- Specify the total single-valued relations inside the power set of X × Y.
  let graphs := {G ∈ 𝒫 (univ : Set (X × Y)) | ∀ x : X, ∃! y : Y, (x, y) ∈ G}
  let asMap (G : graphs) (x : X) : Y := (G.property.2 x).exists.choose
  have allMaps (f : X → Y) : f ∈ range asMap := by
    let graph : Set (X × Y) := {p | p.2 = f p.1}
    have isGraph : graph ∈ graphs := by
      refine ⟨mem_powerset (subset_univ _), fun x => ?_⟩
      exact ⟨f x, rfl, fun _ member => member⟩
    let G : graphs := ⟨graph, isGraph⟩
    refine ⟨G, ?_⟩
    funext x
    exact (G.property.2 x).exists.choose_spec
  let B := {f ∈ range asMap | BoundedRangeIn ρ f}
  have membership (f : X → Y) : f ∈ B ↔ BoundedRangeIn ρ f :=
    ⟨fun member => member.2, fun bounded => ⟨allMaps f, bounded⟩⟩
  exact ⟨B, Set.ext membership, membership⟩

abbrev BoundedFunctionSetBySpecification := @p063_l44

def exercise_3_4_4_cylinder (x : X) (V : Set Y) : Set (X → Y) := {f | f x ∈ V}
abbrev Cylinder := @exercise_3_4_4_cylinder

def boxAt (S : Finset (X × Set Y)) : Set (X → Y) :=
  {g | ∀ a ∈ S, g ∈ Cylinder a.1 a.2}

def exercise_3_4_4_open (ρ : Y → Y → ℝ) (E : Set (X → Y)) : Prop :=
  ∀ f ∈ E, ∃ S : Finset (X × Set Y), (∀ a ∈ S, OpenIn ρ a.2) ∧ f ∈ boxAt S ∧ boxAt S ⊆ E

abbrev PointwiseOpen := @exercise_3_4_4_open

abbrev pointwiseTopology (X : Type*) (ρ : Y → Y → ℝ) : TopologicalSpace (X → Y) where
  IsOpen := PointwiseOpen ρ
  isOpen_univ := fun _ _ =>
    ⟨∅,by simp,by simp [boxAt],subset_univ _⟩
  isOpen_inter U V hu hv := by
    intro f hf
    obtain ⟨S,hs,hm,he⟩ := hu f hf.1
    obtain ⟨T,ht,hn,hg⟩ := hv f hf.2
    refine ⟨S ∪ T,fun a ha => ?_,fun a ha => ?_,fun g hg' => ?_⟩
    · exact (Finset.mem_union.mp ha).elim (hs a) (ht a)
    · exact (Finset.mem_union.mp ha).elim (hm a) (hn a)
    · exact ⟨he (fun a ha => hg' a (Finset.mem_union_left _ ha)),
        hg (fun a ha => hg' a (Finset.mem_union_right _ ha))⟩
  isOpen_sUnion S h := by
    rintro f ⟨U,hU,hf⟩
    obtain ⟨T,ht,hm,he⟩ := h U hU f hf
    exact ⟨T,ht,hm,he.trans (subset_sUnion_of_mem hU)⟩

theorem exercise_3_4_4_a (X : Type*) (ρ : Y → Y → ℝ) :
    TopologyLaws {E : Set (X → Y) | PointwiseOpen ρ E} :=
  @topologyLaws (X → Y) (pointwiseTopology X ρ)

abbrev PointwiseTopologyLaws := @exercise_3_4_4_a

theorem cylinderOpen (x : X) {V : Set Y} (hv : OpenIn ρ V) : PointwiseOpen ρ (Cylinder x V) := by
  intro f hf
  refine ⟨{(x,V)},?_,?_,fun g hg => hg (x,V) (Finset.mem_singleton_self _)⟩
  · intro a ha
    rw [Finset.mem_singleton] at ha
    rwa [ha]
  · intro a ha
    rw [Finset.mem_singleton] at ha
    rwa [ha]

theorem exercise_3_4_4_b (hρ : MetricLaws ρ) (F : ℕ → X → Y) (f : X → Y) :
    @TopologicalLimit (X → Y) (pointwiseTopology X ρ) 0 F f ↔ PointwiseIn ρ F f := by
  letI := asMetricSpace hρ
  constructor
  · intro h x
    apply (exercise_2_5_2 1 (fun n => F n x) (f x)).mp
    rintro V ⟨ho,hm⟩
    obtain ⟨N,_,ht⟩ := h (Cylinder x V) ⟨cylinderOpen x ((openBridge V).mpr ho),hm⟩
    exact ⟨N+1,by omega,fun n hn => ht n (by omega)⟩
  · intro h E he
    have ho : PointwiseOpen ρ E := he.1
    obtain ⟨S,hs,hm,hu⟩ := ho f he.2
    have hall : ∀ᶠ n in atTop, ∀ a ∈ S, F n ∈ Cylinder a.1 a.2 := by
      apply (eventually_all_finset S).mpr
      intro a ha
      have hx := (exercise_2_5_2 1 (fun n => F n a.1) (f a.1)).mpr (h a.1)
      obtain ⟨N,_,ht⟩ := hx a.2 ⟨(openBridge a.2).mp (hs a ha),hm a ha⟩
      exact eventually_atTop.mpr ⟨N,fun n hn => ht n hn⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hall
    exact ⟨N,by omega,fun n hn => hu (hN n hn)⟩

abbrev PointwiseIsTopologicalConvergence := @exercise_3_4_4_b

theorem remark_3_4_1 (hρ : MetricLaws ρ) (F : ℕ → X → Y) (f : X → Y) :
    letI := pointwiseTopology X ρ
    TopologicalLimitIn (range indexPoint) (sequenceFunction F) ⊤ f ↔ PointwiseIn ρ F f := by
  letI := pointwiseTopology X ρ
  exact (exercise_3_1_4 F f).trans (exercise_3_4_4_b hρ F f)

abbrev PointwiseAsFunctionLimit := @remark_3_4_1

end

end Tao.Analysis2.Chapter03

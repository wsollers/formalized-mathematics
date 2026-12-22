import Vasudeva.MetricSpaces.Chapter01.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology UniformSpace ContinuousMap
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

def definition_1_5_1 (embed : X → Y) :=
  CompleteSpace Y ∧ Isometry embed ∧
    ∀ y, ∃ u : ℕ → X, Tendsto (embed ∘ u) atTop (𝓝 y)
abbrev IsCompletion := @definition_1_5_1

lemma completion_of_dense [CompleteSpace Y] {embed : X → Y}
    (iso : Isometry embed) (dense : DenseRange embed) : definition_1_5_1 embed := by
  refine ⟨inferInstance, iso, fun y => ?_⟩
  obtain ⟨v, lifts, tends⟩ := mem_closure_iff_seq_limit.mp (dense y)
  choose u equality using lifts
  exact ⟨u, (show embed ∘ u = v from funext equality).symm ▸ tends⟩

theorem p062_l03 : definition_1_5_1 ((↑) : ℚ → ℝ) :=
  completion_of_dense (Isometry.of_dist_eq Rat.dist_cast) Rat.denseRange_cast
abbrev RealCompletionOfRationals := p062_l03

theorem p062_l05 (X : Type*) [MetricSpace X] [CompleteSpace X] :
    definition_1_5_1 (id : X → X) :=
  ⟨inferInstance, isometry_id, fun x => ⟨fun _ => x, tendsto_const_nhds⟩⟩
abbrev SelfCompletion := @p062_l05

private theorem intervalCompletion {s : Set ℝ} (inner : Ioo 0 1 ⊆ s)
    (outer : s ⊆ Icc 0 1) : definition_1_5_1 (Set.inclusion outer) := by
  refine completion_of_dense (Isometry.of_dist_eq fun _ _ => rfl) ?_
  intro x
  apply closure_subtype.mpr
  have dense : (x : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.property
  refine closure_mono ?_ dense
  intro t inside
  exact ⟨⟨t, outer (inner inside)⟩, ⟨⟨t, inner inside⟩, rfl⟩, rfl⟩

theorem p062_l04 :
    definition_1_5_1 (Set.inclusion (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc 0 1)) ∧
    definition_1_5_1 (Set.inclusion (Ico_subset_Icc_self : Ico (0:ℝ) 1 ⊆ Icc 0 1)) ∧
    definition_1_5_1 (Set.inclusion (Ioc_subset_Icc_self : Ioc (0:ℝ) 1 ⊆ Icc 0 1)) ∧
    definition_1_5_1 (id : UnitSegment → UnitSegment) :=
  ⟨intervalCompletion Subset.rfl _, intervalCompletion Ioo_subset_Ico_self _,
    intervalCompletion Ioo_subset_Ioc_self _, p062_l05 _⟩
abbrev UnitIntervalCompletions := p062_l04

theorem p062_l06 (a b : ℝ) :
    definition_1_5_1 (fun f : polynomialFunctions (Icc a b) => (f : C(Icc a b, ℝ))) := by
  let polynomials : Set C(Icc a b, ℝ) := polynomialFunctions (Icc a b)
  have dense : Dense polynomials := fun f => continuousMap_mem_polynomialFunctions_closure a b f
  exact completion_of_dense (isometry_subtype_coe (s := polynomials)) dense.denseRange_val
abbrev PolynomialCompletion := p062_l06

theorem definition_1_5_2 (embed : X → Y) :
    (Isometry embed ↔ ∀ x y, dist (embed x) (embed y) = dist x y) ∧
    (Isometry embed → Function.Injective embed) ∧
    (Isometry embed ∧ Function.Surjective embed ↔ ∃ e : X ≃ᵢ Y, ⇑e = embed) := by
  refine ⟨⟨fun h => h.dist_eq, Isometry.of_dist_eq⟩, fun h => h.injective, ?_⟩
  constructor
  · rintro ⟨iso, onto⟩
    exact ⟨⟨Equiv.ofBijective embed ⟨iso.injective, onto⟩, iso⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.isometry, e.surjective⟩
abbrev IsometricEmbeddings := @definition_1_5_2

private theorem ontoExtension {embed : X → Y} (completion : definition_1_5_1 embed)
    [CompleteSpace Y] : ∃ e : Completion X ≃ᵢ Y, ∀ x : X, e x = embed x := by
  have iso := completion.2.1.completion_extension
  have onto : Function.Surjective (Completion.extension embed) := by
    intro y
    obtain ⟨u, tends⟩ := completion.2.2 y
    apply iso.isClosedEmbedding.isClosed_range.mem_of_tendsto tends
    exact Eventually.of_forall fun n =>
      ⟨(u n : Completion X), Completion.extension_coe completion.2.1.uniformContinuous _⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨iso.injective, onto⟩, iso⟩,
    Completion.extension_coe completion.2.1.uniformContinuous⟩

private theorem canonicalCompletion (X : Type*) [MetricSpace X] :
    definition_1_5_1 ((↑) : X → Completion X) :=
  completion_of_dense Completion.coe_isometry Completion.denseRange_coe

theorem theorem_1_5_3 (X : Type*) [MetricSpace X] :
    definition_1_5_1 ((↑) : X → Completion X) ∧
    ∀ {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] (left : X → Y) (right : X → Z),
      definition_1_5_1 left → definition_1_5_1 right →
        ∃ e : Y ≃ᵢ Z, ∀ x, e (left x) = right x := by
  refine ⟨canonicalCompletion X, ?_⟩
  intro Y Z _ _ left right first second
  letI := first.1
  letI := second.1
  obtain ⟨firstMap, firstExtension⟩ := ontoExtension first
  obtain ⟨secondMap, secondExtension⟩ := ontoExtension second
  exact ⟨firstMap.symm.trans secondMap, fun x => by
    rw [← firstExtension x, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply,
      secondExtension]⟩
abbrev CompletionExistsAndIsUnique := @theorem_1_5_3

abbrev Paths (X : Type*) [MetricSpace X] := {u : ℕ → X // CauchySeq u}
def lifted (u : Paths X) (n : ℕ) : Completion X := u.val n

def endpoint (u : Paths X) : Completion X :=
  haveI : Nonempty (Completion X) := ⟨lifted u 0⟩
  limUnder atTop (lifted u)

theorem p064_l08 (u : Paths X) : Tendsto (lifted u) atTop (𝓝 (endpoint u)) :=
  (Completion.coe_isometry.lipschitz.cauchySeq_comp u.property).tendsto_limUnder
abbrev EmbeddedSequenceLimit := @p064_l08

theorem p063_l15 (u v : Paths X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 (dist (endpoint u) (endpoint v))) ∧
      CauchySeq (fun n => dist (u.val n) (v.val n)) := by
  have tends := (p064_l08 u).dist (p064_l08 v)
  simp only [lifted, Completion.dist_eq] at tends
  exact ⟨tends, tends.cauchySeq⟩
abbrev DistanceLimitOfPaths := @p063_l15

def asymptotic (u v : Paths X) :=
  Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 0)

theorem p062_l18 (X : Type*) [MetricSpace X] :
    Equivalence (asymptotic (X := X)) ∧
    ∀ u v : Paths X, asymptotic u v ↔ endpoint u = endpoint v := by
  have same (u v : Paths X) : asymptotic u v ↔ endpoint u = endpoint v := by
    rw [← dist_eq_zero]
    exact ⟨fun tends => tendsto_nhds_unique (p063_l15 u v).1 tends, fun zero =>
      by simpa only [asymptotic, zero] using (p063_l15 u v).1⟩
  exact ⟨⟨fun u => (same u u).mpr rfl, fun {u v} h => (same v u).mpr ((same u v).mp h).symm,
    fun {u v w} h k => (same u w).mpr (((same u v).mp h).trans ((same v w).mp k))⟩, same⟩
abbrev AsymptoticEquivalence := @p062_l18

theorem p062_l47 {u v : Paths X} {x : X} (tends : Tendsto u.val atTop (𝓝 x)) :
    asymptotic u v ↔ Tendsto v.val atTop (𝓝 x) := by
  have first : endpoint u = (x : Completion X) :=
    tendsto_nhds_unique (p064_l08 u) (Completion.coe_isometry.continuous.continuousAt.tendsto.comp tends)
  rw [(p062_l18 X).2, first, Completion.coe_isometry.tendsto_nhds_iff]
  exact ⟨fun equal => by rw [equal]; exact p064_l08 v,
    fun second => tendsto_nhds_unique second (p064_l08 v)⟩
abbrev ClassOfAConvergentPath := @p062_l47

def pathSetoid (X : Type*) [MetricSpace X] : Setoid (Paths X) :=
  ⟨asymptotic, (p062_l18 X).1⟩

def classPoint : Quotient (pathSetoid X) → Completion X :=
  Quotient.lift endpoint (fun u v => ((p062_l18 X).2 u v).mp)

theorem p063_l21 (X : Type*) [MetricSpace X] [Nonempty X] :
    Function.Bijective (classPoint (X := X)) ∧
      definition_1_2_1 (fun u v : Quotient (pathSetoid X) => dist (classPoint u) (classPoint v)) := by
  have injective : Function.Injective (classPoint (X := X)) := by
    intro u v
    induction u, v using Quotient.inductionOn₂ with
    | _ u v => exact fun same => Quotient.sound (((p062_l18 X).2 u v).mpr same)
  let x : X := Classical.arbitrary X
  letI : Nonempty (Quotient (pathSetoid X)) :=
    ⟨Quotient.mk (pathSetoid X) ⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩⟩
  refine ⟨⟨injective, fun y => ?_⟩, pullMetric injective⟩
  obtain ⟨u, tends⟩ := (canonicalCompletion X).2.2 y
  have cauchy : CauchySeq u := by
    simpa only [Metric.cauchySeq_iff, Function.comp_apply, Completion.dist_eq] using tends.cauchySeq
  exact ⟨Quotient.mk _ ⟨u, cauchy⟩, tendsto_nhds_unique (p064_l08 ⟨u, cauchy⟩) tends⟩
abbrev PathQuotientMetric := @p063_l21

theorem p063_l11 (x : X) :
    classPoint (Quotient.mk (pathSetoid X) ⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩) =
      (x : Completion X) :=
  tendsto_nhds_unique (p064_l08 ⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩) tendsto_const_nhds
abbrev ConstantPathEmbedding := @p063_l11

def constantClass (x : X) : Quotient (pathSetoid X) :=
  Quotient.mk _ ⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩

theorem p064_l06 (X : Type*) [MetricSpace X] [Nonempty X] :
    letI := (p063_l21 X).2.space
    definition_1_5_1 (constantClass (X := X)) := by
  letI := (p063_l21 X).2.space
  have transfer : Isometry (classPoint (X := X)) := Isometry.of_dist_eq fun _ _ => rfl
  let identify : Quotient (pathSetoid X) ≃ᵢ Completion X :=
    ⟨Equiv.ofBijective classPoint (p063_l21 X).1, transfer⟩
  have image (x : X) : classPoint (constantClass x) = (x : Completion X) := p063_l11 x
  refine ⟨identify.completeSpace, Isometry.of_dist_eq ?_, ?_⟩
  · intro x y
    rw [← transfer.dist_eq, image, image, Completion.dist_eq]
  · intro point
    induction point using Quotient.inductionOn with
    | _ path =>
      refine ⟨path.val, transfer.tendsto_nhds_iff.mpr ?_⟩
      have same : classPoint ∘ (constantClass ∘ path.val) = lifted path :=
        funext fun n => image (path.val n)
      rw [same]
      exact p064_l08 path
abbrev CompletionByCauchyClasses := @p064_l06

theorem p064_l42 {left : X → Y} {right : X → Z} (first : definition_1_5_1 left)
    (second : definition_1_5_1 right) :
    ∃ compare : Y ≃ᵢ Z, ∀ (u : ℕ → X) (y : Y), Tendsto (left ∘ u) atTop (𝓝 y) →
      Tendsto (right ∘ u) atTop (𝓝 (compare y)) := by
  obtain ⟨compare, agrees⟩ := (theorem_1_5_3 X).2 left right first second
  refine ⟨compare, fun u y tends => ?_⟩
  have same : compare ∘ (left ∘ u) = right ∘ u := funext fun n => agrees (u n)
  rw [← same]
  exact compare.isometry.tendsto_nhds_iff.mp tends
abbrev CompletionComparisonPreservesLimits := @p064_l42

end Vasudeva.MetricSpaces.Chapter01

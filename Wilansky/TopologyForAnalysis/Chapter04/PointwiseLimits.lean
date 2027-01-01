import Wilansky.TopologyForAnalysis.Chapter04.ZeroSets
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter03
universe u
variable {X : Type u} [TopologicalSpace X]

def p080_l27 (g : X → EReal) :=
  (∀ x, g x ≠ ⊥) ∧ ∀ t : ℝ, IsClosed {x | g x ≤ (t : EReal)}
abbrev LowerSemicontinuousExtended := @p080_l27
theorem problem_4_2_201_a {g : X → EReal} (finiteBelow : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuousExtended g ↔ ∀ x : X, ∀ (D : Type u) [Preorder D]
      [Nonempty D] [IsDirectedOrder D] (net : D → X), Tendsto net atTop (𝓝 x) →
        g x ≤ liminf (g ∘ net) atTop := by
  have bridge : LowerSemicontinuousExtended g ↔ LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    refine ⟨fun property t => ?_,fun closed => ⟨finiteBelow,fun t => closed t⟩⟩
    induction t using EReal.rec with
    | bot =>
      have empty : g ⁻¹' Iic ⊥ = ∅ := by ext x; simp [finiteBelow x]
      rw [empty]; exact isClosed_empty
    | coe r => exact property.2 r
    | top => simp
  rw [bridge,lowerSemicontinuous_iff_le_liminf]
  constructor
  · intro lower x D order inhabited directed net limit
    exact (lower x).trans limit.liminf_le_liminf_comp
  · intro lower x
    obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 (𝓝 x))
    have bound := lower x (CanonicalIndex (𝓝 x).sets) CanonicalNet (canonicalMap (𝓝 x)).le
    rwa [liminf_comp,canonicalMap] at bound
abbrev LowerSemicontinuityByNets := @problem_4_2_201_a
theorem problem_4_2_201_b {S : Set X} (opened : IsOpen S) :
    LowerSemicontinuousExtended (fun x => (RealIndicator S x : EReal)) := by
  refine ⟨fun _ => EReal.coe_ne_bot _,fun t => ?_⟩
  simp only [EReal.coe_le_coe_iff]
  exact lowerSemicontinuous_iff_isClosed_preimage.1
    (opened.lowerSemicontinuous_indicator (zero_le_one : (0 : ℝ) ≤ 1)) t
abbrev OpenCharacteristicLowerSemicontinuous := @problem_4_2_201_b
-- `[Nonempty ι]` added because of Errata Wilansky-017.
theorem problem_4_2_202_corrected {ι : Type*} [Nonempty ι] (family : ι → C(X,ℝ)) :
    LowerSemicontinuousExtended (fun x => ⨆ i, (family i x : EReal)) := by
  constructor
  · intro x
    let i := Classical.arbitrary ι
    exact ne_of_gt ((bot_lt_iff_ne_bot.2 (EReal.coe_ne_bot (family i x))).trans_le
      (le_iSup (fun j => (family j x : EReal)) i))
  · intro t
    have equal : {x | (⨆ i, (family i x : EReal)) ≤ (t : EReal)} =
        ⋂ i, {x | family i x ≤ t} := by ext x; simp [iSup_le_iff]
    rw [equal]
    exact isClosed_iInter fun i => problem_4_2_5_d (family i).continuous t
abbrev NonemptySupremumLowerSemicontinuous := @problem_4_2_202_corrected
theorem problem_4_2_202_counterexample (family : Empty → C(Unit,ℝ)) :
    ¬ LowerSemicontinuousExtended (fun x => ⨆ i, (family i x : EReal)) :=
  fun property => property.1 () (by simp)
abbrev EmptySupremumBelowAllowedRange := problem_4_2_202_counterexample

def p080_l50 {Y : Type*} [TopologicalSpace Y] (f : X → Y) := ∃ sequence : ℕ → C(X,Y),
  ∀ x, Tendsto (fun n => sequence n x) atTop (𝓝 (f x))
abbrev BaireOne := @p080_l50
theorem p080_l53 (S : Set X) : IsGδ S ↔ ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ S = ⋂ n, U n :=
  isGδ_iff_eq_iInter_nat
abbrev CountableOpenIntersection := @p080_l53
theorem problem_4_2_205 {f : X → ℝ} (pointwise : BaireOne f) {F : Set ℝ} (closed : IsClosed F) :
    IsGδ (f ⁻¹' F) := by
  obtain ⟨sequence,limit⟩ := pointwise
  rcases F.eq_empty_or_nonempty with rfl | inhabited
  · simp
  let U := fun (k n : ℕ) => {x | Metric.infDist (sequence n x) F < 1 / ((k : ℝ)+1)}
  have equal : f ⁻¹' F = ⋂ k : ℕ, ⋂ start : ℕ, ⋃ n ≥ start, U k n := by
    ext x
    have distance := (Metric.continuous_infDist_pt F).continuousAt.tendsto.comp (limit x)
    simp only [mem_preimage,mem_iInter,mem_iUnion,U,mem_setOf_eq]
    constructor
    · intro member k start
      have small := distance.eventually (eventually_lt_nhds
        (show Metric.infDist (f x) F < 1 / ((k : ℝ)+1) by
          rw [Metric.infDist_zero_of_mem member]; positivity))
      obtain ⟨n,late,near⟩ := ((eventually_ge_atTop start).and small).exists
      exact ⟨n,late,near⟩
    · intro often
      by_contra outside
      have positive := (Metric.infDist_pos_iff_notMem_closure inhabited).mp
        (show f x ∉ closure F by rwa [closed.closure_eq])
      obtain ⟨k,small⟩ := exists_nat_one_div_lt positive
      obtain ⟨start,tail⟩ := eventually_atTop.1 (distance.eventually (eventually_gt_nhds small))
      obtain ⟨n,late,near⟩ := often k start
      exact (tail n late).not_ge near.le
  rw [equal]
  exact IsGδ.iInter fun k => IsGδ.iInter_of_isOpen fun start => isOpen_iUnion fun n =>
    isOpen_iUnion fun _ => isOpen_lt ((problem_4_2_12_b F).comp (sequence n).continuous) continuous_const
abbrev BaireOneClosedPreimage := @problem_4_2_205
theorem problem_4_2_208_a {Z : Type*} [Infinite Z] {f : Z → ℝ}
    (pointwise : @BaireOne Z .cofinite ℝ inferInstance f) (x y : Z) : f x = f y := by
  letI : TopologicalSpace Z := .cofinite
  obtain ⟨sequence,limit⟩ := pointwise
  have constant (n : ℕ) : sequence n x = sequence n y := by
    by_contra different
    obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
    obtain ⟨z,inU,inV⟩ := p067_l26_meet (left.preimage (sequence n).continuous)
      (right.preimage (sequence n).continuous) ⟨x,first⟩ ⟨y,second⟩
    exact disjoint_left.1 apart inU inV
  exact tendsto_nhds_unique (limit x) (by simpa only [← constant] using limit y)
abbrev CofiniteBaireOneConstant := @problem_4_2_208_a
theorem problem_4_2_208_b :
    ∃ f : ℕ → ℝ, (∀ F : Set ℝ, IsClosed F → @IsGδ ℕ .cofinite (f ⁻¹' F)) ∧
      ¬ @BaireOne ℕ .cofinite ℝ inferInstance f := by
  letI : TopologicalSpace ℕ := .cofinite
  haveI : T1Space ℕ := p067_l08 ℕ
  refine ⟨fun n => n,fun F _ => ?_,fun pointwise => ?_⟩
  · let S := ((↑) : ℕ → ℝ) ⁻¹' F
    have equal : S = ⋂ n : ↥(Sᶜ), ({n.val}ᶜ : Set ℕ) := by
      ext x
      rw [mem_iInter]
      exact ⟨fun member n same => n.property ((mem_singleton_iff.1 same) ▸ member),
        fun avoids => Classical.byContradiction fun outside => avoids ⟨x,outside⟩ rfl⟩
    change IsGδ S
    rw [equal]
    exact IsGδ.iInter_of_isOpen fun _ => isClosed_singleton.isOpen_compl
  · have impossible := problem_4_2_208_a pointwise 0 1
    norm_num at impossible
abbrev GDeltaPreimagesDoNotForceBaireOne := problem_4_2_208_b

end Wilansky.TopologyForAnalysis.Chapter04

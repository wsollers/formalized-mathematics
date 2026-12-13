import Bruckner.ElementaryRealAnalysis.Chapter13.HomeomorphismsPlane
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSetsDiscrete
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.IsLUB

/-! §13.6.2. Changing the metric, discrete topology, and failures of
metric invariance. The copy carries unit distance off the diagonal. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

variable {X : Type*}

structure UnitCopy13 (X : Type*) where
  val : X

def unitCopyEquiv13 (X : Type*) : X ≃ UnitCopy13 X where
  toFun := UnitCopy13.mk
  invFun := UnitCopy13.val
  left_inv _ := rfl
  right_inv _ := rfl

instance : MetricSpace (UnitCopy13 X) := by
  classical
  exact metricOfLaws (example_13_3 (UnitCopy13 X))

theorem unitCopyDist13 (x y : UnitCopy13 X) (h : x ≠ y) : dist x y = 1 := by
  classical
  change (if x = y then (0 : ℝ) else 1) = 1
  exact if_neg h

instance : DiscreteTopology (UnitCopy13 X) :=
  DiscreteTopology.of_forall_le_dist zero_lt_one fun x y h => (unitCopyDist13 x y h).ge

theorem unitCopyIff13 [MetricSpace X] :
    TopologicallyEquivalent X (UnitCopy13 X) ↔ DiscreteTopology X := by
  constructor
  · rintro ⟨h⟩
    exact h.symm.discreteTopology
  · intro hd
    letI := hd
    exact ⟨(unitCopyEquiv13 X).toHomeomorphOfDiscrete⟩

theorem exercise_13_6_22_a :
    ∃ (h : Ioo (-1 : ℝ) 1 ≃ₜ ℝ) (A : Set (Ioo (-1 : ℝ) 1)),
      Bornology.IsBounded A ∧ ¬ Bornology.IsBounded (h '' A) := by
  refine ⟨TangentHomeomorphism, univ, Metric.isBounded_iff.mpr ⟨2, ?_⟩, ?_⟩
  · intro x _ y _
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]
  · rw [image_univ, Homeomorph.range_coe]
    exact NormedSpace.unbounded_univ ℝ ℝ

abbrev BoundednessIsNotTopological := exercise_13_6_22_a

private def unitNaturals13 : UnitCopy13 ℕ ≃ₜ ℕ :=
  (unitCopyEquiv13 ℕ).symm.toHomeomorphOfDiscrete

theorem exercise_13_6_22_b :
    ∃ (h : UnitCopy13 ℕ ≃ₜ ℕ) (A : Set (UnitCopy13 ℕ)),
      Metric.diam A = 1 ∧ Metric.diam (h '' A) ≠ 1 := by
  refine ⟨unitNaturals13, {⟨0⟩, ⟨2⟩}, ?_, ?_⟩
  · rw [Metric.diam_pair]
    exact unitCopyDist13 _ _ fun h => by
      have : (0 : ℕ) = 2 := congrArg UnitCopy13.val h
      omega
  · rw [image_insert_eq, image_singleton, Metric.diam_pair]
    change dist (0 : ℕ) 2 ≠ 1
    norm_num [Nat.dist_eq]

abbrev UnitDiameterIsNotTopological := exercise_13_6_22_b

private theorem noNaturalBisector13 (z : ℕ) : dist (0 : ℕ) z ≠ dist 1 z := by
  cases z with
  | zero => norm_num [Nat.dist_eq]
  | succ k =>
    rw [Nat.dist_eq, Nat.dist_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_succ,
      abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) - (k + 1) ≤ 0),
      abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) - (k + 1) ≤ 0)]
    linarith

def hasBisectors13 [MetricSpace X] (A : Set X) :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, dist x z = dist y z

theorem exercise_13_6_22_c :
    ∃ (h : UnitCopy13 ℕ ≃ₜ ℕ) (A : Set (UnitCopy13 ℕ)),
      hasBisectors13 A ∧ ¬ hasBisectors13 (h '' A) := by
  refine ⟨unitNaturals13, univ, ?_, ?_⟩
  · intro x _ y _
    let z : UnitCopy13 ℕ := ⟨x.val + y.val + 1⟩
    have hx : x ≠ z := fun h => by
      have : x.val = x.val + y.val + 1 := congrArg UnitCopy13.val h
      omega
    have hy : y ≠ z := fun h => by
      have : y.val = x.val + y.val + 1 := congrArg UnitCopy13.val h
      omega
    exact ⟨z, trivial, (unitCopyDist13 _ _ hx).trans (unitCopyDist13 _ _ hy).symm⟩
  · rw [image_univ, Homeomorph.range_coe]
    intro h
    obtain ⟨z, _, hz⟩ := h 0 trivial 1 trivial
    exact noNaturalBisector13 z hz

abbrev InternalBisectorsAreNotTopological := exercise_13_6_22_c

def hasCenter13 [MetricSpace X] (A : Set X) :=
  ∃ z : X, ∀ x ∈ A, ∀ y ∈ A, dist x z = dist y z

theorem exercise_13_6_22_d :
    ∃ (h : UnitCopy13 ℕ ≃ₜ ℕ) (A : Set (UnitCopy13 ℕ)),
      hasCenter13 A ∧ ¬ hasCenter13 (h '' A) := by
  let z : UnitCopy13 ℕ := ⟨2⟩
  refine ⟨unitNaturals13, {z}ᶜ, ⟨z, fun x hx y hy =>
    (unitCopyDist13 x z hx).trans (unitCopyDist13 y z hy).symm⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h₀ : (⟨0⟩ : UnitCopy13 ℕ) ≠ z := fun h => by
    have : (0 : ℕ) = 2 := congrArg UnitCopy13.val h
    omega
  have h₁ : (⟨1⟩ : UnitCopy13 ℕ) ≠ z := fun h => by
    have : (1 : ℕ) = 2 := congrArg UnitCopy13.val h
    omega
  exact noNaturalBisector13 w (hw 0 ⟨_, h₀, rfl⟩ 1 ⟨_, h₁, rfl⟩)

abbrev HavingAnEquidistantCenterIsNotTopological := exercise_13_6_22_d

section ChangeMetric

variable [d : MetricSpace X]

def compressedMetric13 (X : Type*) [MetricSpace X] : MetricSpace X :=
  metricOfLaws (exercise_13_2_7 (X := X))

theorem note_321 (x y : X) :
    distanceOf13 (compressedMetric13 X) x y = dist x y / (1 + dist x y) ∧
      distanceOf13 (compressedMetric13 X) x y ≤ dist x y ∧
      distanceOf13 (compressedMetric13 X) x y ≤ 1 :=
  ⟨rfl, exercise_13_2_7_le_dist x y, exercise_13_2_7_le_one x y⟩

abbrev FractionalMetricComparisonForBoundedRemetrization := @note_321

theorem exercise_13_6_28 (X : Type*) [m : MetricSpace X] :
    ∃ e : MetricSpace X, @IsHomeomorph X X (topologyOf13 m) (topologyOf13 e) id ∧
      (letI := e; Metric.ediam (Set.univ : Set X) ≠ ⊤) := by
  have bound : ∀ x y, distanceOf13 (@compressedMetric13 X m) x y ≤ 1 := fun x y => (@note_321 X m x y).2.2
  refine ⟨@compressedMetric13 X m, (p856_l19 m (@compressedMetric13 X m)).mp fun A => ?_, ?_⟩
  · rw [openCriterion13, openCriterion13]
    constructor
    · intro h x hx
      obtain ⟨r, hr, hb⟩ := h x hx
      refine ⟨r / (1 + r), by positivity, fun y hy => hb ?_⟩
      change dist y x / (1 + dist y x) < r / (1 + r) at hy
      change dist y x < r
      exact lt_of_not_ge fun hle =>
        hy.not_ge (note_290_increasing.monotoneOn hr.le dist_nonneg hle)
    · intro h x hx
      obtain ⟨r, hr, hb⟩ := h x hx
      exact ⟨r, hr, fun y hy => hb ((exercise_13_2_7_le_dist y x).trans_lt hy)⟩
  · letI := @compressedMetric13 X m
    exact Metric.isBounded_iff_ediam_ne_top.mp
      (Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => bound x y⟩)

abbrev EveryMetricAdmitsBoundedEquivalentMetric := exercise_13_6_28

def distinctDistances13 (X : Type*) [MetricSpace X] : Set ℝ :=
  {r | ∃ x y : X, x ≠ y ∧ dist x y = r}

theorem exercise_13_6_29 (h : 0 < sInf (distinctDistances13 X)) :
    TopologicallyEquivalent X (UnitCopy13 X) := by
  have hb : BddBelow (distinctDistances13 X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, y, _, rfl⟩
    exact dist_nonneg
  exact unitCopyIff13.mpr (DiscreteTopology.of_forall_le_dist h fun x y hxy =>
    csInf_le hb ⟨x, y, hxy, rfl⟩)

abbrev PositiveSeparationInfimumImpliesDiscreteTopology := @exercise_13_6_29

end ChangeMetric

theorem note_322 :
    TopologicallyEquivalent PositiveReciprocalSpace (UnitCopy13 PositiveReciprocalSpace) ∧
      sInf (distinctDistances13 PositiveReciprocalSpace) = 0 := by
  let u : ℕ → PositiveReciprocalSpace := fun n => ⟨unitFraction13 n, n, rfl⟩
  have ha : StrictAnti unitFraction13 := by
    intro i j hij
    exact one_div_lt_one_div_of_lt i.cast_add_one_pos (add_lt_add_left (Nat.cast_lt.mpr hij) _)
  have hs (n : ℕ) : dist (u n) (u (n+1)) ∈ distinctDistances13 PositiveReciprocalSpace := by
    refine ⟨u n, u (n+1), ?_, rfl⟩
    exact fun h => (ha (Nat.lt_succ_self n)).ne' (congrArg Subtype.val h)
  refine ⟨unitCopyIff13.mpr (discreteTopology_iff_forall_isOpen.mpr
    fun A => (exercise_13_5_3_b A).1), ?_⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, hs 0⟩ ?_ ?_
  · rintro r ⟨x, y, _, rfl⟩
    exact dist_nonneg
  · intro w hw
    obtain ⟨n, hn⟩ := (unitFraction13_tendsto.eventually (gt_mem_nhds hw)).exists
    refine ⟨_, hs n, ?_⟩
    change |unitFraction13 n - unitFraction13 (n+1)| < w
    rw [abs_of_pos (sub_pos.mpr (ha (Nat.lt_succ_self n)))]
    exact (sub_le_self _ (unitFraction13_mem (n+1)).1).trans_lt hn

abbrev DiscreteReciprocalsHaveZeroSeparationInfimum := note_322

theorem exercise_13_6_29_converse :
    ∃ (T : Type) (m : MetricSpace T), @TopologicallyEquivalent T (UnitCopy13 T) m inferInstance ∧
      ¬ 0 < sInf (@distinctDistances13 T m) := by
  exact ⟨PositiveReciprocalSpace, inferInstance, note_322.1, not_lt.mpr note_322.2.le⟩

abbrev PositiveSeparationConverseFails := exercise_13_6_29_converse

abbrev splitIntervals13 := Ioo (2 : ℝ) 3 ∪ Ioo 4 5

theorem exercise_13_6_32_a :
    ¬ TopologicallyEquivalent (Ioo (0 : ℝ) 1) splitIntervals13 := by
  rintro ⟨h⟩
  letI : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hs : IsPreconnected splitIntervals13 := by
    have hu := h.isPreconnected_image.mpr isPreconnected_univ
    rw [image_univ, h.range_coe] at hu
    exact isPreconnected_iff_preconnectedSpace.mpr (preconnectedSpace_iff_univ.mpr hu)
  have ha : (5/2 : ℝ) ∈ splitIntervals13 := Or.inl (by norm_num [mem_Ioo])
  have hb : (9/2 : ℝ) ∈ splitIntervals13 := Or.inr (by norm_num [mem_Ioo])
  have hm := hs.Icc_subset ha hb (show (3 : ℝ) ∈ Icc (5/2) (9/2) by norm_num [mem_Icc])
  norm_num [splitIntervals13, mem_Ioo] at hm

abbrev SingleAndSeparatedOpenIntervalsNotHomeomorphic := exercise_13_6_32_a

theorem exercise_13_6_32_b :
    TopologicallyEquivalent (UnitCopy13 (Ioo (0 : ℝ) 1)) (UnitCopy13 splitIntervals13) := by
  let f : Ioo (0 : ℝ) 1 → splitIntervals13 :=
    fun x => ⟨x.val + 2, Or.inl ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (add_right_cancel (show x.val + 2 = y.val + 2 from congrArg Subtype.val h))
  let g : splitIntervals13 → Ioo (0 : ℝ) 1 := fun x => realToUnitInterval x.val
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (realToUnitInterval.injective h)
  obtain ⟨e, he⟩ := Function.Embedding.schroeder_bernstein hf hg
  let k := ((unitCopyEquiv13 _).symm.trans (Equiv.ofBijective e he)).trans (unitCopyEquiv13 _)
  exact ⟨k.toHomeomorphOfDiscrete⟩

abbrev DiscreteIntervalsHomeomorphicBySchroederBernstein := exercise_13_6_32_b

section Criteria

variable [MetricSpace X]

theorem exercise_13_6_36_a :
    TopologicallyEquivalent X (UnitCopy13 X) ↔
      ∀ F : Set (Set X), (∀ G ∈ F, IsOpen G) → IsOpen (⋂₀ F) := by
  rw [unitCopyIff13]
  constructor
  · intro hd _ _
    exact discreteTopology_iff_forall_isOpen.mp hd _
  · intro h
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let F : Set (Set X) := {G | IsOpen G ∧ x ∈ G}
    have he : ⋂₀ F = {x} := by
      ext y
      constructor
      · exact fun hy => by_contradiction fun hne =>
          mem_sInter.mp hy ({y}ᶜ) ⟨isOpen_compl_singleton, Ne.symm hne⟩ (mem_singleton y)
      · rintro rfl
        exact mem_sInter.mpr fun _ hG => hG.2
    rw [← he]
    exact h F fun _ hG => hG.1

abbrev DiscreteIffArbitraryOpenIntersectionsAreOpen := @exercise_13_6_36_a

/-- Near a non-isolated point, alternate radial bands give disjoint
open sets, both accumulating at the point. -/
private theorem alternatingBands13 (x : X) (hx : ¬ IsOpen ({x} : Set X)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ x ∈ closure U ∧ x ∈ closure V := by
  let S := {r : ℝ | ∃ y : X, 0 < dist x y ∧ dist x y = r}
  have small (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ S, r < ε := by
    by_contra hn
    apply hx
    refine Metric.isOpen_iff.mpr ?_
    intro y hy
    have hxy : y = x := hy
    subst y
    refine ⟨ε, hε, fun z hz => ?_⟩
    exact by_contradiction fun hne =>
      hn ⟨dist x z, ⟨z, dist_pos.mpr (Ne.symm hne), rfl⟩, Metric.mem_ball'.mp hz⟩
  have glb : IsGLB S 0 := by
    constructor
    · rintro _ ⟨y, _, rfl⟩
      exact dist_nonneg
    · intro w hw
      by_contra! h
      obtain ⟨r, hr, hlt⟩ := small w h
      exact hlt.not_ge (hw hr)
  have hn : (0 : ℝ) ∉ S := by
    rintro ⟨_, hp, he⟩
    exact hp.ne' he
  obtain ⟨t, ht, _⟩ := small 1 zero_lt_one
  obtain ⟨r, hanti, _, hlim, hr⟩ := glb.exists_seq_strictAnti_tendsto_of_notMem hn ⟨t, ht⟩
  let band (k : ℕ) : Set X := (fun y => dist x y) ⁻¹' Ioo (r (k + 2)) (r k)
  let bands (j : ℕ) : Set X := ⋃ n : ℕ, band (4*n + j)
  have ho (j : ℕ) : IsOpen (bands j) :=
    isOpen_iUnion fun _ => isOpen_Ioo.preimage (continuous_const.dist continuous_id)
  have hc (j : ℕ) : x ∈ closure (bands j) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    obtain ⟨z, _, hz⟩ := hr (4*N + j + 1)
    refine ⟨z, mem_iUnion.mpr ⟨N, ?_⟩, hz.trans_lt (hN _ (by omega))⟩
    change dist x z ∈ Ioo (r (4*N + j + 2)) (r (4*N + j))
    rw [hz]
    exact ⟨hanti (by omega), hanti (by omega)⟩
  refine ⟨bands 0, bands 2, ho 0, ho 2, disjoint_left.mpr ?_, hc 0, hc 2⟩
  intro z hu hv
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu
  obtain ⟨m, hm⟩ := mem_iUnion.mp hv
  change r (4*n + 0 + 2) < dist x z ∧ dist x z < r (4*n + 0) at hn
  change r (4*m + 2 + 2) < dist x z ∧ dist x z < r (4*m + 2) at hm
  rcases le_or_gt n m with h | h
  · exact (hn.1.trans hm.2).not_ge (hanti.antitone (by omega))
  · exact (hm.1.trans hn.2).not_ge (hanti.antitone (by omega))

theorem exercise_13_6_36_b :
    TopologicallyEquivalent X (UnitCopy13 X) ↔
      ∀ G : Set X, IsOpen G → IsOpen (closure G) := by
  rw [unitCopyIff13]
  constructor
  · exact fun hd _ _ => discreteTopology_iff_forall_isOpen.mp hd _
  · intro h
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    by_contra hx
    obtain ⟨U, V, hu, hv, hd, hxu, hxv⟩ := alternatingBands13 x hx
    exact disjoint_left.mp ((hd.closure_left hv).closure_right (h U hu)) hxu hxv

abbrev DiscreteIffClosuresOfOpenSetsAreOpen := @exercise_13_6_36_b

theorem exercise_13_6_36_c :
    TopologicallyEquivalent X (UnitCopy13 X) ↔ ∀ x : X, IsolatedIn x univ := by
  rw [unitCopyIff13, discreteTopology_iff_isOpen_singleton]
  refine forall_congr' fun x => ?_
  rw [p839_l18_iff]
  constructor
  · exact fun hx => ⟨{x}, ⟨hx, mem_singleton x⟩, inter_univ _⟩
  · rintro ⟨G, hG, he⟩
    rw [inter_univ] at he
    exact he ▸ hG.1

abbrev DiscreteIffAllPointsIsolated := @exercise_13_6_36_c

end Criteria
end Bruckner.ElementaryRealAnalysis.Chapter13

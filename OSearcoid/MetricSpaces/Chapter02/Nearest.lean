import OSearcoid.MetricSpaces.Chapter01.PointFunctions
import OSearcoid.MetricSpaces.Chapter02.Accumulation
import Mathlib.Topology.Compactness.CountablyCompact

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

universe u
variable {X : Type u} [MetricSpace X]

def definition_2_8_1 (z : X) (S : Set X) (s : X) : Prop :=
  s ∈ S ∧ edist z s = PointDistance z S
abbrev Nearest {X : Type*} [MetricSpace X] := @definition_2_8_1 X _

theorem p050_l10 (z : X) (S : Set X) (s : X) :
    Nearest z S s ↔ s ∈ S ∧ IsMinOn (PointFunction z) S s := by
  rw [isMinOn_iff]
  constructor
  · rintro ⟨member, equality⟩
    refine ⟨member, fun y other => ?_⟩
    have comparison := equality.le.trans (infEDist_le_edist_of_mem other)
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at comparison
    exact comparison
  rintro ⟨member, least⟩
  exact ⟨member, (edist_dist _ _).trans (pointDistance_at_minimum member least).symm⟩
abbrev NearestAsProfileMinimum := @p050_l10

theorem example_2_8_2_none : ¬ ∃ s, Nearest (5 : ℝ) (Ioo 7 8) s := by
  rintro ⟨s, nearest⟩
  obtain ⟨⟨left, right⟩, least⟩ := (p050_l10 _ _ _).mp nearest
  obtain ⟨y, above, below⟩ := exists_between left
  have comparison : dist (5 : ℝ) s ≤ dist 5 y :=
    (isMinOn_iff.mp least) y ⟨above, below.trans right⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : 5 - s < 0),
    abs_of_neg (by linarith : 5 - y < 0)] at comparison
  linarith
abbrev OpenIntervalWithoutNearestPoint := example_2_8_2_none

theorem example_2_8_2_two (s : ℝ) :
    Nearest 2 (Icc 0 1 ∪ Icc 3 4) s ↔ s = 1 ∨ s = 3 := by
  have lower (y : ℝ) (member : y ∈ Icc (0 : ℝ) 1 ∪ Icc 3 4) : 1 ≤ dist 2 y := by
    rw [Real.dist_eq]
    rcases member with left | right
    · exact (by linarith [left.2] : 1 ≤ 2 - y).trans (le_abs_self _)
    rw [abs_sub_comm]
    exact (by linarith [right.1] : 1 ≤ y - 2).trans (le_abs_self _)
  have gap := pointDistance_of_bound (y := 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1 ∪ Icc 3 4)
    (by norm_num [Real.dist_eq] : dist (2 : ℝ) 1 = 1) lower
  unfold Nearest definition_2_8_1
  rw [gap, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg zero_le_one, Real.dist_eq]
  constructor
  · rintro ⟨_, equality⟩
    rcases le_total s 2 with leftSide | rightSide
    · rw [abs_of_nonneg (sub_nonneg.mpr leftSide)] at equality
      left; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr rightSide)] at equality
    right; linarith
  rintro (rfl | rfl) <;> norm_num
abbrev ExactlyTwoClosestEndpoints := example_2_8_2_two

theorem example_2_8_2_circle (s : ℂ) : Nearest 0 {w | ‖w‖ = 1} s ↔ ‖s‖ = 1 := by
  refine ⟨fun nearest => nearest.1, fun onCircle => (p050_l10 _ _ _).mpr ⟨onCircle, ?_⟩⟩
  refine isMinOn_iff.mpr fun w member => ?_
  change dist 0 s ≤ dist 0 w
  rw [dist_zero_left, dist_zero_left, onCircle, show ‖w‖ = 1 from member]
abbrev EveryUnitCirclePointNearest := example_2_8_2_circle

theorem nearest_range_iff {Y : Type*} [MetricSpace Y] (f : X → Y) (z : Y) (a : X) :
    Nearest z (range f) (f a) ↔ ∀ b, dist z (f a) ≤ dist z (f b) := by
  rw [p050_l10, isMinOn_iff]
  refine ⟨fun h b => h.2 _ ⟨b, rfl⟩, fun h => ⟨⟨a, rfl⟩, ?_⟩⟩
  rintro _ ⟨b, rfl⟩
  exact h b

theorem p050_l26 {Y : Type*} [MetricSpace Y] {f : X → Y} (copy : Isometry f) (z : Y) :
    Pointlike (fun x => dist z (f x)) := by
  refine ⟨fun _ => dist_nonneg, fun x y => ?_⟩
  rw [← copy.dist_eq x y]
  exact (pointIsPointlike z).2 _ _
abbrev RestrictedProfileIsPointlike := @p050_l26

private theorem extension_evaluation [Nonempty X] (profile : Extension X) (a : X) :
    extensionGap profile (embedPoint a) = profile.val a := by
  apply le_antisymm
  · refine ciSup_le fun b => ?_
    change |profile.val b - dist a b| ≤ profile.val a
    rw [abs_le]
    constructor <;> linarith [(profile.property.2 b a).1, (profile.property.2 a b).2, dist_comm a b]
  have lower := le_ciSup (extensionBound profile (embedPoint a)) a
  change |profile.val a - dist a a| ≤ extensionGap profile (embedPoint a) at lower
  simpa only [dist_self, sub_zero, abs_of_nonneg (profile.property.1 a)] using lower

theorem p050_l33 [Nonempty X] (profile : X → ℝ) (valid : Pointlike profile)
    (nonzero : ∀ a, profile a ≠ 0) :
    ∃ d : Option X → Option X → ℝ, IsMetric d ∧ d none none = 0 ∧
      (∀ a, d none (some a) = profile a ∧ d (some a) none = profile a) ∧
      ∀ a b, d (some a) (some b) = dist a b := by
  let extra : Extension X := ⟨profile, valid⟩
  let includePoint : Option X → Extension X := fun x => x.elim extra embedPoint
  have distinct (a : X) : extra ≠ embedPoint a := by
    intro equal
    have vanishes := congrFun (congrArg Subtype.val equal) a
    exact nonzero a (vanishes.trans (dist_self a))
  have injective : Function.Injective includePoint := by
    rintro (_ | a) (_ | b) equal
    · rfl
    · exact (distinct b equal).elim
    · exact (distinct a equal.symm).elim
    exact congrArg some (pointInjective (congrArg Subtype.val equal))
  have metric := (theorem_1_5_1 (X := X)).1
  refine ⟨_, pullMetric metric includePoint injective, (metric.zero extra extra).mpr rfl,
    fun a => ⟨extension_evaluation extra a, (metric.symm _ _).trans (extension_evaluation extra a)⟩,
    (theorem_1_5_1 (X := X)).2.2.1⟩
abbrev RealizePositiveProfileByOneNewPoint := @p050_l33

theorem nearestFromMinima {Y : Type*} [MetricSpace Y] {f : X → Y} (copy : Isometry f)
    (minimizes : ∀ profile : X → ℝ, Pointlike profile → ∃ a : X, ∀ b, profile a ≤ profile b)
    (z : Y) : ∃ s, Nearest z (range f) s := by
  obtain ⟨a, least⟩ := minimizes _ (p050_l26 copy z)
  exact ⟨f a, (nearest_range_iff f z a).mpr least⟩

theorem theorem_2_8_3 (X : Type u) [MetricSpace X] :
    (IsEmpty X ∨ ∀ (Y : Type u) [MetricSpace Y] (f : X → Y), Isometry f →
      ∀ z : Y, ∃ s, Nearest z (range f) s) ↔
    (Nonempty X → ∀ profile : X → ℝ, Pointlike profile →
      ∃ a : X, ∀ b, profile a ≤ profile b) := by
  constructor
  · intro condition inhabited profile valid
    letI : Nonempty X := inhabited
    have universal := condition.resolve_left (fun empty => empty.false inhabited.some)
    letI := (theorem_1_5_1 (X := X)).1.toSpace
    have copy : Isometry (embedPoint (X := X)) :=
      isometry_iff_dist_eq.mpr (theorem_1_5_1 (X := X)).2.2.1
    obtain ⟨s, nearest⟩ := universal (Extension X) embedPoint copy ⟨profile, valid⟩
    obtain ⟨a, rfl⟩ := nearest.1
    refine ⟨a, fun b => ?_⟩
    have least := (nearest_range_iff _ _ _).mp nearest b
    change extensionGap ⟨profile, valid⟩ (embedPoint a) ≤
      extensionGap ⟨profile, valid⟩ (embedPoint b) at least
    rw [extension_evaluation, extension_evaluation] at least
    exact least
  intro minimizes
  rcases isEmpty_or_nonempty X with empty | inhabited
  · exact Or.inl empty
  right
  intro Y metric f copy z
  exact nearestFromMinima copy (minimizes inhabited) z
abbrev UniversalNearestIffPointlikeMinima := @theorem_2_8_3

theorem p050_l39 {S : Set ℝ} (bounded : Bornology.IsBounded S) (infinite : S.Infinite) :
    (AccumulationPoints S).Nonempty := by
  obtain ⟨x, _, limit⟩ :=
    bounded.isCompact_closure.isCountablyCompact.exists_accPt_of_infinite subset_closure infinite
  rw [accumulation_eq_derivedSet]
  exact ⟨x, limit⟩
abbrev BoundedInfiniteRealSetHasLimit := @p050_l39

theorem p050_l41 {line : ℝ → X} (copy : Isometry line) (z : X) :
    ∃ s, Nearest z (range line) s := by
  let candidates := {x : ℝ | dist z (line x) ≤ dist z (line 0)}
  have closed : IsClosed candidates := isClosed_le (continuous_const.dist copy.continuous)
    continuous_const
  have bounded : Bornology.IsBounded candidates := by
    refine Metric.isBounded_iff.mpr ⟨dist z (line 0) + dist z (line 0), ?_⟩
    intro a ha b hb
    rw [← copy.dist_eq a b]
    exact (dist_triangle_left _ _ z).trans (add_le_add ha hb)
  have compact : IsCountablyCompact candidates := by
    apply isCountablyCompact_iff_infinite_subset_has_accPt.mpr
    intro subset included infinite
    obtain ⟨x, limit⟩ := p050_l39 (bounded.subset included) infinite
    rw [accumulation_eq_derivedSet] at limit
    exact ⟨x, closure_minimal included closed (derivedSet_subset_closure subset limit), limit⟩
  have containsZero : (0 : ℝ) ∈ candidates := by simp [candidates]
  obtain ⟨a, member, least⟩ := compact.isSeqCompact.isCompact.exists_isMinOn ⟨0, containsZero⟩
    (continuous_const.dist copy.continuous : Continuous (fun x => dist z (line x))).continuousOn
  refine ⟨line a, (nearest_range_iff line z a).mpr fun b => ?_⟩
  rcases le_total (dist z (line b)) (dist z (line 0)) with inside | outside
  · exact isMinOn_iff.mp least b inside
  exact le_trans member outside
abbrev RealNearestViaBolzanoWeierstrass := @p050_l41

end OSearcoid.MetricSpaces.Chapter02

import OSearcoid.MetricSpaces.Chapter01.Metrics
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {X I : Type*}

def uniformGap (evaluate : X → I → ℝ) (a b : X) := ⨆ i, |evaluate a i - evaluate b i|

theorem uniformMetric [Nonempty I] (evaluate : X → I → ℝ)
    (distinguishes : Function.Injective evaluate)
    (bounded : ∀ a b, BddAbove (Set.range fun i => |evaluate a i - evaluate b i|)) :
    IsMetric (uniformGap evaluate) := by
  have lower (a b : X) (i : I) : |evaluate a i - evaluate b i| ≤ uniformGap evaluate a b :=
    le_ciSup (bounded a b) i
  constructor
  · intro a b
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (abs_nonneg _).trans (lower a b i)
  · intro a b
    constructor
    · intro zero
      apply distinguishes
      funext i
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm ((lower a b i).trans_eq zero) (abs_nonneg _)))
    rintro rfl; simp [uniformGap]
  · intro a b; exact iSup_congr fun _ => abs_sub_comm _ _
  intro a b c
  exact ciSup_le fun i => (abs_sub_le _ (evaluate b i) _).trans
    (add_le_add (lower a b i) (lower b c i))

abbrev Segment := Set.Icc (0 : ℝ) 1

theorem example_1_1_17 : IsMetric (uniformGap (fun f : Segment → Segment => fun x => (f x).val)) := by
  letI : Nonempty Segment := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply uniformMetric
  · exact fun _ _ equality => funext fun x => Subtype.ext (congrFun equality x)
  intro f g
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [abs_le]
  constructor <;> linarith [(f x).property.1, (f x).property.2, (g x).property.1, (g x).property.2]
abbrev UnitIntervalUniformMetric := example_1_1_17

abbrev Endpoints := {pair : ℝ × ℝ // pair.1 ≤ pair.2}
def endpointGap (a b : Endpoints) := max |b.val.1 - a.val.1| |b.val.2 - a.val.2|

theorem example_1_1_18 : IsMetric endpointGap ∧
    Function.Injective (fun pair : Endpoints => Set.Icc pair.val.1 pair.val.2) := by
  constructor
  · have formula : endpointGap = fun a b : Endpoints => dist a.val b.val := by
      funext a b
      rw [dist_comm]; rfl
    rw [formula]
    exact pullMetric (metricDist _) Subtype.val Subtype.val_injective
  intro a b equal
  have leftA : a.val.1 ∈ Set.Icc b.val.1 b.val.2 := equal ▸ Set.left_mem_Icc.mpr a.property
  have rightA : a.val.2 ∈ Set.Icc b.val.1 b.val.2 := equal ▸ Set.right_mem_Icc.mpr a.property
  have leftB : b.val.1 ∈ Set.Icc a.val.1 a.val.2 := equal.symm ▸ Set.left_mem_Icc.mpr b.property
  have rightB : b.val.2 ∈ Set.Icc a.val.1 a.val.2 := equal.symm ▸ Set.right_mem_Icc.mpr b.property
  exact Subtype.ext (Prod.ext (le_antisymm leftB.1 leftA.1) (le_antisymm rightA.2 rightB.2))
abbrev ClosedIntervalMetric := example_1_1_18

theorem p026_l29 : endpointGap ⟨(0.5, 2.2), by norm_num⟩ ⟨(1.5, 2.8), by norm_num⟩ = 1 := by
  norm_num [endpointGap, max_def, abs_of_nonneg]
abbrev IntervalDistanceCalculation := p026_l29

theorem p026_l54 :
    (∀ a : ℝ, ¬ BddAbove (Set.Ioi a) ∧ ¬ BddAbove (Set.Ici a) ∧
      ¬ BddBelow (Set.Iio a) ∧ ¬ BddBelow (Set.Iic a)) ∧
    (¬ BddAbove (Set.univ : Set ℝ)) ∧
    (∀ a b : ℝ, a < b → Set.Icc a b ≠ Set.Ioo a b ∧ Set.Icc a b ≠ Set.Ico a b ∧
      Set.Icc a b ≠ Set.Ioc a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have noUpper : ¬ BddAbove (Set.Ioi a) := by
      rintro ⟨bound, upper⟩
      obtain ⟨x, larger⟩ := exists_gt (max a bound)
      exact (not_le.mpr (max_lt_iff.mp larger).2) (upper (show x ∈ Set.Ioi a from (max_lt_iff.mp larger).1))
    have noLower : ¬ BddBelow (Set.Iio a) := by
      rintro ⟨bound, lower⟩
      obtain ⟨x, smaller⟩ := exists_lt (min a bound)
      exact (not_le.mpr (lt_min_iff.mp smaller).2) (lower (show x ∈ Set.Iio a from (lt_min_iff.mp smaller).1))
    exact ⟨noUpper, fun bounded => noUpper (bounded.mono Set.Ioi_subset_Ici_self),
      noLower, fun bounded => noLower (bounded.mono Set.Iio_subset_Iic_self)⟩
  · rintro ⟨bound, upper⟩
    exact (not_le.mpr (lt_add_one bound)) (upper (Set.mem_univ _))
  intro a b order
  have left := Set.left_mem_Icc.mpr order.le
  have right := Set.right_mem_Icc.mpr order.le
  exact ⟨fun same => (lt_irrefl a) (show a ∈ Set.Ioo a b from same ▸ left).1,
    fun same => (lt_irrefl b) (show b ∈ Set.Ico a b from same ▸ right).2,
    fun same => (lt_irrefl a) (show a ∈ Set.Ioc a b from same ▸ left).1⟩
abbrev EndpointRestrictions := p026_l54

def directedCost (a b : Bool) : ℝ := if a = b then 0 else if a then 1 else 2

theorem example_1_1_19 : (∀ a b, 0 ≤ directedCost a b ∧ (directedCost a b = 0 ↔ a = b)) ∧
    (∀ a b c, directedCost a c ≤ directedCost a b + directedCost b c) ∧
    directedCost true false ≠ directedCost false true := by
  refine ⟨?_, ?_, by norm_num [directedCost]⟩
  · intro a b; cases a <;> cases b <;> norm_num [directedCost]
  intro a b c; cases a <;> cases b <;> cases c <;> norm_num [directedCost]
abbrev AsymmetricRouteCosts := example_1_1_19

-- Columns are possible shared ancestors; an absent entry disallows that peak.
def peakCost {A : Type*} (depth : X → A → Option ℕ) (a b : X) : Set ℕ :=
  {n | ∃ peak i j, depth a peak = some i ∧ depth b peak = some j ∧ n = i + j}

theorem example_1_1_20 {A : Type*} (depth : X → A → Option ℕ) (a b : X) :
    peakCost depth a b = peakCost depth b a := by
  ext n
  constructor <;> rintro ⟨peak, i, j, first, second, rfl⟩ <;>
    exact ⟨peak, j, i, second, first, add_comm _ _⟩
abbrev CommonAncestorSymmetry := @example_1_1_20

open scoped Classical in
def singlePeakDistance {A : Type*} (depth : X → A → Option ℕ) (a b : X) : ℕ :=
  if a = b then 0 else sInf (peakCost depth a b)

theorem p027_l11 {A : Type*} (depth : X → A → Option ℕ) (a b : X) :
    singlePeakDistance depth a a = 0 ∧ singlePeakDistance depth a b = singlePeakDistance depth b a ∧
    (a ≠ b → (peakCost depth a b).Nonempty →
      IsLeast (peakCost depth a b) (singlePeakDistance depth a b)) := by
  refine ⟨by simp [singlePeakDistance], ?_, ?_⟩
  · unfold singlePeakDistance
    rw [example_1_1_20 depth a b, eq_comm (a := a) (b := b)]
  intro different inhabited
  rw [singlePeakDistance, if_neg different]
  exact ⟨Nat.sInf_mem inhabited, fun _ member => Nat.sInf_le member⟩
abbrev LeastCommonAncestorCost := @p027_l11

def twoLineages : Bool → Fin 3 → Option ℕ
  | false => ![some 1, some 3, some 9]
  | true => ![some 9, some 3, some 1]

theorem p027_l14 : IsLeast (peakCost twoLineages false true) 6 ∧
    (∀ i j, twoLineages false 0 = some i → twoLineages true 0 = some j → 6 < i + j) ∧
    (∀ i j, twoLineages false 2 = some i → twoLineages true 2 = some j → 6 < i + j) := by
  refine ⟨⟨⟨1, 3, 3, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨peak, i, j, left, right, rfl⟩
    fin_cases peak <;> simp [twoLineages] at left right <;> omega
  · intro i j left right; simp [twoLineages] at left right; omega
  intro i j left right; simp [twoLineages] at left right; omega
abbrev NearestPeakNeedNotMinimize := p027_l14

def lineage : Fin 3 → Fin 3 → Option ℕ :=
  ![![some 6, none, some 10], ![some 6, some 2, some 11], ![none, some 3, some 10]]

theorem p027_l16 :
    IsLeast (peakCost lineage 0 1) 12 ∧ IsLeast (peakCost lineage 1 2) 5 ∧
    IsLeast (peakCost lineage 0 2) 20 ∧ (12 + 5 : ℕ) < 20 := by
  refine ⟨⟨⟨0, 6, 6, rfl, rfl, rfl⟩, ?_⟩, ⟨⟨1, 2, 3, rfl, rfl, rfl⟩, ?_⟩,
    ⟨⟨2, 10, 10, rfl, rfl, rfl⟩, ?_⟩, by decide⟩ <;>
    rintro n ⟨peak, i, j, left, right, rfl⟩ <;>
    fin_cases peak <;> simp [lineage] at left right <;> omega
abbrev SinglePeakTriangleFailure := p027_l16

end OSearcoid.MetricSpaces.Chapter01

import OSearcoid.MetricSpaces.Chapter01.Examples

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {X : Type*} [MetricSpace X]

def definition_1_2_1 (z x : X) := dist z x
abbrev PointFunction {X : Type*} [MetricSpace X] := @definition_1_2_1 X _
def pointFamily (X : Type*) [MetricSpace X] := Set.range (PointFunction (X := X))

theorem pointInjective : Function.Injective (PointFunction (X := X)) := by
  intro a b equality
  exact dist_eq_zero.mp ((congrFun equality b).trans (dist_self b))

theorem theorem_1_2_2 : Function.Bijective
    (fun z : X => (⟨PointFunction z, z, rfl⟩ : pointFamily X)) := by
  constructor
  · exact fun _ _ equality => pointInjective (congrArg Subtype.val equality)
  rintro ⟨_, z, rfl⟩
  exact ⟨z, rfl⟩
abbrev PointFamilyBijection := @theorem_1_2_2

theorem example_1_2_3 {n : ℕ} (a b z : Euclidean n) :
    dist a b = PointFunction 0 (b - a) ∧ dist a b = PointFunction z (z - b + a) := by
  change dist a b = dist 0 (b - a) ∧ dist a b = dist z (z - b + a)
  rw [dist_zero_left, ← dist_eq_norm, dist_comm b a, dist_eq_norm a b, dist_eq_norm z,
    show z - (z - b + a) = b - a by abel, norm_sub_rev]
  exact ⟨rfl, rfl⟩
abbrev RecoverFromOneCenter := @example_1_2_3

def threePositions : Option Bool → ℝ
  | none => 0
  | some false => -1
  | some true => 1

theorem p028_l26 :
    ∃ d e : Option Bool → Option Bool → ℝ, IsMetric d ∧ IsMetric e ∧ d none = e none ∧ d ≠ e := by
  have injective : Function.Injective threePositions := by
    rintro (_ | (_ | _)) (_ | (_ | _)) equal <;> try rfl
    all_goals norm_num [threePositions] at equal
  refine ⟨discrete, _, example_1_1_7 _, pullMetric example_1_1_3.1 threePositions injective, ?_, ?_⟩
  · funext x
    rcases x with _ | (_ | _) <;> norm_num [discrete, threePositions] <;> decide
  intro equal
  have impossible := congrFun (congrFun equal (some false)) (some true)
  norm_num [discrete, threePositions] at impossible
abbrev OneProfileInsufficient := p028_l26

theorem p028_l28 (a b : X) : PointFunction b a = dist a b ∧ dist a b = PointFunction a b :=
  ⟨dist_comm _ _, rfl⟩
abbrev RecoverFromAllCenters := @p028_l28

theorem theorem_1_2_4_i (z a b : X) : PointFunction z b - PointFunction z a ≤ dist a b ∧
    dist a b ≤ PointFunction z b + PointFunction z a := by
  unfold PointFunction definition_1_2_1
  constructor <;> linarith [dist_triangle z a b, dist_triangle a z b, dist_comm z a]
abbrev CenterBounds := @theorem_1_2_4_i

theorem theorem_1_2_4_ii (z : X) : PointFunction z z = 0 := dist_self z
abbrev CenterVanishes := @theorem_1_2_4_ii

def definition_1_2_5 (u : X → ℝ) : Prop :=
  (∀ a, 0 ≤ u a) ∧ ∀ a b, u a - u b ≤ dist a b ∧ dist a b ≤ u a + u b
abbrev Pointlike {X : Type*} [MetricSpace X] := @definition_1_2_5 X _

theorem pointIsPointlike (z : X) : Pointlike (PointFunction z) := by
  refine ⟨fun _ => dist_nonneg, fun a b => ?_⟩
  rw [dist_comm]
  exact theorem_1_2_4_i z b a

theorem theorem_1_2_6 (u : X → ℝ) :
    (u ∈ pointFamily X ↔ Pointlike u ∧ 0 ∈ Set.range u) ∧
    (u ∈ pointFamily X → ∃! w, u = PointFunction w) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨pointIsPointlike z, z, theorem_1_2_4_ii z⟩
  · rintro ⟨bounds, z, zero⟩
    refine ⟨z, ?_⟩
    funext x
    change dist z x = u x
    rw [dist_comm]
    linarith [(bounds.2 x z).1, (bounds.2 x z).2]
  rintro ⟨z, rfl⟩
  exact ⟨z, rfl, fun _ equality => pointInjective equality.symm⟩
abbrev PointlikeZeroCriterion := @theorem_1_2_6

abbrev Extension (X : Type*) [MetricSpace X] := {u : X → ℝ // Pointlike u}
def embedPoint (x : X) : Extension X := ⟨PointFunction x, pointIsPointlike x⟩
def extensionGap (u v : Extension X) := uniformGap Subtype.val u v

theorem p032_l13 (u v : Extension X) (b x : X) :
    |u.val x - v.val x| ≤ u.val b + v.val b := by
  rw [abs_le]
  constructor <;> linarith [(u.property.2 x b).1, (u.property.2 x b).2,
    (v.property.2 x b).1, (v.property.2 x b).2]
abbrev PointlikeDifferenceBound := @p032_l13

theorem extensionBound [Nonempty X] (u v : Extension X) :
    BddAbove (Set.range fun x => |u.val x - v.val x|) := by
  obtain ⟨b⟩ := ‹Nonempty X›
  refine ⟨u.val b + v.val b, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact p032_l13 u v b x

theorem theorem_1_5_1 [Nonempty X] :
    IsMetric (extensionGap (X := X)) ∧ pointFamily X ⊆ {u | Pointlike u} ∧
    (∀ a b : X, extensionGap (embedPoint a) (embedPoint b) = dist a b) ∧
    Set.range (fun x : X => (embedPoint x).val) = pointFamily X := by
  refine ⟨uniformMetric Subtype.val Subtype.val_injective extensionBound, ?_, ?_, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact pointIsPointlike x
  intro a b
  apply le_antisymm
  · apply ciSup_le
    intro x
    change |dist a x - dist b x| ≤ dist a b
    rw [dist_comm b x]
    exact theorem_1_1_2 (metricDist _) a x b
  have attained := le_ciSup (extensionBound (embedPoint a) (embedPoint b)) b
  change |dist a b - dist b b| ≤ extensionGap (embedPoint a) (embedPoint b) at attained
  simpa [abs_of_nonneg (dist_nonneg (x := a) (y := b))] using attained
abbrev PointlikeExtension := @theorem_1_5_1

theorem exercise_1_17 (z : X) {k : ℝ} (positive : 0 < k) :
    Pointlike (fun x => PointFunction z x + k) ∧
    ∀ a b, dist a b < (PointFunction z a + k) + (PointFunction z b + k) := by
  have bounds := pointIsPointlike z
  refine ⟨⟨fun x => add_nonneg (bounds.1 x) positive.le, ?_⟩, ?_⟩
  · intro a b
    constructor <;> linarith [(bounds.2 a b).1, (bounds.2 a b).2]
  intro a b
  linarith [(bounds.2 a b).2]
abbrev ShiftedPointFunction := @exercise_1_17

abbrev PositiveLine := Set.Ioi (0 : ℝ)

theorem exercise_1_18_a :
    Pointlike (fun x : PositiveLine => x.val) ∧
    ∀ x : PositiveLine, ∃ y : PositiveLine, y.val < x.val := by
  refine ⟨⟨fun x => le_of_lt x.property, ?_⟩, ?_⟩
  · intro a b
    change a.val - b.val ≤ |a.val - b.val| ∧ |a.val - b.val| ≤ a.val + b.val
    refine ⟨le_abs_self _, abs_le.mpr ?_⟩
    constructor <;> linarith [show 0 < a.val from a.property, show 0 < b.val from b.property]
  intro x
  have positive : 0 < x.val := x.property
  exact ⟨⟨x.val / 2, half_pos positive⟩, half_lt_self positive⟩
abbrev UnattainedPointlikeInfimum := exercise_1_18_a

theorem exercise_1_18_b (z : PositiveLine) (k : ℝ) :
    (fun x : PositiveLine => x.val) ≠ (fun x => PointFunction z x + k) := by
  intro equal
  obtain ⟨y, smaller⟩ := exercise_1_18_a.2 z
  have center : z.val = dist z z + k := congrFun equal z
  rw [dist_self] at center
  have other : y.val = dist z y + k := congrFun equal y
  linarith [dist_nonneg (x := z) (y := y)]
abbrev NotAShiftedCenter := exercise_1_18_b

end OSearcoid.MetricSpaces.Chapter01

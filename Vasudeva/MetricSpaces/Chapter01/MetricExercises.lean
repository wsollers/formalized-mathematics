import Vasudeva.MetricSpaces.Chapter01.Sequences
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology
open scoped Classical
variable {X : Type*}

theorem exercise_1_6_4 [Nonempty X] (d : X → X → ℝ) (nonneg : ∀ x y, 0 ≤ d x y)
    (zero : ∀ x y, d x y = 0 ↔ x = y) (symmetry : ∀ x y, d x y = d y x) :
    definition_1_2_1 d ↔ ∀ x y z, x ≠ y → y ≠ z → x ≠ z → d x z ≤ d x y + d y z := by
  refine ⟨fun metric x y z _ _ _ => metric.triangle x y z,
    fun distinct => ⟨inferInstance, nonneg, zero, symmetry, ?_⟩⟩
  intro x y z
  by_cases first : x = y
  · subst y; simp [(zero x x).mpr rfl]
  by_cases second : y = z
  · subst z; simp [(zero y y).mpr rfl]
  by_cases ends : x = z
  · rw [(zero x z).mpr ends]; exact add_nonneg (nonneg _ _) (nonneg _ _)
  exact distinct _ _ _ first second ends
abbrev DistinctTriangleSuffices := @exercise_1_6_4

def separated [MetricSpace X] (U : Set X) (x y : X) :=
  dist x y + discrete (x ∈ U) (y ∈ U)

lemma separatedMetric [MetricSpace X] [Nonempty X] (U : Set X) :
    definition_1_2_1 (separated U) := by
  have bit := example_1_2_2_v Prop
  refine ⟨inferInstance, fun _ _ => add_nonneg dist_nonneg (bit.nonneg _ _), ?_, ?_, ?_⟩
  · intro x y
    unfold separated
    rw [add_eq_zero_iff_of_nonneg dist_nonneg (bit.nonneg _ _), dist_eq_zero, bit.zero]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  · intro x y; unfold separated; rw [dist_comm, bit.symm]
  · intro x y z; unfold separated
    rw [add_add_add_comm (dist x y)]
    exact add_le_add (dist_triangle x y z) (bit.triangle _ _ _)

theorem exercise_1_6_6_a : definition_1_2_1 (separated (Ioi (0 : ℝ))) :=
  separatedMetric _
abbrev PositiveSideToll := exercise_1_6_6_a

theorem exercise_1_6_6_b [MetricSpace X] [Nonempty X] {f : X → X}
    (injective : Function.Injective f) :
    definition_1_2_1 (fun x y => dist (f x) (f y)) := pullMetric injective
abbrev InjectiveSelfDistance := @exercise_1_6_6_b

theorem exercise_1_6_6_c [MetricSpace X] (U V : Set X)
    (left : U.Nonempty) (_right : V.Nonempty) (_disjoint : Disjoint U V)
    (_cover : U ∪ V = univ) : definition_1_2_1 (separated U) := by
  letI := left.to_subtype
  letI : Nonempty X := ⟨left.choose⟩
  exact separatedMetric _
abbrev PartitionToll := @exercise_1_6_6_c

theorem p066_l28_counterexample :
    let shift := fun x : ℝ => if x < 0 then x else x+1
    dist (shift (-1)) (shift 0) ≠ separated (Ioi (0 : ℝ)) (-1) 0 := by
  norm_num [separated, discrete, Real.dist_eq]
abbrev MisplacedZeroToll := p066_l28_counterexample

-- Zero is not shifted, because of Errata Vasudeva-013.
theorem p066_l28_corrected (x y : ℝ) :
    let shift := fun t : ℝ => if 0 < t then t+1 else t
    dist (shift x) (shift y) = separated (Ioi 0) x y := by
  simp only [separated, discrete, mem_Ioi, Real.dist_eq, eq_iff_iff]
  split_ifs <;> simp only [abs_eq_max_neg] <;> grind
abbrev PositiveTranslationToll := p066_l28_corrected

def rail (x y : ℝ × ℝ) :=
  if x.2 = y.2 then |x.1-y.1| else |x.1| + |x.2-y.2| + |y.1|

theorem p066_l43 (x y : ℝ × ℝ) : |x.1-y.1| ≤ rail x y := by
  unfold rail
  split
  · exact le_rfl
  · have estimate := abs_sub_le x.1 0 y.1
    simp only [sub_zero, zero_sub, abs_neg] at estimate
    linarith [abs_nonneg (x.2-y.2)]
abbrev RailHorizontalBound := p066_l43

lemma railVertical (x y : ℝ × ℝ) : |x.2-y.2| ≤ rail x y := by
  unfold rail
  split
  · rename_i same; simp [same]
  · linarith [abs_nonneg x.1, abs_nonneg y.1]

theorem exercise_1_6_7_a : definition_1_2_1 rail := by
  refine ⟨inferInstance, fun x y => (abs_nonneg _).trans (RailHorizontalBound x y), ?_, ?_, ?_⟩
  · intro x y
    refine ⟨fun zero => Prod.ext ?_ ?_, by rintro rfl; simp [rail]⟩
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((RailHorizontalBound x y).trans_eq zero) (abs_nonneg _)))
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((railVertical x y).trans_eq zero) (abs_nonneg _)))
  · intro x y
    by_cases same : x.2 = y.2
    · simp [rail, same, abs_sub_comm]
    · simp only [rail, if_neg same, if_neg (Ne.symm same), abs_sub_comm x.2 y.2]; ring
  · intro x y z
    by_cases same : x.2 = z.2
    · rw [rail, if_pos same]
      exact (abs_sub_le _ y.1 _).trans (add_le_add (RailHorizontalBound _ _) (RailHorizontalBound _ _))
    have left : |x.1| ≤ |x.1-y.1| + |y.1| := by simpa using abs_sub_le x.1 y.1 0
    have right : |z.1| ≤ |y.1| + |y.1-z.1| := by simpa using abs_sub_le 0 y.1 z.1
    rw [rail, if_neg same]
    by_cases first : x.2 = y.2
    · have last : y.2 ≠ z.2 := first ▸ same
      simp only [rail, if_pos first, if_neg last]; rw [first]; linarith
    by_cases last : y.2 = z.2
    · simp only [rail, if_neg first, if_pos last]; rw [last]; linarith
    simp only [rail, if_neg first, if_neg last]
    linarith [abs_sub_le x.2 y.2 z.2, abs_nonneg y.1]
abbrev RailPlaneMetric := exercise_1_6_7_a

def detour (x y : ℝ) := if x = y then 0 else |x| + |x-y| + |y|

theorem exercise_1_6_7_b : definition_1_2_1 detour := by
  have diagonal : detour = fun x y => rail (x,x) (y,y) := by
    funext x y
    by_cases same : x = y <;> simp [rail, detour, same]
  rw [diagonal]
  have laws := exercise_1_6_7_a
  exact ⟨inferInstance, fun _ _ => laws.nonneg _ _, fun x y => by rw [laws.zero]; simp,
    fun _ _ => laws.symm _ _, fun _ _ _ => laws.triangle _ _ _⟩
abbrev DiagonalDetourMetric := exercise_1_6_7_b

theorem exercise_1_6_8 :
    let x : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    let y : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => t.val^2, continuous_subtype_val.pow 2⟩
    dist x y = 1/4 := by
  intro x y
  obtain ⟨_, point, maximum⟩ := example_1_2_2_ix zero_le_one x y
  apply le_antisymm
  · rw [maximum, Real.norm_eq_abs]
    change |point.val - point.val^2| ≤ 1/4
    rw [abs_of_nonneg (by nlinarith [point.property.1, point.property.2])]
    nlinarith [sq_nonneg (point.val - 1/2)]
  · have lower := ContinuousMap.dist_apply_le_dist (f := x) (g := y)
      (⟨1/2, by norm_num⟩ : Icc (0 : ℝ) 1)
    norm_num [x, y, Real.dist_eq] at lower ⊢
    exact lower
abbrev LineParabolaDistance := exercise_1_6_8

theorem p067_l09 :
    let gap := fun t : ℝ => t - t^2
    (∀ t, deriv gap t = 0 ↔ t = 1/2) ∧ deriv (deriv gap) (1/2) = -2 ∧
    IsMaxOn gap (Icc 0 1) (1/2) ∧ IsLocalMax gap (1/2) ∧
    gap 0 = 0 ∧ gap 1 = 0 ∧ gap (1/2) = 1/4 := by
  intro gap
  have formula : deriv gap = fun x => 1-2*x := by
    funext x
    apply HasDerivAt.deriv
    simpa using! (hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2)
  have bound (t : ℝ) : gap t ≤ gap (1/2) := by
    unfold gap; nlinarith [sq_nonneg (t-1/2)]
  rw [formula]
  refine ⟨fun t => by constructor <;> intro h <;> linarith, ?_,
    fun t _ => bound t, Eventually.of_forall bound, ?_⟩
  · simpa using (((hasDerivAt_id' (1/2 : ℝ)).const_mul 2).const_sub 1).deriv
  · norm_num [gap]
abbrev ParabolicGapMaximum := p067_l09

theorem exercise_1_6_15_6_c [MetricSpace X] (U : Set X) (u : ℕ → X) (x : X) :
    Approaches (separated U) u x ↔
      Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ U ↔ x ∈ U := by
  have bit := example_1_2_2_v Prop
  constructor
  · intro tends
    constructor
    · apply Metric.tendsto_atTop.mpr
      intro ε positive
      obtain ⟨N, near⟩ := tends ε positive
      exact ⟨N, fun n large => lt_of_le_of_lt
        (le_add_of_nonneg_right (bit.nonneg _ _)) (near n large)⟩
    · have fixed : Approaches discrete (fun n => u n ∈ U) (x ∈ U) := by
        intro ε positive
        obtain ⟨N, near⟩ := tends ε positive
        exact ⟨N, fun n large => lt_of_le_of_lt
          (le_add_of_nonneg_left dist_nonneg) (near n large)⟩
      exact ((example_1_3_3_iv _ _).mp fixed).mono fun _ same => iff_of_eq same
  · rintro ⟨tends, fixed⟩ ε positive
    apply eventually_atTop.mp
    filter_upwards [Metric.tendsto_nhds.mp tends ε positive, fixed] with n near same
    simpa [separated, discrete, propext same] using near
abbrev PartitionConvergence := @exercise_1_6_15_6_c

theorem exercise_1_6_15_6_a (u : ℕ → ℝ) (x : ℝ) :
    Approaches (separated (Ioi 0)) u x ↔
      Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, 0 < u n ↔ 0 < x :=
  exercise_1_6_15_6_c _ _ _
abbrev SignConvergence := exercise_1_6_15_6_a

theorem exercise_1_6_15_6_b [MetricSpace X] (f : X → X) (_injective : Function.Injective f)
    (u : ℕ → X) (x : X) :
    Approaches (fun a b => dist (f a) (f b)) u x ↔ Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  approaches_dist
abbrev ImageConvergence := @exercise_1_6_15_6_b

theorem exercise_1_6_15_7_a (u : ℕ → ℝ × ℝ) (x : ℝ × ℝ) :
    Approaches rail u x ↔ Tendsto (fun n => (u n).1) atTop (𝓝 x.1) ∧
      Tendsto (fun n => (u n).2) atTop (𝓝 x.2) ∧
      (x.1 ≠ 0 → ∀ᶠ n in atTop, (u n).2 = x.2) := by
  constructor
  · intro tends
    refine ⟨Metric.tendsto_atTop.mpr ?_, Metric.tendsto_atTop.mpr ?_, ?_⟩
    · intro ε positive
      obtain ⟨N, near⟩ := tends _ positive
      exact ⟨N, fun n large => by rw [Real.dist_eq]; exact (RailHorizontalBound _ _).trans_lt (near n large)⟩
    · intro ε positive
      obtain ⟨N, near⟩ := tends _ positive
      exact ⟨N, fun n large => by rw [Real.dist_eq]; exact (railVertical _ _).trans_lt (near n large)⟩
    · intro nonzero
      obtain ⟨N, near⟩ := tends _ (abs_pos.mpr nonzero)
      refine eventually_atTop.mpr ⟨N, fun n large => ?_⟩
      by_contra missing
      have bad := near n large
      rw [rail, if_neg missing] at bad
      linarith [abs_nonneg (u n).1, abs_nonneg ((u n).2-x.2)]
  · rintro ⟨horizontal, vertical, fixed⟩ ε positive
    apply eventually_atTop.mp
    by_cases zero : x.1 = 0
    · filter_upwards [Metric.tendsto_nhds.mp horizontal _ (half_pos positive),
        Metric.tendsto_nhds.mp vertical _ (half_pos positive)] with n first second
      simp only [Real.dist_eq, zero, sub_zero] at first second
      simp only [rail, zero, abs_zero, sub_zero]; split <;> linarith
    · filter_upwards [Metric.tendsto_nhds.mp horizontal ε positive, fixed zero] with n near same
      simpa only [rail, if_pos same, Real.dist_eq] using near
abbrev RailConvergence := exercise_1_6_15_7_a

theorem exercise_1_6_15_7_b (u : ℕ → ℝ) (x : ℝ) :
    Approaches detour u x ↔ Tendsto u atTop (𝓝 x) ∧ (x ≠ 0 → ∀ᶠ n in atTop, u n = x) := by
  have diagonal : detour = fun a b => rail (a,a) (b,b) := by
    funext a b
    by_cases same : a = b <;> simp [rail, detour, same]
  rw [diagonal]
  change Approaches rail (fun n => (u n, u n)) (x,x) ↔ _
  simpa only [and_self_left] using exercise_1_6_15_7_a (fun n => (u n, u n)) (x,x)
abbrev DetourConvergence := exercise_1_6_15_7_b

end Vasudeva.MetricSpaces.Chapter01

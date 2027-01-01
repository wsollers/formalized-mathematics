import OSearcoid.MetricSpaces.Chapter05.Products
import OSearcoid.MetricSpaces.Chapter04.Subspaces
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02 Chapter03 Chapter04
open scoped ENNReal

theorem exercise_5_1 :
    IsClosed {a : Euclidean 3 | a 2 ≤ a 0 + a 2 ^ 2 * Real.sin (a 0 + a 1)} :=
  isClosed_le (by fun_prop) (by fun_prop)
abbrev ClosedSineInequalityInThreeDimensions := exercise_5_1

theorem exercise_5_6 :
    IsOpen {a : Euclidean 2 | a 0 ∈ Ioo (-1 : ℝ) 1 ∧ a 1 ∈ Ioo (-1 : ℝ) 1} :=
  (isOpen_Ioo.preimage (show Continuous (fun a : Euclidean 2 => a 0) by fun_prop)).inter
    (isOpen_Ioo.preimage (show Continuous (fun a : Euclidean 2 => a 1) by fun_prop))
abbrev CoordinateSquareIsEuclideanOpen := exercise_5_6

def horizontalAxis : Set (Euclidean 2) := {p | p 1 = 0}

theorem exercise_5_7_relative (S : Set horizontalAxis) :
    IsOpen S ↔ ∃ U : Set ℝ, IsOpen U ∧ Subtype.val '' S = planeRectangle U {0} := by
  let axisPoint (t : ℝ) : horizontalAxis := ⟨!₂[t,0], rfl⟩
  have along : Isometry axisPoint := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (!₂[x,0] : Euclidean 2) !₂[y,0] = dist x y
    rw [example_1_1_8.1, Real.dist_eq]
    simp [Real.sqrt_sq_eq_abs, abs_sub_comm]
  have recover (p : horizontalAxis) : axisPoint (p.val 0) = p := by
    apply Subtype.ext
    have height : p.val 1 = 0 := p.property
    ext i
    fin_cases i <;> simp [axisPoint, height]
  constructor
  · intro opened
    refine ⟨axisPoint ⁻¹' S, opened.preimage along.continuous, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨p, member, rfl⟩
      exact ⟨show axisPoint (p.val 0) ∈ S by rwa [recover], p.property⟩
    rintro p ⟨inside, height⟩
    exact ⟨axisPoint (p 0), inside, congrArg Subtype.val (recover ⟨p, height⟩)⟩
  rintro ⟨U, opened, same⟩
  have formula : S = (fun p : horizontalAxis => p.val 0) ⁻¹' U := by
    ext p
    constructor
    · intro inside
      have member := mem_image_of_mem Subtype.val inside
      rw [same] at member
      exact member.1
    intro inside
    have member : p.val ∈ Subtype.val '' S := same.symm.subset ⟨inside, p.property⟩
    obtain ⟨q, insideQ, sameValue⟩ := member
    exact (Subtype.ext sameValue : q = p) ▸ insideQ
  rw [formula]
  exact opened.preimage (by fun_prop)
abbrev AxisOpensAreExactlyRealOpensAtHeightZero := exercise_5_7_relative

theorem exercise_5_7_ambient {U : Set ℝ} (_opened : IsOpen U) :
    IsOpen (planeRectangle U {0}) ↔ U = ∅ := by
  constructor
  · intro ambient
    apply eq_empty_iff_forall_notMem.mpr
    intro x inside
    obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp ambient !₂[x,0] ⟨inside, rfl⟩
    have near : (!₂[x,r/2] : Euclidean 2) ∈ ball !₂[x,0] r := by
      rw [mem_ball, dist_comm, example_1_1_8.1]
      simpa [Real.sqrt_sq_eq_abs, abs_of_pos positive, abs_of_pos (half_pos positive)]
        using half_lt_self positive
    exact (half_pos positive).ne' (show r/2 = 0 from (contained near).2)
  rintro rfl
  simpa [planeRectangle] using (isOpen_empty : IsOpen (∅ : Set (Euclidean 2)))
abbrev OnlyEmptyAxisOpenIsAmbientOpen := @exercise_5_7_ambient

theorem exercise_5_8 :
    (∀ a b : Fin 2 → ℝ, dist a b = max |a 0-b 0| |a 1-b 1|) ∧
    IsOpen {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} := by
  refine ⟨fun a b => ?_, isOpen_lt (by fun_prop) continuous_const⟩
  rw [dist_comm]
  exact (example_1_1_14 2).2.2 b a
abbrev EuclideanDiscIsOpenForTheMaximumDistance := exercise_5_8

variable {X : Type*} [MetricSpace X] {E F : Set X}

def halfNeighborhood (E F : Set X) := ⋃ x ∈ E, ball x (infDist x F / 2)

theorem p299_l33 (closed : IsClosed F) (apart : Disjoint E F) (inhabited : F.Nonempty) :
    (∀ x ∈ E, 0 < infDist x F) ∧ IsOpen (halfNeighborhood E F) ∧ E ⊆ halfNeighborhood E F := by
  have positive (x : X) (inside : x ∈ E) : 0 < infDist x F := by
    rw [← infDist_pos_iff_notMem_closure inhabited, closed.closure_eq]
    exact disjoint_left.mp apart inside
  exact ⟨positive, isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    fun x inside => mem_iUnion₂.mpr ⟨x, inside, mem_ball_self (half_pos (positive x inside))⟩⟩
abbrev OpenHalfClearanceNeighborhoodContainsFirstSet := @p299_l33

theorem p299_l39 (E F : Set X) :
    Disjoint (halfNeighborhood E F) (halfNeighborhood F E) := by
  apply disjoint_left.mpr
  intro z left right
  obtain ⟨x, inE, closeX⟩ := mem_iUnion₂.mp left
  obtain ⟨y, inF, closeY⟩ := mem_iUnion₂.mp right
  have leftBound : infDist x F ≤ dist x y := infDist_le_dist_of_mem inF
  have rightBound : infDist y E ≤ dist y x := infDist_le_dist_of_mem inE
  linarith [mem_ball.mp closeX, mem_ball.mp closeY, dist_triangle_left x y z, dist_comm y x]
abbrev OppositeHalfClearanceUnionsAreDisjoint := @p299_l39

-- Empty sets are treated separately because of Errata OSearcoid-007.
theorem exercise_5_9_separate (closedE : IsClosed E) (closedF : IsClosed F)
    (apart : Disjoint E F) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ E ⊆ U ∧ F ⊆ V ∧ Disjoint U V := by
  rcases E.eq_empty_or_nonempty with rfl | left
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
  rcases F.eq_empty_or_nonempty with rfl | right
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
  obtain ⟨_, openE, insideE⟩ := p299_l33 closedF apart right
  obtain ⟨_, openF, insideF⟩ := p299_l33 closedE apart.symm left
  exact ⟨_, _, openE, openF, insideE, insideF, p299_l39 E F⟩
abbrev DisjointClosedSetsHaveDisjointOpenNeighborhoods := @exercise_5_9_separate

theorem p299_l35_counterexample : PointDistance (0 : ℝ) ∅ = ∞ := (example_2_2_2 _).2
abbrev EmptyOppositeSetGivesNoFiniteHalfRadius := p299_l35_counterexample

def exponentialGraph : Set (Euclidean 2) := {x | x 1 = Real.exp (x 0)}

theorem p299_l43 : IsClosed exponentialGraph ∧ IsClosed horizontalAxis ∧
    Disjoint exponentialGraph horizontalAxis ∧ SetDistance exponentialGraph horizontalAxis = 0 := by
  refine ⟨isClosed_eq (by fun_prop) (by fun_prop), isClosed_eq (by fun_prop) continuous_const,
    disjoint_left.mpr ?_, ?_⟩
  · intro x graph axis
    exact (Real.exp_pos (x 0)).ne (Eq.trans (Eq.symm axis) graph)
  let gap := SetDistance exponentialGraph horizontalAxis
  have upper (t : ℝ) (positive : 0 < t) : gap ≤ ENNReal.ofReal t := by
    let x := Real.log t
    have graph : (!₂[x,t] : Euclidean 2) ∈ exponentialGraph := (Real.exp_log positive).symm
    have axis : (!₂[x,0] : Euclidean 2) ∈ horizontalAxis := rfl
    refine (setDistance_le graph axis).trans_eq ?_
    rw [edist_dist, dist_comm, example_1_1_8.1]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos positive]
  have finite : gap ≠ ∞ := ((upper 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
  by_contra nonzero
  have positive : 0 < gap.toReal := ENNReal.toReal_pos nonzero finite
  exact (half_lt_self positive).not_ge
    ((ENNReal.le_ofReal_iff_toReal_le finite (half_pos positive).le).mp
      (upper _ (half_pos positive)))
abbrev ClosedExponentialGraphAndAxisAreDisjointAtZeroDistance := p299_l43

theorem exercise_5_9_distance :
    ∃ E F U V : Set (Euclidean 2), IsClosed E ∧ IsClosed F ∧ Disjoint E F ∧
      IsOpen U ∧ IsOpen V ∧ E ⊆ U ∧ F ⊆ V ∧ Disjoint U V ∧ ¬ 0 < SetDistance E F := by
  obtain ⟨closedGraph, closedAxis, apart, zero⟩ := p299_l43
  obtain ⟨U, V, left, right, inside, above, separated⟩ :=
    exercise_5_9_separate closedGraph closedAxis apart
  exact ⟨_, _, U, V, closedGraph, closedAxis, apart, left, right, inside, above, separated,
    not_lt.mpr zero.le⟩
abbrev OpenSeparationDoesNotImplyPositiveDistance := exercise_5_9_distance

theorem p299_l43_nonzero :
    IsClosed ({0} : Set ℝ) ∧ IsClosed ({1} : Set ℝ) ∧ Disjoint ({0} : Set ℝ) {1} ∧
    SetDistance ({0} : Set ℝ) {1} ≠ 0 := by
  exact ⟨isClosed_singleton, isClosed_singleton, by simp, by
    rw [example_2_7_4_singletons]; simp⟩
abbrev ClosedDisjointSetsNeedNotHaveZeroDistanceEither := p299_l43_nonzero

end OSearcoid.MetricSpaces.Chapter05

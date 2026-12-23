import Zorich.MathematicalAnalysis2.Chapter09.Density

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace

namespace BrokenLines

abbrev Interval := ↥(Icc (0 : ℝ) 1)
abbrev Graph := SegmentFunction 0 1
abbrev Edge := (ℚ × ℚ) × (ℚ × ℚ)

def spans (e : Edge) (x : Interval) :=
  (e.1.1 : ℝ) ≤ x.val ∧ x.val ≤ (e.2.1 : ℝ)

def value (e : Edge) (x : Interval) : ℝ :=
  let t := (x.val - e.1.1) / ((e.2.1 : ℝ) - e.1.1)
  (1-t)*e.1.2 + t*e.2.2

-- A finite list of segments with rational endpoints covers [0,1].
-- The interpolation formula is required on every segment, including
-- both endpoints when two consecutive segments meet.
def follows (edges : Finset Edge) (g : Graph) : Prop :=
  (∀ x, ∃ e ∈ edges, spans e x) ∧
  ∀ e ∈ edges, (0 ≤ e.1.1 ∧ e.1.1 < e.2.1 ∧ e.2.1 ≤ 1) ∧
    ∀ x, spans e x → g x = value e x

end BrokenLines

open BrokenLines

-- PDF 29:34–37. No assumption of equal spacing enters countability.
def p029_l36 : Set Graph := ⋃ edges : Finset Edge, {g | follows edges g}

theorem p029_l37 : p029_l36.Countable := by
  apply countable_iUnion
  intro edges
  apply Set.Subsingleton.countable
  intro f first g second
  ext x
  obtain ⟨e, member, contains⟩ := first.1 x
  exact ((first.2 e member).2 x contains).trans ((second.2 e member).2 x contains).symm

namespace BrokenLines

-- Use an equally spaced mesh for the approximation. A ramp rises
-- from 0 to 1 on [i, i+1]. Adding the successive changes of height
-- with these weights gives a continuous broken line.
private def ramp (i : ℕ) (t : ℝ) := max 0 (min 1 (t-i))

private def cumulative (q : ℕ → ℚ) (n : ℕ) (t : ℝ) :=
  (q 0 : ℝ) + ∑ i ∈ Finset.range n, ((q (i+1) : ℝ) - q i) * ramp i t

private def line (q : ℕ → ℚ) (n : ℕ) : Graph where
  toFun x := cumulative q n (n*x.val)
  continuous_toFun := by
    unfold cumulative ramp
    apply Continuous.add continuous_const
    exact continuous_finsetSum _ fun _ _ => by fun_prop

private lemma completed (q : ℕ → ℚ) (i : ℕ) {t : ℝ} (past : (i : ℝ) ≤ t) :
    cumulative q i t = q i := by
  induction i with
  | zero => simp [cumulative]
  | succ i previous =>
    push_cast at past
    have used : ramp i t = 1 := by
      rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]
    specialize previous (by linarith)
    unfold cumulative at *
    rw [Finset.sum_range_succ, used]
    linarith

private lemma current (q : ℕ → ℚ) {n i : ℕ} {t : ℝ}
    (index : i < n) (left : (i : ℝ) ≤ t) (right : t ≤ (i : ℝ)+1) :
    cumulative q n t = (1-(t-i))*q i + (t-i)*q (i+1) := by
  induction n with
  | zero => omega
  | succ n previous =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp index with before | rfl
    · have larger : (i : ℝ)+1 ≤ n := by exact_mod_cast before
      have unused : ramp n t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      specialize previous before
      unfold cumulative at *
      rwa [Finset.sum_range_succ, unused, mul_zero, add_zero]
    · have active : ramp i t = t-i := by
        rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]
      have sum := completed q i left
      unfold cumulative at *
      rw [Finset.sum_range_succ, active, ← add_assoc, sum]
      ring

variable {n i : ℕ}

private def edge (q : ℕ → ℚ) (n i : ℕ) : Edge :=
  (((i : ℚ)/n, q i), (((i : ℚ)+1)/n, q (i+1)))

private lemma spans_iff (q : ℕ → ℚ) (positive : 0 < n) (i : ℕ) (x : Interval) :
    spans (edge q n i) x ↔ (i : ℝ) ≤ n*x.val ∧ (n : ℝ)*x.val ≤ i+1 := by
  have factor : (0 : ℝ) < n := by exact_mod_cast positive
  simp only [spans, edge, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
    div_le_iff₀ factor, le_div_iff₀ factor, mul_comm x.val]

private lemma locate (positive : 0 < n) (x : Interval) :
    ∃ i : ℕ, i < n ∧ (i : ℝ) ≤ n*x.val ∧ (n : ℝ)*x.val ≤ i+1 := by
  rcases x.property.2.eq_or_lt with endpoint | interior
  · refine ⟨n-1, by omega, ?_⟩
    rw [endpoint, mul_one, Nat.cast_sub positive, Nat.cast_one]
    constructor <;> linarith
  · have lower : 0 ≤ (n : ℝ)*x.val := mul_nonneg (by positivity) x.property.1
    have upper : (n : ℝ)*x.val < n := mul_lt_of_lt_one_right (by positivity) interior
    exact ⟨_, (Nat.floor_lt lower).mpr upper, Nat.floor_le lower, (Nat.lt_floor_add_one _).le⟩

private lemma line_is_broken (q : ℕ → ℚ) (positive : 0 < n) : line q n ∈ p029_l36 := by
  apply mem_iUnion.mpr
  refine ⟨(Finset.range n).image (edge q n), ?_, ?_⟩
  · intro x
    obtain ⟨i, index, bounds⟩ := locate positive x
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr index),
      (spans_iff q positive i x).mpr bounds⟩
  · intro e member
    obtain ⟨i, index, rfl⟩ := Finset.mem_image.mp member
    have smaller := Finset.mem_range.mp index
    have factor : (0 : ℚ) < n := by exact_mod_cast positive
    refine ⟨⟨by unfold edge; dsimp; positivity, ?_, ?_⟩, ?_⟩
    · exact div_lt_div_of_pos_right (lt_add_one (i : ℚ)) factor
    · exact (div_le_one factor).mpr (by exact_mod_cast smaller)
    · intro x contained
      have bounds := (spans_iff q positive i x).mp contained
      change cumulative q n (n*x.val) = _
      rw [current q smaller bounds.1 bounds.2]
      simp only [value, edge, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
      have scale : (n : ℝ) ≠ 0 := by positivity
      have fraction : (x.val - (i : ℝ)/n) / (((i : ℝ)+1)/n - (i : ℝ)/n) =
          (n : ℝ)*x.val-i := by
        rw [← sub_div, add_sub_cancel_left, one_div, div_inv_eq_mul]
        field_simp
      rw [fraction]

end BrokenLines

namespace BrokenLines

private def node (n i : ℕ) : Interval :=
  ⟨min ((i : ℝ)/n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma node_value {n i : ℕ} (positive : 0 < n) (index : i ≤ n) :
    (node n i).val = (i : ℝ)/n :=
  min_eq_left ((div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast index))

-- Both endpoints of the interval containing x lie within one mesh
-- width. This includes x = 1, which belongs to the final interval.
private lemma endpointDistances {n i : ℕ} (positive : 0 < n) (index : i < n) (x : Interval)
    (left : (i : ℝ) ≤ n*x.val) (right : (n : ℝ)*x.val ≤ i+1) :
    dist (node n i) x ≤ 1/(n : ℝ) ∧ dist (node n (i+1)) x ≤ 1/(n : ℝ) := by
  have factor : (0 : ℝ) < n := by exact_mod_cast positive
  have lower : (i : ℝ)/n ≤ x.val := (div_le_iff₀ factor).mpr (by linarith)
  have upper : x.val ≤ ((i : ℝ)+1)/n := (le_div_iff₀ factor).mpr (by linarith)
  rw [add_div] at upper
  simp only [Subtype.dist_eq, Real.dist_eq, node_value positive index.le,
    node_value positive (show i + 1 ≤ n from index), Nat.cast_add, Nat.cast_one, add_div, abs_le]
  constructor <;> constructor <;> linarith

private lemma weightedError {a b t y bound : ℝ} (left : 0 ≤ t) (right : t ≤ 1)
    (first : |a-y| ≤ bound) (second : |b-y| ≤ bound) :
    |(1-t)*a + t*b - y| ≤ bound := by
  calc
    _ = |(1-t)*(a-y) + t*(b-y)| := by ring_nf
    _ ≤ |(1-t)*(a-y)| + |t*(b-y)| := abs_add_le _ _
    _ = (1-t)*|a-y| + t*|b-y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr right), abs_of_nonneg left]
    _ ≤ (1-t)*bound + t*bound := add_le_add
      (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr right))
      (mul_le_mul_of_nonneg_left second left)
    _ = bound := by ring

end BrokenLines

-- PDF 29:32–37. Uniform continuity controls the changes between
-- adjacent nodes. Choose rational heights with the same error budget.
theorem p029_l34 (f : Graph) {ε : ℝ} (positive : 0 < ε) :
    ∃ g ∈ p029_l36, dist g f < ε := by
  have quarter : 0 < ε/4 := by positivity
  have uniform := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, radius, small⟩ := Metric.uniformContinuous_iff.mp uniform (ε/4) quarter
  obtain ⟨n, fine⟩ : ∃ n : ℕ, 0 < n ∧ 1/(n : ℝ) < δ := by
    obtain ⟨m, mesh⟩ := exists_nat_one_div_lt radius
    exact ⟨m+1, by omega, by simpa using mesh⟩
  obtain ⟨nonzero, mesh⟩ := fine
  choose q close using fun i : ℕ =>
    Metric.denseRange_iff.mp (show DenseRange (fun q : ℚ => (q : ℝ)) from example_9_2_6)
      (f (node n i)) (ε/4) quarter
  refine ⟨line q n, line_is_broken q nonzero, lt_of_le_of_lt ?_ (half_lt_self positive)⟩
  apply (p020_l33 zero_le_one _ _ _).mpr
  intro x
  have endpoint (i : ℕ) (near : dist (node n i) x ≤ 1/(n : ℝ)) :
      |(q i : ℝ) - f x| ≤ ε/2 := by
    rw [← Real.dist_eq]
    have rounded : dist (q i : ℝ) (f (node n i)) < ε/4 := (dist_comm _ _).trans_lt (close i)
    have variation := small (near.trans_lt mesh)
    linarith [dist_triangle (q i : ℝ) (f (node n i)) (f x)]
  obtain ⟨i, index, left, right⟩ := locate nonzero x
  obtain ⟨near, near'⟩ := endpointDistances nonzero index x left right
  change |cumulative q n (n*x.val) - f x| ≤ _
  rw [current q index left right]
  exact weightedError (sub_nonneg.mpr left) (by linarith) (endpoint i near) (endpoint _ near')

theorem example_9_2_8 : SeparableSpace (SegmentFunction 0 1) := by
  refine (definition_9_2_8 _).mpr ⟨p029_l36, p029_l37, Metric.dense_iff.mpr ?_⟩
  intro f ε positive
  obtain ⟨g, broken, close⟩ := p029_l34 f positive
  exact ⟨g, mem_ball.mpr close, broken⟩

abbrev RationalBrokenLines := p029_l36
abbrev CountableBrokenLines := p029_l37
abbrev BrokenLineApproximation := @p029_l34
abbrev ContinuousFunctionsSeparable := example_9_2_8

end
end Zorich.MathematicalAnalysis2.Chapter09

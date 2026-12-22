import Kinsey.TopologyOfSurfaces.Chapter02.Neighborhoods
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric Filter Bornology
open scoped Topology
noncomputable section

def disk := ball (0 : ℂ) 1
def filled := closedBall (0 : ℂ) 1
def rim := sphere (0 : ℂ) 1
def axis : Set ℂ := {z | z.im = 0}
def grid : Set ℂ := {z | z.re ∈ range ((↑) : ℤ → ℝ) ∧ z.im ∈ range ((↑) : ℤ → ℝ)}
def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def points := range (fun n => (reciprocal n : ℂ))
def mixed := disk ∪ (rim ∩ {z | z.re ≤ 0})

theorem reciprocalLimit : Tendsto reciprocal atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem closeTrace {X : Type*} [MetricSpace X] {u : ℕ → X} {x : X}
    (h : Tendsto u atTop (𝓝 x)) : closure (range u) = insert x (range u) := by
  refine Subset.antisymm (closure_minimal (subset_insert _ _) h.isCompact_insert_range.isClosed) ?_
  exact insert_subset (mem_closure_of_tendsto h (Eventually.of_forall fun n => mem_range_self n))
    subset_closure

theorem axisSides {x : ℂ} (hx : x ∈ axis) {r : ℝ} (hr : 0 < r) :
    (∃ z ∈ ball x r, 0 < z.im) ∧ (∃ z ∈ ball x r, z.im < 0) := by
  change x.im = 0 at hx
  have h : ∀ a : ℝ, |a| < r → x + (a : ℂ) * Complex.I ∈ ball x r := by
    intro a ha
    simpa [mem_ball, dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs] using ha
  exact ⟨⟨_, h (r / 2) (by rw [abs_lt]; constructor <;> linarith), by simp [hx, hr]⟩,
    ⟨_, h (-(r / 2)) (by rw [abs_lt]; constructor <;> linarith), by simp [hx, hr]⟩⟩

private theorem axisThin : interior axis = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨r, hr, h⟩ := (definition_2_2_1 _ _).mp hx
  obtain ⟨z, hz, hp⟩ := (axisSides (interior_subset hx) hr).1
  exact hp.ne (show z.im = 0 from h hz).symm

private theorem gridThin : interior grid = ∅ := by
  have hc : grid.Countable := by
    refine (countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) + p.2 * Complex.I)).mono ?_
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a,b), ?_⟩
    simpa [← ha, ← hb] using Complex.re_add_im z
  exact interior_eq_empty_iff_dense_compl.mpr (hc.dense_compl ℝ)

private theorem pointsThin : interior points = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr ((countable_range _).dense_compl ℝ)

private theorem axisClosed : IsClosed axis := isClosed_eq Complex.continuous_im continuous_const
private theorem gridClosed : IsClosed grid :=
  (Real.isClosed_range_intCast.preimage Complex.continuous_re).inter
    (Real.isClosed_range_intCast.preimage Complex.continuous_im)

private theorem pointsLimit : Tendsto (fun n => (reciprocal n : ℂ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp reciprocalLimit

private theorem grows {A : Set ℂ} (h : ∀ n : ℕ, (n : ℂ) ∈ A) : ¬ IsBounded A := by
  intro hb
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact hn.not_ge (by simpa [mem_ball, Complex.norm_natCast] using (mem_ball.mp (hr (h n))).le)

private theorem thinNotOpen {A : Set ℂ} (h : interior A = ∅) (ha : A.Nonempty) : ¬ IsOpen A :=
  fun ho => ha.ne_empty (ho.interior_eq.symm.trans h)

theorem figure_2_3 : (0 : ℂ) ∈ interior disk ∧ (2 : ℂ) ∈ interior diskᶜ ∧
    (1 : ℂ) ∈ frontier disk := by
  rw [interior_compl, disk, isOpen_ball.interior_eq, closure_ball _ one_ne_zero,
    frontier_ball _ one_ne_zero]
  norm_num [mem_ball,mem_closedBall,mem_sphere]
abbrev ThreePointPositions := figure_2_3

theorem figure_2_5 : (-1 : ℂ) ∈ mixed ∩ frontier mixed ∧
    (1 : ℂ) ∈ frontier mixed \ mixed ∧ ¬ IsOpen mixed ∧ ¬ IsClosed mixed := by
  have h₁ : disk ⊆ mixed := subset_union_left
  have h₂ : mixed ⊆ filled :=
    union_subset ball_subset_closedBall (inter_subset_left.trans sphere_subset_closedBall)
  have h₃ : frontier mixed = rim := by
    have hc : closure mixed = filled :=
      Subset.antisymm (closure_minimal h₂ isClosed_closedBall)
        (by rw [show filled = closure disk from (closure_ball _ one_ne_zero).symm]
            exact closure_mono h₁)
    have hi : interior mixed = disk :=
      Subset.antisymm ((interior_mono h₂).trans (interior_closedBall _ one_ne_zero).subset)
        (interior_maximal h₁ isOpen_ball)
    rw [frontier, hc, hi, show filled = closure disk from (closure_ball _ one_ne_zero).symm,
      ← (show IsOpen disk from isOpen_ball).frontier_eq]
    exact frontier_ball _ one_ne_zero
  have hm : (-1 : ℂ) ∈ mixed := by simp [mixed, rim, mem_sphere]
  have hp : (1 : ℂ) ∉ mixed := by simp [mixed, disk, rim, mem_ball, mem_sphere]
  have h : (-1 : ℂ) ∈ frontier mixed := by simp [h₃, rim, mem_sphere]
  have k : (1 : ℂ) ∈ frontier mixed := by simp [h₃, rim, mem_sphere]
  exact ⟨⟨hm,h⟩, ⟨k,hp⟩, fun ho => h.2 (by rw [ho.interior_eq]; exact hm),
    fun hc => hp (frontier_subset_iff_isClosed.mpr hc k)⟩
abbrev HalfRimDisc := figure_2_5

theorem exercise_2_1_1 : ¬ IsOpen filled ∧ IsClosed filled ∧ IsBounded filled := by
  refine ⟨fun h => ?_, isClosed_closedBall, isBounded_closedBall⟩
  have hm : (1 : ℂ) ∈ interior filled := by rw [h.interior_eq]; simp [filled, mem_closedBall]
  simp [filled, interior_closedBall _ one_ne_zero, mem_ball] at hm
abbrev FilledDiscFlags := exercise_2_1_1

theorem exercise_2_1_2 : ¬ IsOpen rim ∧ IsClosed rim ∧ IsBounded rim :=
  ⟨thinNotOpen (interior_sphere _ one_ne_zero) ⟨1, by simp [rim, mem_sphere]⟩,
    isClosed_sphere, isBounded_sphere⟩
abbrev CircleFlags := exercise_2_1_2

theorem exercise_2_1_3 : IsOpen disk ∧ ¬ IsClosed disk ∧ IsBounded disk := by
  refine ⟨isOpen_ball, fun h => ?_, isBounded_ball⟩
  have hm : (1 : ℂ) ∈ closure disk := by simp [disk, closure_ball _ one_ne_zero, mem_closedBall]
  rw [h.closure_eq] at hm
  simp [disk, mem_ball] at hm
abbrev OpenDiscFlags := exercise_2_1_3

theorem exercise_2_1_4 : ¬ IsOpen axis ∧ IsClosed axis ∧ ¬ IsBounded axis :=
  ⟨thinNotOpen axisThin ⟨0,rfl⟩, axisClosed, grows fun n => by simp [axis]⟩
abbrev AxisFlags := exercise_2_1_4

theorem exercise_2_1_5 : IsOpen axisᶜ ∧ ¬ IsClosed axisᶜ ∧ ¬ IsBounded axisᶜ := by
  refine ⟨axisClosed.isOpen_compl, fun h => exercise_2_1_4.1 (isClosed_compl_iff.mp h), ?_⟩
  intro hb
  obtain ⟨r, hr, hs⟩ := hb.subset_ball_lt 0 0
  have hm : (r : ℂ) * Complex.I ∈ axisᶜ := by simp [axis, hr.ne']
  simpa [mem_ball, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hs hm
abbrev OffAxisFlags := exercise_2_1_5

theorem exercise_2_1_6 : ¬ IsOpen grid ∧ IsClosed grid ∧ ¬ IsBounded grid := by
  have h : ∀ n : ℕ, (n : ℂ) ∈ grid :=
    fun n => ⟨⟨(n : ℤ), by simp⟩, ⟨0, by simp⟩⟩
  exact ⟨thinNotOpen gridThin ⟨_,h 0⟩, gridClosed, grows h⟩
abbrev LatticeFlags := exercise_2_1_6

theorem exercise_2_1_7 : ¬ IsOpen points ∧ ¬ IsClosed points ∧ IsBounded points := by
  refine ⟨thinNotOpen pointsThin ⟨_,mem_range_self 0⟩, fun h => ?_,
    Metric.isBounded_range_of_tendsto _ pointsLimit⟩
  have hm : (0 : ℂ) ∈ closure points := by rw [points, closeTrace pointsLimit]; exact mem_insert _ _
  rw [h.closure_eq] at hm
  obtain ⟨n, hn⟩ := hm
  have hp : 0 < reciprocal n := by unfold reciprocal; positivity
  exact hp.ne' (Complex.ofReal_eq_zero.mp hn)
abbrev ReciprocalFlags := exercise_2_1_7

theorem exercise_2_1_8 : IsOpen (univ : Set ℂ) ∧ IsClosed (univ : Set ℂ) ∧
    ¬ IsBounded (univ : Set ℂ) := ⟨isOpen_univ, isClosed_univ, grows fun _ => trivial⟩
abbrev PlaneFlags := exercise_2_1_8

theorem exercise_2_1_9 : IsOpen (∅ : Set ℂ) ∧ IsClosed (∅ : Set ℂ) ∧ IsBounded (∅ : Set ℂ) :=
  ⟨isOpen_empty, isClosed_empty, isBounded_empty⟩
abbrev EmptyFlags := exercise_2_1_9

def triple (A U F C : Set ℂ) := interior A = U ∧ frontier A = F ∧ closure A = C

theorem exercise_2_3_1 : triple filled disk rim filled :=
  ⟨interior_closedBall _ one_ne_zero, frontier_closedBall _ one_ne_zero, isClosed_closedBall.closure_eq⟩
abbrev FilledDiscParts := exercise_2_3_1

private theorem thinParts {A C : Set ℂ} (h : interior A = ∅) (k : closure A = C) :
    triple A ∅ C C := ⟨h, by rw [frontier, h, k, sdiff_empty], k⟩

theorem exercise_2_3_2 : triple rim ∅ rim rim :=
  thinParts (interior_sphere _ one_ne_zero) isClosed_sphere.closure_eq
abbrev CircleParts := exercise_2_3_2

theorem exercise_2_3_3 : triple disk disk rim filled :=
  ⟨isOpen_ball.interior_eq, frontier_ball _ one_ne_zero, closure_ball _ one_ne_zero⟩
abbrev OpenDiscParts := exercise_2_3_3

theorem exercise_2_3_4 : triple axis ∅ axis axis := thinParts axisThin axisClosed.closure_eq
abbrev AxisParts := exercise_2_3_4

theorem exercise_2_3_5 : triple axisᶜ axisᶜ axis univ :=
  ⟨axisClosed.isOpen_compl.interior_eq, (frontier_compl axis).trans exercise_2_3_4.2.1,
    by rw [closure_compl, axisThin, compl_empty]⟩
abbrev OffAxisParts := exercise_2_3_5

theorem exercise_2_3_6 : triple grid ∅ grid grid := thinParts gridThin gridClosed.closure_eq
abbrev LatticeParts := exercise_2_3_6

theorem exercise_2_3_7 : triple points ∅ (insert 0 points) (insert 0 points) :=
  thinParts pointsThin (closeTrace pointsLimit)
abbrev ReciprocalParts := exercise_2_3_7

theorem exercise_2_3_8 : triple univ univ ∅ univ :=
  ⟨interior_univ, frontier_univ, closure_univ⟩
abbrev PlaneParts := exercise_2_3_8

theorem exercise_2_3_9 : triple ∅ ∅ ∅ ∅ := ⟨interior_empty, frontier_empty, closure_empty⟩
abbrev EmptyParts := exercise_2_3_9

end
end Kinsey.TopologyOfSurfaces.Chapter02

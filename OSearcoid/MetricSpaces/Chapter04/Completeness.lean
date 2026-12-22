import OSearcoid.MetricSpaces.Chapter04.Nests

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter02
open scoped ENNReal
universe u
variable {X : Type u} {Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {z : Y}

def ballTrace (f : X → Y) (z : Y) (r : ℝ) := closure (f ⁻¹' ball z r)
def traceNest (f : X → Y) (z : Y) := ballTrace f z '' Ioi 0

theorem p085_l08 (limit : z ∈ closure (range f)) :
    Nest (traceNest f z) ∧ ∀ A ∈ traceNest f z, IsClosed A := by
  refine ⟨⟨⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨r, positive, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, near⟩ := Metric.mem_closure_iff.mp limit r (mem_Ioi.mp positive)
    exact ⟨x, subset_closure (show x ∈ f ⁻¹' ball z r from
      mem_ball.mpr ((dist_comm _ _).trans_lt near))⟩
  · rintro _ ⟨r, _, rfl⟩ _ ⟨s, _, rfl⟩
    exact (le_total r s).imp
      (fun order => closure_mono (preimage_mono (ball_subset_ball order)))
      (fun order => closure_mono (preimage_mono (ball_subset_ball order)))
  rintro _ ⟨r, _, rfl⟩
  exact isClosed_closure
abbrev ClosedTracesAroundAmbientLimitFormNest := @p085_l08

theorem p085_l10 (copy : Isometry f) (z : Y) {r : ℝ} (positive : 0 < r) :
    ediam (ballTrace f z r) ≤ ENNReal.ofReal (2*r) := by
  rw [ballTrace, ediam_closure]
  refine ediam_le fun x left y right => ?_
  rw [edist_dist, ← copy.dist_eq x y]
  apply ENNReal.ofReal_le_ofReal
  have first : dist (f x) z < r := left
  have second : dist (f y) z < r := right
  linarith [dist_triangle (f x) z (f y), dist_comm z (f y)]
abbrev RadiusControlsClosedTraceDiameter := @p085_l10

theorem p085_l11 (copy : Isometry f) (outside : z ∉ range f) :
    Shrinks (traceNest f z) ∧ ⋂₀ traceNest f z = ∅ := by
  constructor
  · unfold Shrinks
    by_contra nonzero
    obtain ⟨r, _, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (bot_lt_iff_ne_bot.mpr nonzero)
    have positive := ENNReal.ofReal_pos.mp above
    have member : ballTrace f z (r/2) ∈ traceNest f z := ⟨_, mem_Ioi.mpr (half_pos positive), rfl⟩
    have upper := p085_l10 copy z (half_pos positive)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at upper
    exact below.not_ge ((iInf₂_le _ member).trans upper)
  apply eq_empty_of_forall_notMem
  intro x common
  have positive := dist_pos.mpr (show f x ≠ z from fun equal => outside ⟨x, equal⟩)
  have member : ballTrace f z (dist (f x) z / 2) ∈ traceNest f z :=
    ⟨_, mem_Ioi.mpr (half_pos positive), rfl⟩
  have within : x ∈ f ⁻¹' closedBall z (dist (f x) z / 2) :=
    closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage copy.continuous) (mem_sInter.mp common _ member)
  exact (half_lt_self positive).not_ge within
abbrev MissingExternalPointProducesEmptyShrinkingNest := @p085_l11

theorem theorem_4_7_2 (X : Type u) [MetricSpace X] :
    UniversallyClosed (X := X) ↔
      ∀ F : Set (Set X), Nest F → (∀ A ∈ F, IsClosed A) → Shrinks F → ∃ z, ⋂₀ F = {z} := by
  constructor
  · intro complete F nested closed shrinking
    refine (exercise_4_14 nested shrinking).resolve_left fun empty => ?_
    refine p084_l36 nested shrinking ?_ complete
    rw [← empty]
    ext x
    simp only [commonLimits, mem_iInter, mem_sInter]
    exact forall_congr' fun A => forall_congr' fun member => by rw [(closed A member).closure_eq]
  intro property Y metric f copy
  apply closure_subset_iff_isClosed.mp
  intro z limit
  by_contra outside
  obtain ⟨nested, closed⟩ := p085_l08 limit
  obtain ⟨shrinking, empty⟩ := p085_l11 copy outside
  obtain ⟨x, unique⟩ := property _ nested closed shrinking
  exact (show (⋂₀ traceNest f z).Nonempty from ⟨x, by rw [unique]; rfl⟩).ne_empty empty
abbrev UniversalClosednessExactlyCantorNestProperty := @theorem_4_7_2

def escapingRays := (fun n : ℕ => Ici ((n : ℝ) + 1)) '' univ

theorem example_4_7_3 : Nest escapingRays ∧
    (∀ A ∈ escapingRays, IsClosed A ∧ Diameter A = ⊤) ∧ ⋂₀ escapingRays = ∅ := by
  refine ⟨⟨⟨_, 0, trivial, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    exact ⟨(n : ℝ) + 1, mem_Ici.mpr le_rfl⟩
  · rintro _ ⟨n, _, rfl⟩ _ ⟨m, _, rfl⟩
    exact (le_total ((m : ℝ) + 1) ((n : ℝ) + 1)).imp Ici_subset_Ici.mpr Ici_subset_Ici.mpr
  · rintro _ ⟨n, _, rfl⟩
    exact ⟨isClosed_Ici, (example_2_1_5_unbounded _ 0).2.1⟩
  apply eq_empty_of_forall_notMem
  intro x common
  obtain ⟨n, large⟩ := exists_nat_gt x
  have below : (n : ℝ) + 1 ≤ x := mem_sInter.mp common _ ⟨n, trivial, rfl⟩
  linarith
abbrev InfiniteDiameterClosedRealRaysEscape := example_4_7_3

def p085_l23 (X : Type*) [MetricSpace X] : Prop :=
  ∀ F : Set (Set X), Nest F → (∀ A ∈ F, IsClosed A) → (⋂₀ F).Nonempty
abbrev CompactByClosedNests := @p085_l23

theorem p085_l21 : UniversallyClosed (X := ℝ) ∧ ¬ p085_l23 ℝ :=
  ⟨p083_l14, fun compact =>
    (compact _ example_4_7_3.1 (fun A member => (example_4_7_3.2.1 A member).1)).ne_empty
      example_4_7_3.2.2⟩
abbrev CompleteRealLineFailsUnrestrictedNestProperty := p085_l21

end OSearcoid.MetricSpaces.Chapter04

import Lebl.BasicAnalysis1.Chapter07.Distances
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Bornology
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem proposition_7_1_10 (S : Set X) :
    definition_7_1_1 (fun x y : S => dist (x : X) (y : X)) := laws S
abbrev RestrictAMetric := @proposition_7_1_10 -- 261:5-6 Restriction retains the four metric laws.

abbrev definition_7_1_11 (S : Set X) : MetricSpace S := inferInstance
abbrev SubspaceMetric := @definition_7_1_11 -- 261:7-10 The subset uses its induced metric and topology.

def definition_7_1_12 (S : Set X) := ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B
abbrev CenterBound := @definition_7_1_12 -- 261:14-18 Boundedness by a real radius about some ambient center, applied to the universe for spaces.

theorem boundBridge [Nonempty X] {S : Set X} : definition_7_1_12 S ↔ IsBounded S := by
  constructor
  · rintro ⟨p,B,h⟩
    exact (isBounded_iff_subset_closedBall p).2 ⟨B,fun x hx => by
      simpa [mem_closedBall,dist_comm] using h x hx⟩
  · intro b
    obtain ⟨p⟩ := ‹Nonempty X›
    obtain ⟨r,h⟩ := (isBounded_iff_subset_closedBall p).1 b
    exact ⟨p,r,fun x hx => (dist_comm p x).le.trans (h hx)⟩

theorem p261_l19 : ¬definition_7_1_12 (univ : Set ℝ) ∧
    ∀ S : Set ℝ, definition_7_1_12 S ↔ BddBelow S ∧ BddAbove S := by
  have e (S : Set ℝ) : definition_7_1_12 S ↔ BddBelow S ∧ BddAbove S := by
    rw [boundBridge]
    constructor
    · intro h
      obtain ⟨r,k⟩ := (isBounded_iff_subset_closedBall 0).1 h
      have l (x : ℝ) (hx : x ∈ S) : -r ≤ x ∧ x ≤ r := by
        simpa [mem_closedBall,Real.dist_eq,abs_le] using k hx
      exact ⟨⟨-r,fun x hx => (l x hx).1⟩,r,fun x hx => (l x hx).2⟩
    · rintro ⟨⟨a,i⟩,b,j⟩
      exact isCompact_Icc.isBounded.subset (show S ⊆ Icc a b from fun _ hx => ⟨i hx,j hx⟩)
  refine ⟨fun h => ?_,e⟩
  obtain ⟨b,u⟩ := ((e _).1 h).2
  exact (lt_add_one b).not_ge (u (mem_univ (b+1)))
abbrev OrderBoundsOnTheLine := p261_l19 -- 261:11-22 Two-sided order bounds coincide with metric bounds; the line has none.

theorem p261_l24_counterexample : ¬∃ p : Empty, ∃ b : ℝ, ∀ x : Empty, example_7_1_7 p x ≤ b :=
  fun ⟨p,_⟩ => nomatch p
abbrev NoCenterInEmptySpace := p261_l24_counterexample -- 261:23-24 No point can serve as a center on the empty type.

theorem p261_l24_corrected [Nonempty X] (h : DiscreteDistances X) :
    definition_7_1_12 (univ : Set X) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  refine ⟨p,1,fun x _ => ?_⟩
  by_cases e : p = x
  · simp [e]
  · exact (h p x e).le
abbrev DiscreteBoundWithCenter := @p261_l24_corrected -- 261:23-24 A nonempty discrete space has a center with radius one.

theorem exercise_7_1_9_a [Nonempty X] (S : Set X) : definition_7_1_12 S ↔
    ∀ p : X, ∃ B > (0:ℝ), ∀ x ∈ S, dist p x ≤ B := by
  constructor
  · rintro ⟨c,r,k⟩ p
    exact ⟨dist p c+|r|+1,by positivity,fun x hx => by
      linarith [dist_triangle p c x,k x hx,le_abs_self r]⟩
  · intro h
    obtain ⟨p⟩ := ‹Nonempty X›
    obtain ⟨r,_,k⟩ := h p
    exact ⟨p,r,k⟩
abbrev MoveBoundCenter := @exercise_7_1_9_a -- 262:58-58 Every center works, with its own positive radius.

theorem exercise_7_1_9_b {S : Set X} (h : S.Nonempty) :
    definition_7_1_12 S ↔ ediam S < ⊤ := by
  letI : Nonempty X := ⟨h.choose⟩
  rw [boundBridge,isBounded_iff_ediam_ne_top,lt_top_iff_ne_top]
abbrev FiniteExtendedDiameter := @exercise_7_1_9_b -- 262:59-59 Nonempty subsets are bounded exactly at finite extended diameter.

abbrev p261_l34 := @Metric.ediam
abbrev ExtendedDiameter := @p261_l34 -- 261:29-35 Take the supremum of all pair distances in the extended nonnegative reals.

theorem p261_l25 [Nonempty X] (S : Set X) :
    (definition_7_1_12 S ↔ ∀ p : X, ∃ B > (0:ℝ), ∀ x ∈ S, dist p x ≤ B) ∧
    (definition_7_1_12 S ↔ ediam S < ⊤) :=
  ⟨exercise_7_1_9_a S,by rw [boundBridge,isBounded_iff_ediam_ne_top,lt_top_iff_ne_top]⟩
abbrev EquivalentBoundCriteria := @p261_l25 -- 261:25-35 Arbitrary-center and diameter tests, with extended diameter zero on the empty set.

theorem exercise_7_1_2 : definition_7_1_1 (fun _ _ : Unit => (0:ℝ)) := by
  constructor <;> intros <;> simp
abbrev SingletonZeroDistance := exercise_7_1_2 -- 261:40-40 A singleton takes the zero metric.

theorem exercise_7_1_3 : ∃ d e : Bool → Bool → ℝ,
    definition_7_1_1 d ∧ definition_7_1_1 e ∧ d ≠ e := by
  have h := exercise_7_1_1 Bool
  refine ⟨_,fun x y => 2 * example_7_1_7 x y,h,
    ⟨fun _ _ => mul_nonneg (by norm_num) (h.nonneg ..),fun x y => by simp [h.zero],
      fun x y => by rw [h.symm],fun x y z => by linarith [h.triangle x y z]⟩,fun e => ?_⟩
  have := congrFun (congrFun e true) false
  norm_num [example_7_1_7] at this
abbrev TwoDistinctTwoPointMetrics := exercise_7_1_3 -- 261:41-42 Unit and double separation give different metrics.

theorem exercise_7_1_4 {d : Fin 3 → Fin 3 → ℝ} (_ : d 0 1 = 5) (_ : d 1 0 = 5)
    (a : d 0 2 = 10) (_ : d 1 2 = 15) (b : d 2 0 = 5) (_ : d 2 1 = 7) :
    ¬definition_7_1_1 d := fun h => by linarith [h.symm 0 2]
abbrev AsymmetricTravelTime := @exercise_7_1_4 -- 262:3-7 The six travel times violate symmetry.

theorem exercise_7_1_6_a (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    definition_7_1_1 (fun x y : X × Y => dist x.1 y.1 + dist x.2 y.2) := by
  constructor
  · intros; positivity
  · intro x y
    rw [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg,dist_eq_zero,dist_eq_zero,Prod.ext_iff]
  · intro x y; rw [dist_comm x.1,dist_comm x.2]
  · intro x y z; linarith [dist_triangle x.1 y.1 z.1,dist_triangle x.2 y.2 z.2]
abbrev SumProductMetric := exercise_7_1_6_a -- 262:12-13 Product distance by addition.

theorem exercise_7_1_6_b (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    definition_7_1_1 (fun x y : X × Y => max (dist x.1 y.1) (dist x.2 y.2)) := laws (X × Y)
abbrev MaximumProductMetric := exercise_7_1_6_b -- 262:14-18 Product distance by maximum.

theorem exercise_7_1_10_a {a b : ℝ} (h : a ≤ b) : diam (Icc a b) = b-a := Real.diam_Icc h
abbrev SegmentDiameter := @exercise_7_1_10_a -- 262:61-62 Diameter of a closed real segment.

theorem exercise_7_1_10_b {n : ℕ} [NeZero n] {r : ℝ} (p : 0 < r) :
    diam {x : E n | (∑ i, x i ^ 2) < r^2} = 2*r := by
  have e : {x : E n | (∑ i, x i ^ 2) < r^2} = ball 0 r := by
    ext x
    rw [mem_ball,(example_7_1_5 n).2,Real.sqrt_lt' p]
    simp
  rw [e,diam_ball_eq _ p.le]
abbrev OpenEuclideanBallDiameter := @exercise_7_1_10_b -- 262:63-66 Diameter in positive dimension is twice the radius.

theorem exercise_7_1_10_c [Nontrivial X] (h : DiscreteDistances X) (p : X) :
    diam {p} = 0 ∧ diam (univ : Set X) = 1 ∧ definition_7_1_12 (univ : Set X) := by
  have b := p261_l24_corrected h
  obtain ⟨q,hq⟩ := exists_ne p
  refine ⟨by simp,le_antisymm (diam_le_of_forall_dist_le zero_le_one ?_) ?_,b⟩
  · intro x _ y _
    by_cases e : x = y
    · simp [e]
    · exact (h _ _ e).le
  · rw [← h q p hq]
    exact dist_le_diam_of_mem (boundBridge.mp b) trivial trivial
abbrev DiscreteDiameters := @exercise_7_1_10_c -- 262:67-68 Singleton and nontrivial discrete space have diameters zero and one.

theorem exercise_7_1_11_a : ∃ d : ℕ → ℕ → ℝ, definition_7_1_1 d ∧
    ¬∃ n B, ∀ m, d n m ≤ B := by
  refine ⟨_,pull example_7_1_2 (Nat.cast_injective (R := ℝ)),?_⟩
  rintro ⟨n,B,h⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (B+n)
  exact (not_le_of_gt (by linarith : B < -((n:ℝ)-m))) ((neg_le_abs _).trans (h m))
abbrev UnboundedCountingMetric := exercise_7_1_11_a -- 263:3-4 Pull back real distances along the counting sequence.

theorem exercise_7_1_11_b : ∃ d : ℕ → ℕ → ℝ, definition_7_1_1 d ∧ ∃ n B, ∀ m, d n m ≤ B :=
  ⟨_,exercise_7_1_1 ℕ,0,1,fun m => by unfold example_7_1_7; split <;> norm_num⟩
abbrev BoundedCountingMetric := exercise_7_1_11_b -- 263:5-5 Unit separation bounds the naturals.

theorem exercise_7_1_11_c : ∃ d : ℕ → ℕ → ℝ, definition_7_1_1 d ∧
    ∀ n, ∀ ε > 0, ∃ m, m ≠ n ∧ d n m < ε := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let f : ℕ → ℝ := fun n => (e n : ℝ)
  refine ⟨_,pull example_7_1_2 (show Function.Injective f from Rat.cast_injective.comp e.injective),
    fun n ε h => ?_⟩
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show f n < f n + ε by linarith)
  obtain ⟨m,rfl⟩ := e.surjective q
  change f n < f m at l
  change f m < f n + ε at u
  exact ⟨m,fun h => l.ne (congrArg f h.symm),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
abbrev DenseCountingMetric := exercise_7_1_11_c -- 263:6-7 Transport rational distances to remove all isolated naturals.

end Lebl.BasicAnalysis1.Chapter07

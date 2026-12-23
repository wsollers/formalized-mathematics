import Tao.Analysis2.Chapter01.Balls
import Tao.Analysis2.Chapter01.Convergence

/-! §1.2. Adherence, open and closed sets and their properties (PDF 26–27). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set Filter Topology
open scoped Classical

variable {X : Type*} {d : X → X → ℝ}

theorem proposition_1_2_10 (hd : MetricLaws d) (E : Set X) (x : X) :
    (x ∈ ClosureOf d E ↔ x ∈ InteriorOf d E ∨ x ∈ BoundaryOf d E) ∧
    (x ∈ ClosureOf d E ↔ ∃ u : ℕ → X, (∀ n ≥ 1, u n ∈ E) ∧ ConvergesIn d 1 u x) := by
  constructor
  · change _ ↔ _ ∨ (x ∉ InteriorOf d E ∧ x ∉ ExteriorOf d E)
    rw [exteriorBridge, mem_compl_iff, not_not]
    have hi : x ∈ InteriorOf d E → x ∈ ClosureOf d E := fun h r hr =>
      ⟨x, (remark_1_2_4 hd x).2.1 _ hr, (remark_1_2_6 hd E).1 h⟩
    tauto
  · constructor
    · intro hx
      have hex : ∀ n : ℕ, ∃ y ∈ E, d y x < 1 / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨y, hy, he⟩ := hx (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨y, he, hy⟩
      choose u hu hdist using hex
      refine ⟨u, fun n _ => hu n, fun ε hε => ?_⟩
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
      exact ⟨max N 1, by omega, fun n hn => (hdist n).le.trans (hN n (by omega)).le⟩
    · rintro ⟨u, hu, h⟩ r hr
      obtain ⟨N, hm, hN⟩ := h (r / 2) (half_pos hr)
      exact ⟨u N, (hN N le_rfl).trans_lt (half_lt_self hr), hu N (by omega)⟩

abbrev AdherentPointCriteria := @proposition_1_2_10
abbrev exercise_1_2_2 := @proposition_1_2_10
abbrev VerifyAdherentPointCriteria := @exercise_1_2_2

theorem corollary_1_2_11 (hd : MetricLaws d) (E : Set X) :
    ClosureOf d E = InteriorOf d E ∪ BoundaryOf d E ∧ ClosureOf d E = (ExteriorOf d E)ᶜ := by
  exact ⟨Set.ext fun x => (proposition_1_2_10 hd E x).1, by rw [exteriorBridge, compl_compl]⟩

abbrev ClosureDecomposition := @corollary_1_2_11

def definition_1_2_12_closed (d : X → X → ℝ) (E : Set X) := BoundaryOf d E ⊆ E
abbrev ClosedIn := @definition_1_2_12_closed

def definition_1_2_12_open (d : X → X → ℝ) (E : Set X) := BoundaryOf d E ∩ E = ∅
abbrev OpenIn := @definition_1_2_12_open

theorem p026_l21 (E : Set X) (h₁ : (BoundaryOf d E ∩ E).Nonempty)
    (h₂ : (BoundaryOf d E \ E).Nonempty) : ¬ OpenIn d E ∧ ¬ ClosedIn d E := by
  obtain ⟨x, hx, hne⟩ := h₂
  exact ⟨h₁.ne_empty, fun h => hne (h hx)⟩

abbrev MixedBoundary := @p026_l21

lemma openBridge [MetricSpace X] (E : Set X) : OpenIn dist E ↔ IsOpen E := by
  unfold OpenIn definition_1_2_12_open
  rw [boundaryBridge, frontier, ← interior_eq_iff_isOpen]
  constructor
  · intro h
    apply Subset.antisymm interior_subset
    intro x hx
    by_contra hn
    exact Set.notMem_empty x (h ▸ (show x ∈ (closure E \ interior E) ∩ E from
      ⟨⟨subset_closure hx, hn⟩, hx⟩))
  · intro h
    rw [h]
    exact Set.eq_empty_of_forall_notMem fun _ h => h.1.2 h.2

lemma closedBridge [MetricSpace X] (E : Set X) : ClosedIn dist E ↔ IsClosed E := by
  unfold ClosedIn definition_1_2_12_closed
  rw [boundaryBridge, frontier, ← closure_eq_iff_isClosed]
  constructor
  · intro h
    refine Subset.antisymm (fun x hx => ?_) subset_closure
    by_cases hi : x ∈ interior E
    · exact interior_subset hi
    · exact h ⟨hx, hi⟩
  · intro h
    rw [h]
    exact sdiff_subset

theorem example_1_2_13 :
    OpenIn RealDistance (Ioo 1 2) ∧ ClosedIn RealDistance (Icc 1 2) ∧
    ¬ OpenIn RealDistance (Ico 1 2) ∧ ¬ ClosedIn RealDistance (Ico 1 2) ∧
    BoundaryOf RealDistance (Ioo 1 2) = {1, 2} ∧
    BoundaryOf RealDistance (Icc 1 2) = {1, 2} := by
  have h := example_1_2_7.2.2.2.2.1
  obtain ⟨ho, hc⟩ := p026_l21 (d := RealDistance) (Ico 1 2)
    ⟨1, by rw [h]; simp, by norm_num⟩ ⟨2, by rw [h]; simp, by norm_num⟩
  exact ⟨(openBridge _).mpr isOpen_Ioo, (closedBridge _).mpr isClosed_Icc, ho, hc,
    (boundaryBridge _).trans (frontier_Ioo (by norm_num)),
    (boundaryBridge _).trans (frontier_Icc (by norm_num))⟩

abbrev IntervalOpenClosed := example_1_2_13

theorem remark_1_2_14 (_hd : MetricLaws d) :
    (∀ E : Set X, OpenIn d E ∧ ClosedIn d E ↔ BoundaryOf d E = ∅) ∧
    (InteriorOf d univ = univ ∧ OpenIn d univ ∧ ClosedIn d univ) ∧
    (ExteriorOf d ∅ = univ ∧ OpenIn d ∅ ∧ ClosedIn d ∅) ∧
    ∀ E : Set X, OpenIn discreteDistance E ∧ ClosedIn discreteDistance E := by
  have h (d : X → X → ℝ) (E : Set X) : OpenIn d E ∧ ClosedIn d E ↔ BoundaryOf d E = ∅ := by
    constructor
    · rintro ⟨ho, hc⟩
      exact (inter_eq_left.mpr hc).symm.trans ho
    · intro he
      simp [OpenIn, ClosedIn, definition_1_2_12_open, definition_1_2_12_closed, he]
  have hi : InteriorOf d univ = univ :=
    eq_univ_of_forall fun _ => ⟨1, zero_lt_one, subset_univ _⟩
  have he : ExteriorOf d ∅ = univ :=
    eq_univ_of_forall fun _ => ⟨1, zero_lt_one, inter_empty _⟩
  exact ⟨h d, ⟨hi, (h _ _).mpr (by ext; simp [BoundaryOf, definition_1_2_5_boundary, hi])⟩,
    ⟨he, (h _ _).mpr (by ext; simp [BoundaryOf, definition_1_2_5_boundary, he])⟩,
    fun E => (h _ _).mpr (example_1_2_8 E).2.2⟩

abbrev EmptyBoundaryCriterion := @remark_1_2_14

theorem proposition_1_2_15_a (hd : MetricLaws d) (E : Set X) :
    (OpenIn d E ↔ E = InteriorOf d E) ∧
    (OpenIn d E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ OpenBall d x r ⊆ E) := by
  have hi : OpenIn d E ↔ E ⊆ InteriorOf d E := by
    constructor
    · intro h x hx
      by_contra hn
      have hb : x ∈ BoundaryOf d E :=
        ⟨hn, fun he => (remark_1_2_6 hd E).2.1 he hx⟩
      exact (show (BoundaryOf d E ∩ E).Nonempty from ⟨x, hb, hx⟩).ne_empty h
    · intro h
      exact eq_empty_of_forall_notMem fun _ hmem => hmem.1.1 (h hmem.2)
  exact ⟨hi.trans ⟨fun h => Subset.antisymm h (remark_1_2_6 hd E).1, fun h => h.le⟩,
    hi.trans ⟨fun h _ hx => h hx, fun h => fun x => h x⟩⟩

abbrev OpenSetCriterion := @proposition_1_2_15_a

theorem proposition_1_2_15_b (hd : MetricLaws d) (E : Set X) :
    (ClosedIn d E ↔ ClosureOf d E ⊆ E) ∧
    (ClosedIn d E ↔ ∀ (m : ℤ) (u : ℕ → X) (x : X),
      (∀ n : ℕ, m ≤ (n : ℤ) → u n ∈ E) → ConvergesIn d m u x → x ∈ E) := by
  have hc : ClosedIn d E ↔ ClosureOf d E ⊆ E := by
    rw [(corollary_1_2_11 hd E).1, union_subset_iff, and_iff_right (remark_1_2_6 hd E).1]
    rfl
  refine ⟨hc, hc.trans ⟨?_, ?_⟩⟩
  · intro h m u x hu hx
    apply h
    intro r hr
    obtain ⟨N, hm, hN⟩ := hx (r / 2) (half_pos hr)
    exact ⟨u N, (hN N le_rfl).trans_lt (half_lt_self hr), hu N hm⟩
  · intro h x hx
    obtain ⟨u, hu, hlim⟩ := (proposition_1_2_10 hd E x).2.mp hx
    exact h 1 u x (fun n hn => hu n (by omega)) hlim

abbrev ClosedSetCriterion := @proposition_1_2_15_b

def closedMetricBall (d : X → X → ℝ) (x : X) (r : ℝ) := {y | d y x ≤ r}

theorem proposition_1_2_15_c (hd : MetricLaws d) (x : X) (r : ℝ) (_hr : 0 < r) :
    OpenIn d (OpenBall d x r) ∧ ClosedIn d (closedMetricBall d x r) := by
  constructor
  · apply (proposition_1_2_15_a hd _).2.mpr
    intro y hy
    refine ⟨r - d y x, sub_pos.mpr hy, fun z hz => ?_⟩
    exact (hd.triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)
  · apply (proposition_1_2_15_b hd _).1.mpr
    intro y hy
    change d y x ≤ r
    by_contra! h
    obtain ⟨z, hz, hzx⟩ := hy _ (sub_pos.mpr h)
    change d z y < d y x - r at hz
    change d z x ≤ r at hzx
    rw [hd.symm z y] at hz
    linarith [hd.triangle y z x]

abbrev OpenAndClosedBalls := @proposition_1_2_15_c

theorem proposition_1_2_15_d (hd : MetricLaws d) (x : X) : ClosedIn d {x} := by
  apply (proposition_1_2_15_b hd _).1.mpr
  intro y hy
  by_contra hne
  obtain ⟨z, hz, hzx⟩ := hy _ (hd.pos y x hne)
  change z = x at hzx
  subst z
  exact (hd.symm x y).not_lt hz

abbrev ClosedSingleton := @proposition_1_2_15_d

theorem proposition_1_2_15_e (hd : MetricLaws d) (E : Set X) :
    OpenIn d E ↔ ClosedIn d Eᶜ := by
  letI := asMetricSpace hd
  change OpenIn dist E ↔ ClosedIn dist Eᶜ
  rw [openBridge, closedBridge, isClosed_compl_iff]

abbrev OpenComplementClosed := @proposition_1_2_15_e

theorem proposition_1_2_15_f (hd : MetricLaws d) {ι : Type*} [Finite ι] :
    (∀ E : ι → Set X, (∀ i, OpenIn d (E i)) → OpenIn d (⋂ i, E i)) ∧
    (∀ F : ι → Set X, (∀ i, ClosedIn d (F i)) → ClosedIn d (⋃ i, F i)) := by
  letI := asMetricSpace hd
  exact ⟨fun E h => (openBridge _).mpr (isOpen_iInter_of_finite fun i => (openBridge _).mp (h i)),
    fun F h => (closedBridge _).mpr (isClosed_iUnion_of_finite fun i => (closedBridge _).mp (h i))⟩

abbrev FiniteSetOperations := @proposition_1_2_15_f

theorem proposition_1_2_15_g (hd : MetricLaws d) {ι : Type*} :
    (∀ E : ι → Set X, (∀ i, OpenIn d (E i)) → OpenIn d (⋃ i, E i)) ∧
    (∀ F : ι → Set X, (∀ i, ClosedIn d (F i)) → ClosedIn d (⋂ i, F i)) := by
  constructor
  · intro E h
    apply (proposition_1_2_15_a hd _).2.mpr
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a hd _).2.mp (h i) x hi
    exact ⟨r, hr, hb.trans (subset_iUnion E i)⟩
  · intro F h
    apply (proposition_1_2_15_b hd _).1.mpr
    intro x hx
    apply mem_iInter.mpr
    intro i
    apply (proposition_1_2_15_b hd _).1.mp (h i)
    intro r hr
    obtain ⟨y, hy, hF⟩ := hx r hr
    exact ⟨y, hy, mem_iInter.mp hF i⟩

abbrev ArbitrarySetOperations := @proposition_1_2_15_g

theorem proposition_1_2_15_h (hd : MetricLaws d) (E : Set X) :
    (OpenIn d (InteriorOf d E) ∧ InteriorOf d E ⊆ E ∧
      ∀ V, OpenIn d V → V ⊆ E → V ⊆ InteriorOf d E) ∧
    (ClosedIn d (ClosureOf d E) ∧ E ⊆ ClosureOf d E ∧
      ∀ K, ClosedIn d K → E ⊆ K → ClosureOf d E ⊆ K) := by
  letI := asMetricSpace hd
  have hi : InteriorOf d E = interior E := interiorBridge E
  have hc : ClosureOf d E = closure E := closureBridge E
  rw [hi, hc]
  exact ⟨⟨(openBridge _).mpr isOpen_interior, interior_subset,
      fun _ h he => interior_maximal he ((openBridge _).mp h)⟩,
    ⟨(closedBridge _).mpr isClosed_closure, subset_closure,
      fun _ h he => closure_minimal he ((closedBridge _).mp h)⟩⟩

abbrev LargestOpenSmallestClosed := @proposition_1_2_15_h

abbrev exercise_1_2_3_a := @proposition_1_2_15_a
abbrev VerifyOpenSetCriterion := @exercise_1_2_3_a

abbrev exercise_1_2_3_b := @proposition_1_2_15_b
abbrev VerifyClosedSetCriterion := @exercise_1_2_3_b

abbrev exercise_1_2_3_c := @proposition_1_2_15_c
abbrev VerifyOpenAndClosedBalls := @exercise_1_2_3_c

abbrev exercise_1_2_3_d := @proposition_1_2_15_d
abbrev VerifyClosedSingleton := @exercise_1_2_3_d

abbrev exercise_1_2_3_e := @proposition_1_2_15_e
abbrev VerifyOpenComplementClosed := @exercise_1_2_3_e

abbrev exercise_1_2_3_f := @proposition_1_2_15_f
abbrev VerifyFiniteSetOperations := @exercise_1_2_3_f

abbrev exercise_1_2_3_g := @proposition_1_2_15_g
abbrev VerifyArbitrarySetOperations := @exercise_1_2_3_g

abbrev exercise_1_2_3_h := @proposition_1_2_15_h
abbrev VerifyLargestOpenSmallestClosed := @exercise_1_2_3_h

theorem exercise_1_2_4_a (hd : MetricLaws d) (x : X) (r : ℝ) (hr : 0 < r) :
    ClosureOf d (OpenBall d x r) ⊆ closedMetricBall d x r :=
  (proposition_1_2_15_h hd _).2.2.2 _ (proposition_1_2_15_c hd x r hr).2
    (fun y h => (show d y x < r from h).le)

abbrev ClosureOfBallSubset := @exercise_1_2_4_a

theorem exercise_1_2_4_b :
    ∃ (d : Bool → Bool → ℝ) (x : Bool) (r : ℝ), MetricLaws d ∧ 0 < r ∧
      ClosureOf d (OpenBall d x r) ≠ closedMetricBall d x r := by
  let d := discreteDistance (X := Bool)
  have hd := example_1_1_11 Bool
  refine ⟨d, false, 1, hd, zero_lt_one, ?_⟩
  intro heq
  have ht : true ∈ closedMetricBall d false 1 := by
    simp [closedMetricBall, d, discreteDistance]
  rw [← heq] at ht
  have h := (proposition_1_2_15_b hd _).1.mp
    ((remark_1_2_14 hd).2.2.2 (OpenBall d false 1)).2 ht
  change true ∈ OpenBall discreteDistance false 1 at h
  rw [unitDiscreteBall] at h
  contradiction

abbrev ClosureOfBallMayDiffer := exercise_1_2_4_b

end
end Tao.Analysis2.Chapter01

import Zorich.MathematicalAnalysis2.Chapter09.Subspaces

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric Filter Topology

variable {X : Type*} {d : X → X → ℝ}

-- PDF 25:27–33. Repeat Example 2 with the given triangle inequality.
theorem exercise_9_1_1_a (metric : definition_9_1_1 d) (f : ℝ → ℝ)
    (_continuous : ContinuousOn f (Ici 0)) (nonnegative : ∀ t, 0 ≤ t → 0 ≤ f t)
    (zero : f 0 = 0) (concave : StrictConcaveOn ℝ (Ici 0) f) :
    definition_9_1_1 (fun x y => f (d x y)) := by
  have increasing := p019_l16 nonnegative concave
  refine ⟨fun x y => ?_, fun x y => by rw [metric.symmetry], ?_⟩
  · constructor
    · intro same
      exact (metric.zero x y).mp (increasing.injOn (p018_l25 metric x y)
        self_mem_Ici (same.trans zero.symm))
    · intro same
      rw [(metric.zero _ _).mpr same, zero]
  intro x y z
  have first := p018_l25 metric x y
  have second := p018_l25 metric y z
  refine (increasing.monotoneOn (p018_l25 metric x z) (add_nonneg first second)
    (metric.triangle x y z)).trans ?_
  rcases first.eq_or_lt with same | positive
  · simp [← same, zero]
  rcases second.eq_or_lt with same | forward
  · simp [← same, zero]
  linarith [p019_l18 zero concave positive forward]

theorem exercise_9_1_1_b (metric : definition_9_1_1 d) :
    definition_9_1_1 (fun x y => d x y / (1 + d x y)) ∧
      ∀ x y, d x y / (1 + d x y) < 1 := by
  have positive (x y) : 0 < 1 + d x y :=
    add_pos_of_pos_of_nonneg zero_lt_one (p018_l25 metric x y)
  refine ⟨⟨fun x y => ?_, fun x y => by rw [metric.symmetry], ?_⟩, ?_⟩
  · rw [div_eq_zero_iff, or_iff_left (positive x y).ne', metric.zero]
  · intro x y z
    let a := d x y
    let b := d y z
    have first : 0 ≤ a := p018_l25 metric x y
    have second : 0 ≤ b := p018_l25 metric y z
    have weak : d x z / (1 + d x z) ≤ (a+b)/(1+(a+b)) := by
      rw [div_le_div_iff₀ (positive x z) (by positivity)]
      linarith [show d x z ≤ a + b from metric.triangle x y z]
    -- Apply Example 2 on the real line to three consecutive points.
    have bound := p019_l21.2.1.triangle (a+b) b 0
    apply weak.trans
    simpa [abs_of_nonneg first, abs_of_nonneg second, abs_of_nonneg (add_nonneg first second)]
      using bound
  · intro x y
    exact (div_lt_one (positive x y)).mpr (by linarith)

variable [MetricSpace X]

-- PDF 25:34–39. The bar in the third set is closure. The tilde
-- in the fourth set denotes the closed ball.
theorem exercise_9_1_2 (discrete : ∀ x y : X, x ≠ y → dist x y = 1) (a : X) :
    ball a (1/2) = {a} ∧ ball a 1 = {a} ∧ closure (ball a 1) = {a} ∧
    closedBall a 1 = univ ∧ ball a (3/2) = univ ∧
    {x | dist a x = 1/2} = ∅ ∧ {x | dist a x = 1} = {a}ᶜ ∧
    closure (ball a 1) \ ball a 1 = ∅ ∧ closedBall a 1 \ ball a 1 = {a}ᶜ := by
  have half : ball a (1/2) = {a} := by
    ext x
    by_cases same : x = a
    · norm_num [same]
    norm_num [mem_ball, discrete x a same, same]
  have unit : ball a 1 = {a} := by
    ext x
    by_cases same : x = a
    · simp [same]
    simp [mem_ball, discrete x a same, same]
  have full : closedBall a 1 = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases same : x = a
    · simp [same]
    simp [mem_closedBall, discrete x a same]
  rw [unit, full, isClosed_singleton.closure_eq]
  refine ⟨half, rfl, rfl, rfl, ?_, ?_, ?_, Set.sdiff_self, by ext; simp⟩
  · apply eq_univ_of_forall
    intro x
    by_cases same : x = a
    · norm_num [same]
    norm_num [mem_ball, discrete x a same]
  · ext x
    by_cases same : x = a
    · norm_num [same]
    norm_num [discrete a x (Ne.symm same)]
  ext x
  by_cases same : x = a
  · simp [same]
  simp [discrete a x (Ne.symm same), same]

-- PDF 25:40–44. An open interval is a union of closed singletons.
theorem exercise_9_1_3_a :
    ∃ F : Ioo (0:ℝ) 1 → Set ℝ, (∀ i, IsClosed (F i)) ∧ ¬ IsClosed (⋃ i, F i) := by
  refine ⟨fun i => {i.val}, fun _ => isClosed_singleton, ?_⟩
  have union : (⋃ i : Ioo (0:ℝ) 1, {i.val}) = Ioo 0 1 := by
    ext x
    constructor
    · intro member
      obtain ⟨i, rfl⟩ := mem_iUnion.mp member
      exact i.property
    intro inside
    exact mem_iUnion.mpr ⟨⟨x, inside⟩, rfl⟩
  rw [union]
  intro closed
  have identity := closed.closure_eq
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at identity
  have member : (0:ℝ) ∈ Ioo 0 1 := identity ▸ (by norm_num : (0:ℝ) ∈ Icc 0 1)
  exact lt_irrefl _ member.1

theorem exercise_9_1_3_b :
    (0:ℝ) ∈ frontier ({0} : Set ℝ) ∧ ¬ AccPt (0:ℝ) (𝓟 ({0} : Set ℝ)) := by
  constructor
  · simp [frontier]
  intro accumulation
  have infinite := (definition_9_1_7 _ _).mp accumulation univ ⟨isOpen_univ, mem_univ _⟩
  exact infinite ((finite_singleton _).inter_of_left _)

theorem exercise_9_1_3_c :
    ∃ (E U : Set ℝ) (x : ℝ), x ∈ frontier E ∧ definition_9_1_5 x U ∧
      ¬ ((U ∩ interior E).Nonempty ∧ (U ∩ interior Eᶜ).Nonempty) := by
  exact ⟨{0}, univ, 0, exercise_9_1_3_b.1, ⟨isOpen_univ, mem_univ _⟩, by simp⟩

theorem exercise_9_1_3_d (E : Set X) : IsClosed (frontier E) := by
  rw [frontier_eq_closure_inter_closure]
  exact isClosed_closure.inter isClosed_closure

-- PDF 25:45–52. For part (b), use only half the available radius
-- before extending the two open sets into the ambient space.
theorem exercise_9_1_4_a {Y : Set X} (U V : Set Y) (opened : IsOpen U) (closed : IsClosed V) :
    (∃ G : Set X, IsOpen G ∧ U = Subtype.val ⁻¹' G) ∧
    (∃ F : Set X, IsClosed F ∧ V = Subtype.val ⁻¹' F) :=
  ⟨(p024_l18 _).mp opened, (p024_l22 _).mp closed⟩

private def expand {Y : Set X} (U : Set Y) :=
  {x : X | ∃ a : Y, ∃ r > 0, ball a r ⊆ U ∧ x ∈ ball (a : X) (r/2)}

private lemma expansion {Y : Set X} {U : Set Y} (opened : IsOpen U) :
    IsOpen (expand U) ∧ U = Subtype.val ⁻¹' expand U := by
  constructor
  · apply (definition_9_1_3 _).mpr
    rintro x ⟨a, r, positive, inside, member⟩
    obtain ⟨δ, forward, below⟩ :=
      (definition_9_1_3 _).mp (p022_l29 (a : X) (r/2)) x member
    exact ⟨δ, forward, fun _ near => ⟨a, r, positive, inside, below near⟩⟩
  ext x
  constructor
  · intro member
    obtain ⟨r, positive, inside⟩ := (definition_9_1_3 _).mp opened x member
    exact ⟨x, r, positive, inside, mem_ball_self (by positivity)⟩
  rintro ⟨a, r, positive, inside, near⟩
  exact inside (mem_ball.mpr ((mem_ball.mp near).trans (half_lt_self positive)))

theorem exercise_9_1_4_b {Y : Set X} {U V : Set Y} (first : IsOpen U) (second : IsOpen V)
    (separate : Disjoint U V) :
    ∃ G H : Set X, IsOpen G ∧ IsOpen H ∧ Disjoint G H ∧
      U = Subtype.val ⁻¹' G ∧ V = Subtype.val ⁻¹' H := by
  obtain ⟨openG, traceG⟩ := expansion first
  obtain ⟨openH, traceH⟩ := expansion second
  refine ⟨expand U, expand V, openG, openH, disjoint_left.mpr ?_, traceG, traceH⟩
  rintro x ⟨a, r, positive, inside, left⟩ ⟨b, s, forward, below, right⟩
  have near : dist a b < r/2 + s/2 := by
    change dist (a : X) (b : X) < _
    apply (dist_triangle _ x _).trans_lt
    rw [dist_comm _ x]
    exact add_lt_add (mem_ball.mp left) (mem_ball.mp right)
  rcases le_total r s with smaller | larger
  · exact disjoint_left.mp separate (inside (mem_ball_self positive))
      (below (mem_ball.mpr (by linarith)))
  exact disjoint_left.mp separate (inside (mem_ball.mpr (by rw [dist_comm]; linarith)))
    (below (mem_ball_self forward))

abbrev ConcaveMetricChange := @exercise_9_1_1_a
abbrev StrictlyBoundedMetric := @exercise_9_1_1_b
abbrev DiscreteBalls := @exercise_9_1_2
abbrev OpenIntervalBySingletons := @exercise_9_1_3_a
abbrev BoundaryWithoutAccumulation := @exercise_9_1_3_b
abbrev BoundaryWithoutInterior := @exercise_9_1_3_c
abbrev ClosedBoundary := @exercise_9_1_3_d
abbrev AmbientRepresentatives := @exercise_9_1_4_a
abbrev DisjointOpenExtensions := @exercise_9_1_4_b

end
end Zorich.MathematicalAnalysis2.Chapter09

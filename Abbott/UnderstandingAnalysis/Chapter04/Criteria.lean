import Abbott.UnderstandingAnalysis.Chapter04.Intermediate
import Abbott.UnderstandingAnalysis.Chapter04.Applications

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open scoped NNReal
variable {A : Set ℝ} {f : ℝ → ℝ} {x L : ℝ}

theorem theorem_P122L018 (p : Polynomial ℝ) : Continuous (fun x => p.eval x) ∧ Continuous Real.sin ∧ Continuous Real.cos :=
  ⟨p.continuous,Real.continuous_sin,Real.continuous_cos⟩
abbrev FamiliarContinuousFunctions := @theorem_P122L018

theorem theorem_P123L013 : ContinuousWithinAt f A x ↔ Tendsto f (𝓝[A \ {x}] x) (𝓝 (f x)) := theorem_4_3_2_iv
abbrev ContinuityThroughLimits := @theorem_P123L013

theorem theorem_P126L055 : x ∈ derivedSet A ↔ ∃ u : ℕ → ℝ, (∀ n, u n ∈ A ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) :=
  Chapter03.theorem_3_2_5 _ _
abbrev AccumulationSequences := @theorem_P126L055

theorem theorem_P128L013 : Tendsto (fun x : ℝ => 3*x+1) (𝓝[≠] 2) (𝓝 7) := by
  refine tendsto_nhdsWithin_nhds.mpr fun ε he => ⟨ε/3,by positivity,fun x _ h => ?_⟩
  rw [Real.dist_eq] at h ⊢; exact example_4_2_2_i h
abbrev LinearLimit := @theorem_P128L013

theorem theorem_P128L024 : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 2) (𝓝 4) := by
  refine tendsto_nhdsWithin_nhds.mpr fun ε he => ⟨min 1 (ε/5),by positivity,fun x _ h => ?_⟩
  rw [Real.dist_eq] at h ⊢; exact example_4_2_2_ii h
abbrev SquareLimit := @theorem_P128L024

theorem theorem_P129L018 : Tendsto f (𝓝[A] x) (𝓝 L) ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ A) →
    Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 L) := by
  constructor
  · exact fun h _ hu ht => h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩)
  intro h
  refine theorem_4_2_3.mpr fun u hu => ?_
  obtain ⟨ht,he⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  rw [← tendsto_add_atTop_iff_nat N]
  exact h (fun n => u (n+N)) (fun n => hN _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat N).mpr ht)
abbrev SequentialWithin := @theorem_P129L018

theorem theorem_P131L025 {ε : ℝ} (he : 0 < ε) : IsDiscrete {x | ε ≤ thomae x} := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨δ,hd,ht⟩ := Metric.mem_nhdsWithin_iff.mp
    ((exercise_4_2_3_c x).eventually (gt_mem_nhds he))
  refine ⟨ball x δ,isOpen_ball,eq_singleton_iff_unique_mem.mpr ⟨⟨mem_ball_self hd,hx⟩,?_⟩⟩
  intro y hy
  by_contra h
  exact (show ε ≤ thomae y from hy.2).not_gt (ht ⟨hy.1,h⟩)
abbrev IsolatedThomaePeaks := @theorem_P131L025

theorem definition_P132L036 : Tendsto f (𝓝[≠] x) atTop ↔ ∀ M : ℝ, 0 < M → ∃ δ > 0,
    ∀ y : ℝ, 0 < |y-x| → |y-x| < δ → M < f y := by
  constructor
  · intro h M _
    obtain ⟨d,hd,ht⟩ := Metric.mem_nhdsWithin_iff.mp (h.eventually (eventually_gt_atTop M))
    exact ⟨d,hd,fun y hy hδ => ht ⟨by rwa [mem_ball,Real.dist_eq],
      show y ≠ x from sub_ne_zero.mp (abs_pos.mp hy)⟩⟩
  intro h
  refine Filter.tendsto_atTop.mpr fun M => ?_
  obtain ⟨d,hd,ht⟩ := h (max M 1) (by positivity)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨d,hd,fun y hy => ?_⟩
  exact (le_max_left _ _).trans (ht y (abs_pos.mpr (sub_ne_zero.mpr hy.2))
    (by rw [← Real.dist_eq]; exact hy.1)).le
abbrev InfiniteLimitCriterion := @definition_P132L036

theorem definition_P132L039 : Tendsto f atTop (𝓝 L) ↔ ∀ ε > 0, ∃ N, ∀ y > N, |f y-L| < ε := by
  simp only [← Real.dist_eq]; exact Metric.tendsto_atTop'
abbrev LimitAtInfinity := @definition_P132L039

theorem definition_P133L039 : ContinuousOn f A ↔ ∀ x ∈ A, ContinuousWithinAt f A x := Iff.rfl
abbrev ContinuousOnDomain := @definition_P133L039

theorem theorem_P135L014 (k : ℝ) : Continuous (id : ℝ → ℝ) ∧ Continuous (fun _ : ℝ => k) :=
  ⟨continuous_id,continuous_const⟩
abbrev IdentityAndConstants := @theorem_P135L014

theorem theorem_P139L028 {c : ℝ≥0} : ContractingWith c f ↔ c < 1 ∧ ∀ x y, |f x-f y| ≤ c*|x-y| := by
  simp only [ContractingWith,lipschitzWith_iff_dist_le_mul,Real.dist_eq]
abbrev ContractingCriterion := @theorem_P139L028

theorem theorem_P139L045 (h : ∀ x y, f (x+y) = f x+f y) : ∃ g : ℝ →+ ℝ, ⇑g = f := by
  exact ⟨⟨⟨f,by simpa using (h 0 0).symm⟩,h⟩,rfl⟩
abbrev AdditiveRepresentation := @theorem_P139L045

theorem theorem_P144L010 {x y ε : ℝ} (hx : x ∈ Icc (-10) 10) (hy : y ∈ Icc (-10) 10)
    (h : |x-y| < ε/20) : |x^2-y^2| < ε := by
  have hb : |x+y| ≤ 20 := by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt (by linarith)
abbrev SquareOnTen := @theorem_P144L010

theorem definition_P146L006 {M : ℝ≥0} : LipschitzOnWith M f A ↔
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |(f x-f y)/(x-y)| ≤ M := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.dist_eq,abs_div]
  constructor
  · exact fun h x hx y hy ne => (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mpr (h x hx y hy)
  intro xh x hx y hy
  by_cases ne : x = y
  · simp [ne]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp (xh x hx y hy ne)
abbrev LipschitzSlopes := @definition_P146L006

theorem theorem_P151L037 {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ContinuousOn (Function.invFunOn f (Icc a b)) (f '' Icc a b) :=
  exercise_4_5_8 hf hi.leftInvOn_invFunOn
abbrev InverseOnRange := @theorem_P151L037

end Abbott.UnderstandingAnalysis.Chapter04

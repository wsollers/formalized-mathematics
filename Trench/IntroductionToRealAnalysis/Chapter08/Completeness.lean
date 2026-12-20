import Trench.IntroductionToRealAnalysis.Chapter08.Neighborhoods
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Metric Topology Filter
variable {X : Type*} [MetricSpace X] {u : ℕ → X} {x y : X}

def p536_l38 (v u : ℕ → X) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧ v = u ∘ φ
abbrev Subsequence := @p536_l38
abbrev definition_8_1_14 := @tendsto_iff_dist_tendsto_zero
abbrev ConvergenceByDistance := @definition_8_1_14
abbrev theorem_8_1_15_a := @tendsto_nhds_unique
abbrev UniqueLimit := @theorem_8_1_15_a

theorem theorem_8_1_15_b {v : ℕ → X} (h : Tendsto u atTop (𝓝 x)) (s : Subsequence v u) :
    Tendsto v atTop (𝓝 x) := by
  obtain ⟨φ,hφ,rfl⟩ := s
  exact h.comp hφ.tendsto_atTop
abbrev SubsequenceLimit := @theorem_8_1_15_b

theorem definition_8_1_16 :
    CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ i > N, ∀ j > N, dist (u i) (u j) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε e
    obtain ⟨N,k⟩ := h ε e
    exact ⟨N,fun i hi j hj => k i hi.le j hj.le⟩
  intro h ε e
  obtain ⟨N,k⟩ := h ε e
  exact ⟨N+1,fun i hi j hj => k i hi j hj⟩
abbrev CauchyTailCriterion := @definition_8_1_16

theorem p537_l14 {V : Type*} [NormedAddCommGroup V] (v : ℕ → V) (a : V) :
    (Tendsto v atTop (𝓝 a) ↔ Tendsto (fun i => ‖v i - a‖) atTop (𝓝 0)) ∧
    (CauchySeq v ↔ ∀ ε > 0, ∃ N, ∀ i > N, ∀ j > N, ‖v i-v j‖ < ε) := by
  simp only [tendsto_iff_dist_tendsto_zero (f := v) (a := a),definition_8_1_16,dist_eq_norm, and_self]
abbrev NormTestsForSequences := @p537_l14

theorem theorem_8_1_17 (h : Tendsto u atTop (𝓝 x)) : CauchySeq u := h.cauchySeq
abbrev ConvergentIsCauchy := @theorem_8_1_17
theorem definition_8_1_18 : CompleteSpace X ↔
    ∀ v : ℕ → X, CauchySeq v → ∃ a, Tendsto v atTop (𝓝 a) :=
  ⟨fun _ _ h => cauchySeq_tendsto_of_complete h,Metric.complete_of_cauchySeq_tendsto⟩
abbrev SequentialCompleteness := @definition_8_1_18
theorem example_8_1_6 : CompleteSpace ℝ := inferInstance
abbrev RealMetricCompleteness := example_8_1_6

theorem exercise_8_1_22_a {v : ℕ → X} (a : Tendsto u atTop (𝓝 x))
    (b : Tendsto v atTop (𝓝 y)) : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist x y)) :=
  a.dist b
abbrev LimitOfDistances := @exercise_8_1_22_a
theorem exercise_8_1_22_b (a : Tendsto u atTop (𝓝 x)) (y : X) :
    Tendsto (fun n => dist (u n) y) atTop (𝓝 (dist x y)) :=
  exercise_8_1_22_a a tendsto_const_nhds
abbrev DistanceToFixedPoint := @exercise_8_1_22_b
abbrev exercise_8_1_23 := @CauchySeq.norm_bddAbove
abbrev BoundedCauchyNorms := @exercise_8_1_23

lemma maxNorm {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] (f : C(K,ℝ)) :
    IsGreatest (range (fun x => |f x|)) ‖f‖ := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  simp only [← Real.norm_eq_abs]
  refine ⟨⟨a,le_antisymm (f.norm_coe_le_norm a) ?_⟩,?_⟩
  · exact (f.norm_le_of_nonempty).mpr fun x => ha (mem_univ x)
  rintro _ ⟨x,rfl⟩
  exact f.norm_coe_le_norm x

theorem example_8_1_7 {a b : ℝ} (h : a ≤ b) (f g : C(Icc a b,ℝ)) :
    NormLaws (fun v : C(Icc a b,ℝ) => ‖v‖) ∧ IsGreatest (range fun x => |f x|) ‖f‖ ∧
    IsGreatest (range fun x => |f x-g x|) (dist f g) := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,h⟩⟩
  rw [dist_eq_norm]
  exact ⟨normLaws,maxNorm f,maxNorm (f-g)⟩
abbrev IntervalUniformNorm := @example_8_1_7
theorem p539_l60 {a b : ℝ} (v : ℕ → C(Icc a b,ℝ)) (h : CauchySeq v) :
    ∃ f : C(Icc a b,ℝ), TendstoUniformly (fun n t => v n t) f atTop := by
  obtain ⟨f,k⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨f,ContinuousMap.tendsto_iff_tendstoUniformly.mp k⟩
abbrev ContinuousUniformLimitOfCauchy := @p539_l60

abbrev p540_l04 (s : ℕ → Set X) := Antitone s
abbrev NestedFamily := @p540_l04

def Shrinks (s : ℕ → Set X) :=
  ∀ ε > 0, ∃ n, ∀ x ∈ s n, ∀ y ∈ s n, dist x y < ε

theorem p540_l13 {s : ℕ → Set X} (d : Shrinks s) (x : X) (hx : x ∈ ⋂ n, s n) :
    (⋂ n, s n) = {x} := by
  refine Set.Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr hx)
  by_contra ne
  obtain ⟨n,k⟩ := d _ (dist_pos.mpr (show y ≠ x from ne))
  exact (lt_irrefl _ (k y (mem_iInter.mp hy n) x (mem_iInter.mp hx n)))
abbrev SingletonShrinkingIntersection := @p540_l13

theorem theorem_8_1_19 : CompleteSpace X ↔
    ∀ s : ℕ → Set X, Antitone s → (∀ n, (s n).Nonempty) → (∀ n, IsClosed (s n)) →
      Shrinks s → (⋂ n, s n).Nonempty := by
  constructor
  · intro _ s nest ne cl d
    choose v hv using ne
    have k : CauchySeq v := by
      apply Metric.cauchySeq_iff.mpr
      intro ε e
      obtain ⟨n,q⟩ := d ε e
      exact ⟨n,fun i hi j hj => q _ (nest hi (hv i)) _ (nest hj (hv j))⟩
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete k
    exact ⟨a,mem_iInter.mpr fun n => (cl n).mem_of_tendsto ha
      ((eventually_ge_atTop n).mono fun i hi => nest hi (hv i))⟩
  intro H
  apply Metric.complete_of_cauchySeq_tendsto
  intro v hv
  let s (n : ℕ) := closure (v '' Ici n)
  have m (n i : ℕ) (h : n ≤ i) : v i ∈ s n := subset_closure ⟨i,h,rfl⟩
  have d : Shrinks s := by
    intro ε e
    obtain ⟨n,k⟩ := Metric.cauchySeq_iff.mp hv (ε/2) (half_pos e)
    refine ⟨n,fun x hx y hy => ?_⟩
    have t : s n ⊆ closedBall y (ε/2) := by
      apply closure_minimal _ isClosed_closedBall
      rintro _ ⟨i,hi,rfl⟩
      have l : s n ⊆ closedBall (v i) (ε/2) := by
        apply closure_minimal _ isClosed_closedBall
        rintro _ ⟨j,hj,rfl⟩
        exact (k j hj i hi).le
      exact mem_closedBall.mpr (by rw [dist_comm]; exact mem_closedBall.mp (l hy))
    exact (mem_closedBall.mp (t hx)).trans_lt (half_lt_self e)
  obtain ⟨a,ha⟩ := H s (fun _ _ h => closure_mono (image_mono (Ici_subset_Ici.mpr h)))
    (fun n => ⟨_,m n n le_rfl⟩) (fun _ => isClosed_closure) d
  refine ⟨a,Metric.tendsto_atTop.mpr ?_⟩
  intro ε e
  obtain ⟨n,k⟩ := d ε e
  exact ⟨n,fun i hi => k _ (m n i hi) _ (mem_iInter.mp ha n)⟩
abbrev NestedSetPrinciple := @theorem_8_1_19

theorem p540_l11_counterexample (a : X) : ¬ dist a a < diam ({a} : Set X) := by simp
abbrev DiameterCanBeAttained := @p540_l11_counterexample
abbrev p540_l11_corrected := @Metric.dist_le_diam_of_mem
abbrev WeakDiameterBound := @p540_l11_corrected

theorem p540_l12_counterexample (a : X) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) ∧
    a ∉ derivedSet ({a} : Set X) := by
  refine ⟨tendsto_const_nhds,fun h => ?_⟩
  obtain ⟨y,hy,ne⟩ := accPt_iff_nhds.mp h univ univ_mem
  exact ne hy.2
abbrev ConstantChoiceNotAccumulation := @p540_l12_counterexample

theorem p540_l31_counterexample :
    ∃ (v : ℕ → ℝ) (a : ℝ) (j : ℕ → ℕ), CauchySeq v ∧ StrictMono j ∧
      (∀ k i, j k ≤ i → dist (v i) (v (j k)) < (1/2:ℝ)^(k+1)) ∧
      a ∈ ⋂ k, closedBall (v (j k)) ((1/2:ℝ)^k) ∧ j 0 ≤ 1 ∧ ¬ dist (v 1) a < 1/2 := by
  let v (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 1/3 else -1/3
  have tail (i : ℕ) (h : 2 ≤ i) : v i = -1/3 := by
    simp [v,show i ≠ 0 by omega,show i ≠ 1 by omega]
  have t : Tendsto v atTop (𝓝 (-1/3)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun i h => (tail i h).symm)
  refine ⟨v,-1/3,fun k => 2*k,t.cauchySeq,fun _ _ h => by dsimp only; omega,?_,?_,by decide,?_⟩
  · rintro (_|k) i h
    · simp only [Nat.mul_zero]; unfold v; split_ifs <;> norm_num [Real.dist_eq] at *
    dsimp only at h ⊢
    rw [tail i (by omega),tail _ (by omega),dist_self]
    positivity
  · apply mem_iInter.mpr
    rintro (_|k)
    · norm_num [v,mem_closedBall,Real.dist_eq]
    dsimp only
    rw [tail _ (by omega)]
    exact mem_closedBall_self (by positivity)
  norm_num [v,Real.dist_eq]
abbrev FirstRadiusDoesNotHalve := p540_l31_counterexample
theorem p540_l31_corrected {a b c : X} {r : ℝ} (h : dist a b < r) (k : c ∈ closedBall b (2*r)) :
    dist a c < 3*r := by linarith [dist_triangle a b c,dist_comm b c,mem_closedBall.mp k]
abbrev ThreeRadiusTailBound := @p540_l31_corrected

end Trench.IntroductionToRealAnalysis.Chapter08

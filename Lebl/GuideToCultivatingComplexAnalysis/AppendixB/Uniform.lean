import Lebl.BasicAnalysis1.Chapter06.Interchange
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis1.Chapter06 Set Filter
open scoped BoundedContinuousFunction
open scoped Topology ENNReal

variable {X : Type*} {S : Set X} {F G : ℕ → X → ℝ} {f g : X → ℝ}

abbrev definition_B_1_1 := @definition_6_1_1
abbrev PointwiseLimit := @definition_B_1_1
abbrev p266_l18 := @p227_l22
abbrev RestrictPointwiseLimit := @p266_l18
abbrev p266_l19 := @p227_l20
abbrev PointwiseUniqueness := @p266_l19

abbrev definition_B_1_2 := @definition_6_1_6
abbrev UniformLimit := @definition_B_1_2
abbrev p267_l07 := @p230_l05
abbrev UniformStrip := @p267_l07
abbrev p267_l09 := @p229_l35
abbrev OneIndexForAllInputs := @p267_l09
abbrev p267_l11 := @proposition_6_1_7
abbrev UniformGivesPointwise := @p267_l11

def endSpike (x : ℝ) : ℝ := if x = 1 then 1 else 0

theorem exercise_B_1_1_a :
    (∀ n : ℕ, Continuous (fun x : ℝ => x^(n+1))) ∧
    PW (fun n x => x^(n+1)) endSpike (Icc 0 1) ∧
    ¬ContinuousWithinAt endSpike (Icc 0 1) 1 := by
  refine ⟨fun n => by fun_prop, ?_, ?_⟩
  · intro x hx
    rcases hx.2.eq_or_lt with h|h
    · subst x; simp [endSpike, Lebl.BasicAnalysis1.Chapter02.Lim]
    rw [endSpike, if_neg h.ne]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h).comp (tendsto_add_atTop_nat 1)
  intro h
  have w : ContinuousWithinAt (fun x : ℝ => 1-x) (Icc 0 1) 0 := by fun_prop
  have k : ContinuousWithinAt endSpike (Icc 0 1) (1-0) := by simpa using h
  have j := k.comp w (show MapsTo (fun x : ℝ => 1-x) (Icc 0 1) (Icc 0 1) from
    fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩)
  apply pinJump
  simpa [Function.comp_def, endSpike, pin] using! j
abbrev PowerLimitHasEndpointJump := exercise_B_1_1_a

theorem exercise_B_1_1_b :
    PW (fun n x => x^(n+1)) endSpike (Icc 0 1) ∧
    ¬UC (fun n x => x^(n+1)) endSpike (Icc 0 1) := by
  obtain ⟨c,h,d⟩ := exercise_B_1_1_a
  exact ⟨h,fun k => d (theorem_6_2_2 (fun n => (c n).continuousOn) k 1
    (right_mem_Icc.mpr zero_le_one))⟩
abbrev PowersNotUniform := exercise_B_1_1_b

abbrev exercise_B_1_2 := @exercise_6_1_3
abbrev RestrictUniformLimit := @exercise_B_1_2

theorem exercise_B_1_3_a (u : PW F f S) (v : PW G g S) (a b : ℝ) :
    PW (fun n x => a*F n x + b*G n x) (fun x => a*f x + b*g x) S :=
  fun x hx => ((u x hx).const_mul a).add ((v x hx).const_mul b)
abbrev PointwiseLinearCombinations := @exercise_B_1_3_a

private theorem scaled (u : UC F f S) (a : ℝ) :
    UC (fun n x => a*F n x) (fun x => a*f x) S := by
  refine p229_l35.mpr fun ε hε => ?_
  have p : 0 < |a|+1 := by positivity
  obtain ⟨N,t⟩ := p229_l35.mp u _ (div_pos hε p)
  refine ⟨N,fun n hn x hx => ?_⟩
  rw [← mul_sub, abs_mul, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)) ((lt_div_iff₀ p).mp (t n hn x hx))

theorem exercise_B_1_3_b (u : UC F f S) (v : UC G g S) (a b : ℝ) :
    UC (fun n x => a*F n x + b*G n x) (fun x => a*f x + b*g x) S :=
  exercise_6_1_5 (scaled u a) (scaled v b)
abbrev UniformLinearCombinations := @exercise_B_1_3_b

abbrev exercise_B_1_4 := exercise_6_1_6
abbrev ProductOfUniformLimitsCanFail := exercise_B_1_4
abbrev exercise_B_1_5 := @exercise_6_1_7
abbrev VanishingFunctionEnvelope := @exercise_B_1_5
abbrev exercise_B_1_6 := @exercise_6_1_8
abbrev UniformSqueeze := @exercise_B_1_6
abbrev exercise_B_1_7 := @exercise_6_1_12
abbrev TailTermsBounded := @exercise_B_1_7

def definition_B_1_3 (f : X → ℝ) : ℝ≥0∞ := ⨆ x, ENNReal.ofReal |f x|
abbrev ExtendedUniformNorm := @definition_B_1_3

theorem p268_l11 : definition_B_1_3 f = ∞ ↔ ¬Bound univ f := by
  constructor
  · rintro h ⟨M,k⟩
    have b : definition_B_1_3 f ≤ ENNReal.ofReal M :=
      iSup_le fun x => ENNReal.ofReal_le_ofReal (k x (mem_univ _))
    exact ENNReal.ofReal_ne_top (top_unique (h ▸ b))
  intro h
  by_contra e
  exact h ⟨_,fun x _ => (ENNReal.ofReal_le_iff_le_toReal e).mp
    (le_iSup (fun y => ENNReal.ofReal |f y|) x)⟩
abbrev InfiniteExactlyWhenUnbounded := @p268_l11

theorem proposition_B_1_4 : UC F f univ ↔
    Tendsto (fun n => definition_B_1_3 (fun x => F n x-f x)) atTop (𝓝 0) := by
  constructor
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
    by_cases t : ε = ∞
    · subst ε; exact Eventually.of_forall fun _ => le_top
    obtain ⟨N,w⟩ := p229_l35.mp h _ (ENNReal.toReal_pos he.ne' t)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact iSup_le fun x => (ENNReal.ofReal_le_iff_le_toReal t).mpr (w n hn x (mem_univ _)).le
  intro h
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,w⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))
  exact ⟨N,fun n hn x _ => (ENNReal.ofReal_lt_ofReal_iff he).mp
    ((le_iSup (fun y => ENNReal.ofReal |F n y-f y|) x).trans_lt (w n hn))⟩
abbrev UniformIffExtendedErrorVanishes := @proposition_B_1_4
abbrev exercise_B_1_8 := @proposition_B_1_4
abbrev ProveExtendedNormTest := @exercise_B_1_8

def p268_l20 (F : ℕ → X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    definition_B_1_3 (fun x => F m x-F n x) < ENNReal.ofReal ε
abbrev ExtendedUniformCauchy := @p268_l20

theorem p268_l24 (h : p268_l20 F) : ∃ f, UC F f univ := by
  have control (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, |F m x-F n x| < ε := by
    obtain ⟨N,b⟩ := h ε he
    refine ⟨N,fun m hm n hn x => (ENNReal.ofReal_lt_ofReal_iff he).mp ?_⟩
    exact (le_iSup (fun y => ENNReal.ofReal |F m y-F n y|) x).trans_lt (b m hm n hn)
  have c (x : X) : CauchySeq (fun n => F n x) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,b⟩ := control ε he
    exact ⟨N,fun m hm n hn => by simpa only [Real.dist_eq] using b m hm n hn x⟩
  choose f t using fun x => cauchySeq_tendsto_of_complete (c x)
  refine ⟨f,p229_l35.mpr fun ε he => ?_⟩
  obtain ⟨N,b⟩ := control _ (half_pos he)
  refine ⟨N,fun m hm x _ => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply le_of_tendsto (tendsto_const_nhds.sub (t x)).abs
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (b m hm n hn x).le
abbrev UniformlyCauchyMapsConverge := @p268_l24

theorem proposition_B_1_5 (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    (∀ h : A → ℝ, Bound univ h → ∃ u : A →ᵇ ℝ, (u : A → ℝ) = h) ∧
    (∀ u v : A →ᵇ ℝ, edist u v = definition_B_1_3 (fun x => u x-v x)) ∧
    CompleteSpace (A →ᵇ ℝ) ∧
    ∀ U : ℕ → A → ℝ, (∀ n, Bound univ (U n)) → p268_l20 U →
      ∃ h, Bound univ h ∧ UC U h univ := by
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · rintro h ⟨M,t⟩
    refine ⟨BoundedContinuousFunction.mkOfDiscrete h (M+M) ?_, rfl⟩
    intro x y
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (t x (mem_univ _)) (t y (mem_univ _)))
  · intro u v
    rw [BoundedContinuousFunction.edist_eq_iSup]
    simp only [edist_dist, Real.dist_eq, definition_B_1_3]
  intro U b k
  obtain ⟨h,t⟩ := p268_l24 k
  exact ⟨h,limitBound b t,t⟩
abbrev BoundedMapMetricAndCompleteness := @proposition_B_1_5
abbrev exercise_B_1_9 := @proposition_B_1_5
abbrev ProveBoundedMapCompleteness := @exercise_B_1_9

theorem theorem_B_1_7 [MetricSpace X] (c : ∀ n, Continuous (F n)) (h : UC F f univ) :
    Continuous f :=
  continuousOn_univ.mp (h.continuousOn (Eventually.of_forall fun n => (c n).continuousOn).frequently)
abbrev UniformLimitContinuousOnMetricSpace := @theorem_B_1_7

abbrev p269_l58 (A : Type*) [TopologicalSpace A] := A →ᵇ ℝ
abbrev BoundedContinuousMaps := @p269_l58

theorem corollary_B_1_8 (A : Type*) [MetricSpace A] :
    (∀ u v : A →ᵇ ℝ, edist u v = definition_B_1_3 (fun x => u x-v x)) ∧
    CompleteSpace (A →ᵇ ℝ) ∧
    ∀ [CompactSpace A], (∀ u : C(A, ℝ), Bound univ u) ∧
      (∀ u v : C(A, ℝ), edist u v = definition_B_1_3 (fun x => u x-v x)) ∧ CompleteSpace C(A, ℝ) := by
  refine ⟨fun u v => ?_, inferInstance, ?_⟩
  · rw [BoundedContinuousFunction.edist_eq_iSup]
    simp only [edist_dist, Real.dist_eq, definition_B_1_3]
  intro _
  refine ⟨fun u => ⟨‖u‖, fun x _ => ?_⟩, fun u v => ?_, inferInstance⟩
  · simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
  rw [ContinuousMap.edist_eq_iSup]
  simp only [edist_dist, Real.dist_eq, definition_B_1_3]
abbrev CompleteContinuousMapSpaces := @corollary_B_1_8
abbrev exercise_B_1_10 := @corollary_B_1_8
abbrev ProveBothContinuousCompletenessClaims := @exercise_B_1_10

def definition_B_1_9 [TopologicalSpace X] (F : ℕ → X → ℝ) (f : X → ℝ) (S : Set X) :=
  ∀ K, K ⊆ S → IsCompact K → UC F f K
abbrev UniformOnCompactSubsets := @definition_B_1_9

theorem corollary_B_1_10 [MetricSpace X] [LocallyCompactSpace X] (o : IsOpen S)
    (c : ∀ n, ContinuousOn (F n) S) (t : definition_B_1_9 F f S) : ContinuousOn f S := by
  have l : TendstoLocallyUniformlyOn F f atTop S :=
    ((tendstoLocallyUniformlyOn_TFAE F f atTop o).out 1 0).mp t
  exact l.continuousOn (Eventually.of_forall c).frequently
abbrev CompactLimitContinuous := @corollary_B_1_10

theorem exercise_B_1_11 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (o : IsOpen U)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ∀ k, ContinuousOn (u k) U) (t : definition_B_1_9 u v U) : ContinuousOn v U :=
  corollary_B_1_10 o c t
abbrev CompactLimitOnEuclideanOpenSet := @exercise_B_1_11

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB

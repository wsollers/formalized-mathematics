import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.CompactIntersections
import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.SpecificLimits.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

theorem helper_derived_set_eq {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_26_derived E = derivedSet E := by
  ext p; exact helper_limit_point_iff E p
abbrev SourceDerivedSetAgreesWithMathlib := @helper_derived_set_eq

theorem helper_convergent_range_derived {X : Type*} [MetricSpace X] (f : ℕ → X) (p : X)
    (hf : Tendsto f atTop (𝓝 p)) (hne : ∀ n, f n ≠ p) :
    definition_2_26_derived (Set.range f) = {p} := by
  ext q
  change definition_2_18b (Set.range f) q ↔ q = p
  constructor
  · intro hq
    by_contra hqp
    have hd : 0 < dist q p := dist_pos.mpr hqp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hf (Metric.ball_mem_nhds p (by linarith : 0 < dist q p/3)))
    have hfin : (Metric.ball q (dist q p/3) ∩ Set.range f).Finite := by
      apply (Set.toFinite (↑(Finset.range N) : Set ℕ)).image f |>.subset
      rintro z ⟨hz,n,rfl⟩
      refine ⟨n,?_,rfl⟩
      simp only [Finset.mem_coe,Finset.mem_range]
      by_contra hn
      have hb := hN n (Nat.le_of_not_gt hn)
      have h1 : dist q (f n) < dist q p/3 := by simpa [Metric.mem_ball,dist_comm] using hz
      have h2 : dist (f n) p < dist q p/3 := hb
      linarith [dist_triangle q (f n) p]
    exact (theorem_2_20 (Set.range f) q hq (dist q p/3) (by linarith)) hfin
  · intro hqp
    subst q
    intro r hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hf (Metric.ball_mem_nhds p hr))
    exact ⟨f N,Set.mem_range_self N,hne N,by simpa [dist_comm] using hN N le_rfl⟩
abbrev ConvergentSequenceAvoidingItsLimitHasExactlyThatLimitPoint := @helper_convergent_range_derived

theorem helper_convergent_range_infinite {X : Type*} [MetricSpace X] (f : ℕ → X) (p : X)
    (hf : Tendsto f atTop (𝓝 p)) (hne : ∀ n, f n ≠ p) : (Set.range f).Infinite := by
  have hp : p ∈ definition_2_26_derived (Set.range f) := by
    rw [helper_convergent_range_derived f p hf hne]; exact Set.mem_singleton p
  exact Set.Infinite.of_accPt ((helper_limit_point_iff _ _).mp hp)
abbrev SequenceAvoidingItsLimitHasInfiniteRange := @helper_convergent_range_infinite

theorem helper_translated_reciprocal_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ => a+1/((n:ℝ)+1)) atTop (𝓝 a) := by
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
abbrev TranslatedReciprocalsConvergeToTranslation := @helper_translated_reciprocal_tendsto

theorem helper_translated_reciprocal_derived (a : ℝ) :
    definition_2_26_derived (Set.range (fun n : ℕ => a+1/((n:ℝ)+1))) = {a} := by
  apply helper_convergent_range_derived _ a (helper_translated_reciprocal_tendsto a)
  intro n
  have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  linarith
abbrev TranslatedReciprocalsHaveExactlyOneLimitPoint := @helper_translated_reciprocal_derived

theorem unbounded_sequence_no_limit_point {k : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin k))
    (hf : ∀ n : ℕ, (n:ℝ) < ‖f n‖) :
    (Set.range f).Infinite ∧ definition_2_26_derived (Set.range f) = ∅ := by
  constructor
  · intro hfin
    obtain ⟨M,hM⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨n,hn⟩ := exists_nat_gt M
    have hb := hM (f n) (Set.mem_range_self n)
    linarith [hf n]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨N,hN⟩ := exists_nat_gt (‖p‖+1)
    have hfin : (Metric.ball p 1 ∩ Set.range f).Finite := by
      apply (Set.toFinite (↑(Finset.range N) : Set ℕ)).image f |>.subset
      rintro x ⟨hx,n,rfl⟩
      refine ⟨n,?_,rfl⟩
      simp only [Finset.mem_coe,Finset.mem_range]
      have hd : ‖f n-p‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
      have hb := norm_le_norm_sub_add (f n) p
      have hn : (n:ℝ) < N := by linarith [hf n]
      exact_mod_cast hn
    exact (theorem_2_20 (Set.range f) p hp 1 (by norm_num)) hfin
abbrev UnboundedNormSequenceHasNoLimitPoint := @unbounded_sequence_no_limit_point

theorem approximating_sequence_unique_limit {X : Type*} [MetricSpace X] (E : Set X) (p : X)
    (hp : definition_2_18b E p) (hpE : p ∉ E) :
    ∃ f : ℕ → X, (∀ n, f n ∈ E ∧ dist (f n) p < 1/((n:ℝ)+1)) ∧
      (Set.range f).Infinite ∧ definition_2_26_derived (Set.range f) = {p} := by
  have hx (n : ℕ) : ∃ q ∈ E, q ≠ p ∧ dist q p < 1/((n:ℝ)+1) := by
    obtain ⟨q,hq,hne,hd⟩ := hp (1/((n:ℝ)+1)) (by positivity)
    exact ⟨q,hq,hne,by simpa [dist_comm] using hd⟩
  choose f hf hne hd using hx
  have ht : Tendsto f atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    exact ⟨N,fun n hn => (hd n).trans (hN n hn)⟩
  refine ⟨f,fun n => ⟨hf n,hd n⟩,helper_convergent_range_infinite f p ht ?_,
    helper_convergent_range_derived f p ht hne⟩
  intro n he; exact hpE (he ▸ hf n)
abbrev ApproximatingSequenceHasExactlyTheExcludedLimitPoint := @approximating_sequence_unique_limit

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

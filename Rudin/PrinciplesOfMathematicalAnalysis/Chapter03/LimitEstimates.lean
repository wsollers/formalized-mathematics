import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.CauchySequences
import Mathlib.Data.Fintype.Pigeonhole

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

theorem product_errors_tend_to_zero (s t : ℕ → ℂ) (a b : ℂ)
    (hs : definition_3_1 s a) (ht : definition_3_1 t b) :
    definition_3_1 (fun n => (s n-a)*(t n-b)) 0 := by
  apply (helper_limit_iff _ _).mpr
  simpa using (((helper_limit_iff _ _).mp hs).sub (tendsto_const_nhds (x := a))).mul
    (((helper_limit_iff _ _).mp ht).sub (tendsto_const_nhds (x := b)))
abbrev ProductOfVanishingErrorsTendsToZero := @product_errors_tend_to_zero

theorem inverse_eventual_bound (s : ℕ → ℂ) (a : ℂ) (hs : definition_3_1 s a) (ha : a ≠ 0) :
    ∀ᶠ n in atTop, ‖a‖/2 < ‖s n‖ ∧ ‖(s n)⁻¹-a⁻¹‖ ≤ 2*‖s n-a‖/‖a‖^2 := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨N,hN⟩ := hs (‖a‖/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hdist := hN n hn
  rw [dist_eq_norm] at hdist
  have hnorm := norm_sub_norm_le a (s n)
  rw [norm_sub_rev] at hnorm
  have hlo : ‖a‖/2 < ‖s n‖ := by linarith
  have hsn : s n ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hlo)
  refine ⟨hlo,?_⟩
  have hid : (s n)⁻¹-a⁻¹ = (a-s n)/(s n*a) := by field_simp
  rw [hid,norm_div,norm_mul,norm_sub_rev]
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hsn) ha0) (sq_pos_of_pos ha0)).mpr
  have hmul := mul_le_mul_of_nonneg_right (show ‖a‖ ≤ 2*‖s n‖ by linarith) (norm_nonneg a)
  calc
    ‖s n-a‖*‖a‖^2 ≤ ‖s n-a‖*(2*‖s n‖*‖a‖) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hmul]) (norm_nonneg _)
    _ = 2*‖s n-a‖*(‖s n‖*‖a‖) := by ring
abbrev NonzeroLimitBoundsReciprocalErrors := @inverse_eventual_bound

theorem coordinate_norm_estimates {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    (∀ i, |x i| ≤ ‖x‖) ∧
    (0 < k → ∀ ε > 0, (∀ i, |x i| < ε/Real.sqrt k) → ‖x‖ < ε) := by
  refine ⟨fun i => by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i,?_⟩
  intro hk ε hε h
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hsqrt : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsum : ∑ i : Fin k, (x i)^2 < ∑ _i : Fin k, (ε/Real.sqrt k)^2 := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
    intro i _
    have hi := h i
    have hn := abs_nonneg (x i)
    nlinarith [sq_abs (x i)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : (k:ℝ)*(ε/Real.sqrt k)^2 = ε^2 := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
    field_simp
  rw [he,← EuclideanSpace.real_norm_sq_eq] at hsum
  nlinarith [norm_nonneg x]
abbrev CoordinateAndEuclideanNormBounds := @coordinate_norm_estimates

theorem helper_finite_range_constant_subsequence {X : Type*} (u : ℕ → X)
    (hf : (Set.range u).Finite) : ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, u (φ n) = p := by
  classical
  letI := hf.to_subtype
  let f : ℕ → Set.range u := fun n => ⟨u n,mem_range_self n⟩
  obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber f
  have hi : {n | f n = p}.Infinite := Set.infinite_coe_iff.mp hp
  obtain ⟨φ,hφ,hr,_,_⟩ := theorem_2_8_index_construction _ hi
  refine ⟨p.val,φ,hφ,?_⟩
  intro n
  have hm : φ n ∈ {n | f n = p} := hr ▸ mem_range_self n
  exact congrArg Subtype.val hm
abbrev FiniteRangeSequenceHasConstantSubsequence := @helper_finite_range_constant_subsequence

theorem subsequence_selection {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X)
    (hp : definition_2_18b (Set.range u) p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, dist (u (φ n)) p < 1/((n:ℝ)+1) := by
  have hc : MapClusterPt p atTop u := by
    rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
    rw [Filter.frequently_atTop]
    intro N
    have hinf := theorem_2_20 (Set.range u) p hp r hr
    have hfin : (u '' Finset.range N).Finite := (Finset.finite_toSet _).image u
    obtain ⟨q,hq,hqf⟩ := hinf.exists_notMem_finite hfin
    obtain ⟨n,rfl⟩ := hq.2
    have hn : N ≤ n := by
      by_contra h
      exact hqf (mem_image_of_mem u (by simpa using Nat.lt_of_not_ge h))
    refine ⟨n,hn,hrV ?_⟩
    simpa only [Metric.mem_ball,dist_comm] using hq.1
  have hex : ∀ n N : ℕ, ∃ m, N < m ∧ dist (u m) p < 1/((n:ℝ)+1) := by
    intro n N
    have hf := mapClusterPt_iff_frequently.mp hc (Metric.ball p (1/((n:ℝ)+1)))
      (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨m,hm,hmem⟩ := Filter.frequently_atTop.mp hf (N+1)
    exact ⟨m,by omega,hmem⟩
  choose next hnext using hex
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev => next (n+1) prev)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun n => (hnext (n+1) (φ n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (hnext 0 0).2
  | succ n => exact (hnext (n+1) (φ n)).2
abbrev FiniteRangeAndLimitPointSubsequenceSelection := @subsequence_selection

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03

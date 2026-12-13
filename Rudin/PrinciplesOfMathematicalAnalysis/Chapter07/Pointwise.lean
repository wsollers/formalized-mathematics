import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.DenseValues
import Mathlib.Analysis.SpecificLimits.Normed

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

def definition_7_1 [TopologicalSpace Y] (u : ℕ → X → Y) (f : X → Y) (s : Set X) :=
  ∀ x ∈ s, Tendsto (fun n => u n x) atTop (𝓝 (f x))
noncomputable abbrev PointwiseLimit := @definition_7_1

def definition_7_1_series [AddCommMonoid Y] [TopologicalSpace Y]
    (u : ℕ → X → Y) (f : X → Y) (s : Set X) :=
  PointwiseLimit (fun n x => ∑ k ∈ Finset.range n, u k x) f s
noncomputable abbrev PointwiseSeries := @definition_7_1_series

theorem continuity_exchange [MetricSpace X] [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}
    {z : X} (hz : z ∈ s) (H : PointwiseLimit u f s) (C : ∀ n, ContinuousOn (u n) s) :
    ContinuousWithinAt f s z ↔ ∃ y, Tendsto f (𝓝[s] z) (𝓝 y) ∧
      Tendsto (fun n => u n z) atTop (𝓝 y) ∧
      ∀ n, Tendsto (u n) (𝓝[s] z) (𝓝 (u n z)) := by
  refine ⟨fun h => ⟨_,h,H z hz,fun n => C n z hz⟩,?_⟩
  rintro ⟨y,T,L,_⟩
  rwa [tendsto_nhds_unique L (H z hz)] at T
noncomputable abbrev ContinuityAsExchange := @continuity_exchange

theorem example_7_2 :
    (∀ n : ℕ, Tendsto (fun m : ℕ => (m:ℝ)/(m+n)) atTop (𝓝 1)) ∧
    (∀ m : ℕ, Tendsto (fun n : ℕ => (m:ℝ)/(m+n)) atTop (𝓝 0)) := by
  have T (n : ℕ) : Tendsto (fun m : ℕ => (m:ℝ)+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg n)) tendsto_natCast_atTop_atTop
  constructor
  · intro n
    have R := (tendsto_const_nhds.div_atTop (T n) (a := (n:ℝ))).const_sub 1
    rw [sub_zero] at R
    apply R.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    field_simp
    ring
  intro m
  simpa only [add_comm] using tendsto_const_nhds.div_atTop (T m) (a := (m:ℝ))
noncomputable abbrev UnequalIteratedLimits := @example_7_2

theorem example_7_3 :
    (∀ n : ℕ, Continuous (fun x : ℝ => x^2/(1+x^2)^n)) ∧
    (∀ x : ℝ, HasSum (fun n : ℕ => x^2/(1+x^2)^n) (if x = 0 then 0 else 1+x^2)) ∧
    ¬ContinuousAt (fun x : ℝ => if x = 0 then 0 else 1+x^2) 0 := by
  refine ⟨fun n => by fun_prop (disch := intro x; positivity),fun x => ?_,?_⟩
  · split
    · subst x; simp
    next h =>
      have q := sq_pos_of_ne_zero h
      have T := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (1+x^2)⁻¹)
        (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (x^2)
      rw [show x^2*(1-(1+x^2)⁻¹)⁻¹ = 1+x^2 by field_simp; ring] at T
      simpa only [inv_pow,div_eq_mul_inv] using T
  intro C
  have H := C.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have T : Tendsto (fun x : ℝ => 1+x^2) (𝓝[>] 0) (𝓝 (1+0^2)) :=
    (show Continuous (fun x : ℝ => 1+x^2) by fun_prop).continuousWithinAt
  have E := tendsto_nhds_unique H (T.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [(show 0 < t from ht).ne']))
  norm_num at E
noncomputable abbrev DiscontinuousGeometricSum := @example_7_3

open Real

theorem example_7_4_inner (y : ℝ) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => cos (y*π)^(2*n)) atTop (𝓝 l) ∧
      ((∃ k : ℤ, (k:ℝ) = y) → l = 1) ∧ ((¬∃ k : ℤ, (k:ℝ) = y) → l = 0) := by
  have A : sin (y*π) = 0 ↔ ∃ k : ℤ, (k:ℝ) = y := by
    simp only [sin_eq_zero_iff,mul_left_inj' pi_ne_zero]
  simp only [pow_mul]
  by_cases h : sin (y*π) = 0
  · have E : cos (y*π)^2 = 1 := by nlinarith [sin_sq_add_cos_sq (y*π)]
    exact ⟨1,by simp [E],fun _ => rfl,fun k => (k (A.mp h)).elim⟩
  exact ⟨0,tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
    (by nlinarith [sq_pos_of_ne_zero h,sin_sq_add_cos_sq (y*π)]),
    fun k => (h (A.mpr k)).elim,fun _ => rfl⟩
noncomputable abbrev CosinePowersDetectIntegers := @example_7_4_inner

theorem example_7_4 :
    ∃ f : ℝ → ℝ, (∀ x, ∃ u : ℕ → ℝ,
      (∀ m, Tendsto (fun n : ℕ => cos ((m.factorial:ℝ)*x*π)^(2*n)) atTop (𝓝 (u m))) ∧
      Tendsto u atTop (𝓝 (f x))) ∧ (∀ x, Irrational x → f x = 0) ∧
      (∀ q : ℚ, f q = 1) ∧ (∀ x, ¬ContinuousAt f x) ∧
      ∀ a b, a < b → ¬Chapter06.RiemannIntegrable f a b := by
  classical
  let f := fun x : ℝ => if Irrational x then (0:ℝ) else 1
  have I (x) (h : Irrational x) : f x = 0 := if_pos h
  have R (q : ℚ) : f q = 1 := if_neg (Rat.not_irrational q)
  refine ⟨f,fun x => ?_,I,R,fun x C => ?_,fun _ _ h => Chapter06.exercise_6_4 h I R⟩
  · choose u T B E using fun m : ℕ => example_7_4_inner (m.factorial*x)
    refine ⟨u,T,tendsto_const_nhds.congr' ?_⟩
    by_cases h : Irrational x
    · rw [I x h]
      filter_upwards with m
      symm
      apply E
      rintro ⟨k,e⟩
      apply h
      refine ⟨(k:ℚ)/m.factorial,?_⟩
      push_cast
      rw [e,mul_div_cancel_left₀ _ (by positivity)]
    obtain ⟨q,rfl⟩ := not_not.mp h
    rw [R]
    filter_upwards [eventually_ge_atTop q.den] with m hm
    symm
    apply B
    obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hm
    refine ⟨q.num*k,?_⟩
    rw [hk,Rat.cast_def]
    push_cast
    have := q.den_pos
    field_simp
  obtain ⟨u,U,T⟩ := mem_closure_iff_seq_limit.mp (dense_irrational x)
  obtain ⟨v,V,W⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  have Z : f x = 0 := tendsto_nhds_unique (C.tendsto.comp T)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (I _ (U n)).symm))
  have O : f x = 1 := tendsto_nhds_unique (C.tendsto.comp W)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      obtain ⟨q,e⟩ := V n; simp only [Function.comp_apply,← e,R]))
  exact zero_ne_one (Z.symm.trans O)
noncomputable abbrev FactorialCosineLimits := @example_7_4

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07

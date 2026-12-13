import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Arguments
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Integration
import Mathlib.Analysis.Normed.Group.Tannery

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06

def exercise_7_10_term (n : ℕ) (x : ℝ) := Int.fract ((n:ℝ)*x)/(n:ℝ)^2
noncomputable abbrev FractionalTerm := @exercise_7_10_term

theorem helper_fractional_bound (n : ℕ) (x : ℝ) : ‖FractionalTerm n x‖ ≤ 1/(n:ℝ)^2 := by
  unfold FractionalTerm exercise_7_10_term
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Int.fract_nonneg _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le (sq_nonneg _)
noncomputable abbrev FractionalTermMajorant := @helper_fractional_bound

theorem exercise_7_10_integrable (h : a ≤ b) :
    RiemannIntegrable (fun x => ∑' n, FractionalTerm n x) a b := by
  have H (n : ℕ) : RiemannIntegrable (FractionalTerm n) a b := by
    have A := theorem_6_8 (f := fun x => (n:ℝ)*x) h (monotone_id.monotoneOn _) (by fun_prop)
    have B := theorem_6_9 (f := fun x => (⌊(n:ℝ)*x⌋:ℝ)) h (monotone_id.monotoneOn _)
      continuousOn_id (.inl (fun _ _ _ _ e => Int.cast_le.mpr
        (Int.floor_mono (mul_le_mul_of_nonneg_left e (by positivity)))))
    have K := theorem_6_12_scale (helper_sub_integral A B).1 (1/(n:ℝ)^2)
    change RSIntegrable (FractionalTerm n) id a b
    convert! K.1 using 1
    ext x
    unfold FractionalTerm exercise_7_10_term Int.fract
    ring
  exact (theorem_7_16_real (fun n => (helper_finite_sum (Finset.range n) FractionalTerm h
    (monotone_id.monotoneOn _) H).1) (theorem_7_10
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
      (fun n x _ => helper_fractional_bound n x))).1
noncomputable abbrev FractionalSeriesRiemannIntegrable := @exercise_7_10_integrable

theorem exercise_7_10 :
    {x | ¬ContinuousAt (fun t => ∑' n, FractionalTerm n t) x} = range ((↑) : ℚ → ℝ) := by
  classical
  have S := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  apply Subset.antisymm
  · intro t h
    by_contra e
    apply h
    apply helper_series_continuous (theorem_7_10 S (fun n x _ => helper_fractional_bound n x))
    intro n
    by_cases z : n = 0
    · rw [z,show FractionalTerm 0 = fun _ => 0 by ext; simp [FractionalTerm,exercise_7_10_term]]; exact continuousAt_const
    have N : (n:ℝ)*t ≠ ⌊(n:ℝ)*t⌋ := by
      intro p
      apply e
      refine ⟨(⌊(n:ℝ)*t⌋:ℚ)/n,?_⟩
      push_cast
      rw [← p,mul_div_cancel_left₀ _ (by positivity)]
    exact ((continuousAt_fract N).comp (continuousAt_const.mul continuousAt_id)).div_const _
  rintro _ ⟨q,rfl⟩ C
  let z := fun n : ℕ => (n:ℝ)*(q:ℝ)
  let v := fun n : ℕ => if z n = ⌊z n⌋ then 1/(n:ℝ)^2 else FractionalTerm n q
  have H (n : ℕ) : Tendsto (FractionalTerm n) (𝓝[<] (q:ℝ)) (𝓝 (v n)) := by
    by_cases h : n = 0
    · rw [h,show FractionalTerm 0 = fun _ => 0 by ext; simp [FractionalTerm,exercise_7_10_term]]; simp [v,FractionalTerm,exercise_7_10_term]
    have T : Tendsto (fun t : ℝ => n*t) (𝓝[<] (q:ℝ)) (𝓝 (z n)) :=
      (continuousAt_const.mul continuousAt_id).continuousWithinAt
    unfold v
    split
    next E =>
      have U : Tendsto (fun t : ℝ => n*t) (𝓝[<] (q:ℝ)) (𝓝[<] (z n)) :=
        tendsto_nhdsWithin_iff.mpr ⟨T,eventually_of_mem self_mem_nhdsWithin fun t ht =>
          mul_lt_mul_of_pos_left (show t < (q:ℝ) from ht) (by positivity : 0 < (n:ℝ))⟩
      have L : Tendsto Int.fract (𝓝[<] (z n)) (𝓝 (1:ℝ)) := by
        rw [E]; exact tendsto_fract_left' _
      exact (L.comp U).div_const _
    next E => exact ((continuousAt_fract E).tendsto.comp T).div_const _
  have T := tendsto_tsum_of_dominated_convergence (f := fun t n => FractionalTerm n t)
    S H (Eventually.of_forall fun t n => helper_fractional_bound n t)
  have L := tendsto_nhds_unique (C.tendsto.mono_left nhdsWithin_le_nhds) T
  have B (n) : FractionalTerm n q ≤ v n := by
    unfold v
    split
    · exact (le_abs_self _).trans (helper_fractional_bound n q)
    exact le_rfl
  have W : Summable v := Summable.of_nonneg_of_le (fun n =>
    le_trans (div_nonneg (Int.fract_nonneg _) (sq_nonneg _)) (B n)) (fun n => by
      unfold v; split
      · exact le_rfl
      exact (le_abs_self _).trans (helper_fractional_bound n q)) S
  have R : Summable (fun n => FractionalTerm n q) :=
    Summable.of_norm_bounded S (fun n => helper_fractional_bound n q)
  apply (R.tsum_lt_tsum (i := q.den) B _ W).ne L
  have P := q.den_pos
  have J : z q.den = q.num := by
    unfold z; rw [Rat.cast_def,mul_div_cancel₀ _ (by positivity)]
  change Int.fract (z q.den)/_ < _
  simp [v,J]
  positivity
noncomputable abbrev FractionalParts := @exercise_7_10

theorem exercise_7_10_dense :
    let D := {x | ¬ContinuousAt (fun t => ∑' n, FractionalTerm n t) x}
    D.Countable ∧ Dense D := by
  rw [exercise_7_10]
  exact ⟨countable_range _,Rat.denseRange_cast⟩
noncomputable abbrev CountableDenseDiscontinuities := @exercise_7_10_dense

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07

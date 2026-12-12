import Abbott.UnderstandingAnalysis.Chapter02.FirstSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem GeometricHalfPartialSum (n : ℕ) : (∑ k ∈ Finset.range n, (1:ℝ)/2^(k+1))=1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ,pow_succ,div_pow]; ring

theorem exercise_2_4_8_a :
    (∀ n : ℕ+, PositivePartialSum (fun k => (1:ℝ)/2^(k:ℕ)) n=1-(1/2:ℝ)^(n:ℕ)) ∧
    OrderedSeriesSum (fun k => (1:ℝ)/2^(k:ℕ)) 1 := by
  have he : PositivePartialSum (fun k => (1:ℝ)/2^(k:ℕ)) = (fun n : ℕ+ => 1-(1/2:ℝ)^(n:ℕ)) :=
    funext (fun n => GeometricHalfPartialSum (n:ℕ))
  refine ⟨congrFun he,?_⟩
  unfold OrderedSeriesSum definition_2_4_3
  rw [he]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp PositiveValTendsto
  simpa using h.const_sub 1
abbrev GeometricHalfSeriesPartialSumsAndLimit := exercise_2_4_8_a

theorem TelescopingReciprocalPartialSum (n : ℕ) :
    (∑ k ∈ Finset.range n, (1:ℝ)/(((k:ℝ)+1)*((k:ℝ)+2)))=1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem exercise_2_4_8_b :
    (∀ n : ℕ+, PositivePartialSum (fun k => 1/((k:ℝ)*((k:ℝ)+1))) n=1-1/((n:ℝ)+1)) ∧
    OrderedSeriesSum (fun k => 1/((k:ℝ)*((k:ℝ)+1))) 1 := by
  have he : PositivePartialSum (fun k => 1/((k:ℝ)*((k:ℝ)+1))) = (fun n : ℕ+ => 1-1/((n:ℝ)+1)) := by
    funext n
    simpa only [PositivePartialSum,Nat.succPNat_coe,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using TelescopingReciprocalPartialSum (n:ℕ)
  refine ⟨congrFun he,?_⟩
  unfold OrderedSeriesSum definition_2_4_3
  rw [he]
  have h := ReciprocalSuccTendstoZero.comp PositiveValTendsto
  simpa using h.const_sub 1
abbrev TelescopingReciprocalSeriesPartialSumsAndLimit := exercise_2_4_8_b

theorem LogarithmicPartialSum (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.log (((k:ℝ)+2)/((k:ℝ)+1)))=Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Real.log_div (by positivity) (by positivity)]
    push_cast
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    ring

theorem exercise_2_4_8_c :
    (∀ n : ℕ+, PositivePartialSum (fun k => Real.log (((k:ℝ)+1)/(k:ℝ))) n=Real.log ((n:ℝ)+1)) ∧
    ¬ ∃ L, OrderedSeriesSum (fun k => Real.log (((k:ℝ)+1)/(k:ℝ))) L := by
  have he : PositivePartialSum (fun k => Real.log (((k:ℝ)+1)/(k:ℝ))) = (fun n : ℕ+ => Real.log ((n:ℝ)+1)) := by
    funext n
    simpa only [PositivePartialSum,Nat.succPNat_coe,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using LogarithmicPartialSum (n:ℕ)
  refine ⟨congrFun he,?_⟩
  rintro ⟨L,hL⟩
  change Tendsto (PositivePartialSum _) atTop (𝓝 L) at hL
  rw [he] at hL
  have ht : Tendsto (fun n : ℕ+ => (n:ℝ)+1) atTop atTop :=
    by
      apply tendsto_atTop_mono (fun n : ℕ+ => show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
      exact tendsto_natCast_atTop_atTop.comp PositiveValTendsto
  exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_log_atTop.comp ht) L hL
abbrev LogarithmicSeriesTelescopesAndDiverges := exercise_2_4_8_c

end Abbott.UnderstandingAnalysis.Chapter02

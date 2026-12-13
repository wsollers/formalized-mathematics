import Abbott.UnderstandingAnalysis.Chapter07.Rectangles
import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Abbott.UnderstandingAnalysis.Chapter06.Series
import Abbott.UnderstandingAnalysis.Chapter04.Series

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Chapter06
noncomputable def stair (n : ℕ) :=
  (Ioc (Chapter04.weight n) 1).indicator (fun _ => Chapter04.weight n)
theorem stairArea (i : ℕ) : HasRiemannIntegral (stair i) 0 1
    (Chapter04.weight i - (1/4:ℝ)^(i+1)) := by
  have l := Chapter04.weightPositive i
  have u : Chapter04.weight i < 1 :=
    pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_ne_zero _)
  apply (riemannIntegral_iff (boxRI (s := Ioc (Chapter04.weight i) 1)
    (by rw [frontier_Ioc u]; simp) _)).mpr
  rw [boxArea measurableSet_Ioc (fun z hz => ⟨l.trans hz.1,hz.2⟩),Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr u.le)]
  unfold Chapter04.weight
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num,mul_pow]; ring

theorem exercise_7_4_8 : HasRiemannIntegral (fun z => ∑' i, stair i z) 0 1 (2/3) := by
  let v (i : ℕ) := Chapter04.weight i - (1/4:ℝ)^(i+1)
  have h (i : ℕ) : HasRiemannIntegral (partialSum stair i) 0 1 (∑ j ∈ Finset.range i, v j) := by
    induction i with
    | zero =>
      change HasRiemannIntegral (fun _ => (0:ℝ)) 0 1 0
      apply (riemannIntegral_iff (theorem_7_2_9 zero_lt_one continuousOn_const)).mpr
      simp
    | succ i ih =>
      have w := theorem_7_4_2_i (show RiemannIntegrable (partialSum stair i) 0 1 from ⟨_,ih⟩)
        (show RiemannIntegrable (stair i) 0 1 from ⟨_,stairArea i⟩)
      rw [show partialSum stair (i+1) = fun z => partialSum stair i z + stair i z by
        ext z; simp [partialSum,Finset.sum_range_succ],Finset.sum_range_succ]
      exact (riemannIntegral_iff w.1).mpr (by rw [w.2,← (theorem_8_17_value ih).2,
        ← (theorem_8_17_value (stairArea i)).2])
  have u : UniformSeries stair (fun z => ∑' i, stair i z) (Icc 0 1) := by
    apply corollary_6_4_5 Chapter04.weightSummable
    intro i z _
    have l := Chapter04.weightPositive i
    by_cases k : z ∈ Ioc (Chapter04.weight i) 1 <;> simp [stair,k,abs_of_pos l,l.le]
  obtain ⟨r,t⟩ := theorem_7_4_4 (u := partialSum stair) (fun i => ⟨_,h i⟩) u
  have s : HasSum v (2/3) := by
    have p := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)
    have q := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right (1/4)
    convert! p.sub q using 1
    norm_num
  apply (riemannIntegral_iff r).mpr
  exact tendsto_nhds_unique (s.tendsto_sum_nat.congr fun i => (theorem_8_17_value (h i)).2) t
abbrev StairSeries := @exercise_7_4_8

end Abbott.UnderstandingAnalysis.Chapter07

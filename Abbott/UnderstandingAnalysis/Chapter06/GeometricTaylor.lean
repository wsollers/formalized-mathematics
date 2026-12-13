import Abbott.UnderstandingAnalysis.Chapter06.Endpoints

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open scoped ContDiff
noncomputable def reciprocalSquare (x : ℝ) := 1/(1+x^2)
noncomputable def evenSigns := evenTerms (fun n => (-1)^n)
theorem reciprocalLimit (h : |x| < 1) :
    Tendsto (fun n => partialSum (powers evenSigns) n x) atTop (𝓝 (reciprocalSquare x)) := by
  have t : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by omega
  simpa only [evenSigns,evenPrefix,← mul_pow,neg_one_mul,Function.comp_def,reciprocalSquare] using
    ((theorem_P180L046 h).tendsto_sum_nat.comp t)

theorem exercise_6_6_7_a : ContDiff ℝ ∞ reciprocalSquare ∧ ∀ x : ℝ,
    Tendsto (fun n => partialSum (powers (coeff reciprocalSquare)) n x)
      atTop (𝓝 (reciprocalSquare x)) ↔ |x| < 1 := by
  have p : Inside evenSigns 1 := fun _ h => (reciprocalLimit h).cauchySeq
  have e := exercise_6_6_3 zero_lt_one p (F := reciprocalSquare)
    (fun y hy => tendsto_nhds_unique (innerSum p (abs_lt.mpr hy)).hasSum.tendsto_sum_nat
      (reciprocalLimit (abs_lt.mpr hy)))
  rw [← e]
  refine ⟨contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun y => by
    change 1+y^2 ≠ 0; positivity),fun y => ⟨fun t => ?_,reciprocalLimit⟩⟩
  by_contra! k
  have s := ((t.comp (tendsto_add_atTop_nat 1)).sub t)
  rw [sub_self] at s
  obtain ⟨N,hN⟩ := eventually_atTop.1 (s.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  have d := hN (2*N) (by omega)
  simp [partialSum,Finset.sum_range_succ,powers,evenSigns,evenTerms,
    abs_mul,abs_pow] at d
  exact d.not_ge (one_le_pow₀ k)
abbrev ExactTaylorInterval := @exercise_6_6_7_a

end Abbott.UnderstandingAnalysis.Chapter06

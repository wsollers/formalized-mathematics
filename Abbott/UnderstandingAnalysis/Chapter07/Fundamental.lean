import Abbott.UnderstandingAnalysis.Chapter07.Darboux
import Bruckner.ElementaryRealAnalysis.Chapter08.FTCExercises
import Abbott.UnderstandingAnalysis.Chapter06.Logarithm
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem theorem_7_5_1_i (h : RiemannIntegrable f a b) (d : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) :
    (∫ z in a..b, f z) = F b-F a := (theorem_8_17_value (theorem_8_27 h d)).2.symm
abbrev IntegralOfDerivative := @theorem_7_5_1_i

theorem theorem_7_5_1_ii (h : RiemannIntegrable f a b) :
    ContinuousOn (fun x => ∫ z in a..x, f z) (Icc a b) ∧ ∀ x ∈ Icc a b,
      ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (fun y => ∫ z in a..y, f z) (f x) (Icc a b) x :=
  theorem_8_26 h
abbrev DerivativeOfIntegral := @theorem_7_5_1_ii

theorem exercise_7_5_2_b (r : a < b) (h : ContinuousOn f (Icc a b)) :
    ∃ F : ℝ → ℝ, ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z :=
  ⟨_,fun z hz => (theorem_7_5_1_ii (theorem_7_2_9 r h)).2 z hz (h z hz)⟩
abbrev ContinuousPrimitive := @exercise_7_5_2_b

theorem exercise_7_5_3 (h : RiemannIntegrable f a b) (k : ContinuousOn F (Icc a b))
    {S : Set ℝ} (s : S.Countable)
    (d : ∀ z ∈ Icc a b, z ∉ S → HasDerivWithinAt F (f z) (Icc a b) z) :
    (∫ z in a..b, f z) = F b-F a := by
  obtain ⟨r,_,i⟩ := riemannFacts h
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable F f s
    (by rwa [uIcc_of_le r.le]) (fun z hz => ?_) i
  rw [min_eq_left r.le,max_eq_right r.le] at hz
  exact (d z (Ioo_subset_Icc_self hz.1) hz.2).hasDerivAt (Icc_mem_nhds hz.1.1 hz.1.2)
abbrev ExceptionalPrimitive := @exercise_7_5_3

theorem exercise_7_5_4_a (r : a < b) (h : ContinuousOn f (Icc a b))
    (k : ∀ y ∈ Icc a b, (∫ z in a..y, f z) = 0) : ∀ z ∈ Icc a b, f z = 0 := by
  intro z hz
  have d := (theorem_7_5_1_ii (theorem_7_2_9 r h)).2 z hz (h z hz)
  have t : HasDerivWithinAt (fun y => ∫ w in a..y, f w) 0 (Icc a b) z :=
    (hasDerivWithinAt_const z (Icc a b) (0:ℝ)).congr k (k z hz)
  exact (d.derivWithin (uniqueDiffOn_Icc r z hz)).symm.trans
    (t.derivWithin (uniqueDiffOn_Icc r z hz))
abbrev ZeroPrimitive := @exercise_7_5_4_a

theorem exercise_7_5_5 {u v : ℕ → ℝ → ℝ} (h : ∀ n, Chapter05.OnInterval (u n) (v n) (Icc a b))
    (p : Chapter06.Pointwise u F (Icc a b)) (t : TendstoUniformlyOn v g atTop (Icc a b)) :
    Chapter05.OnInterval F g (Icc a b) := Chapter06.theorem_6_3_1 (convex_Icc a b) h p t
abbrev DifferentiationByIntegration := @exercise_7_5_5

theorem exercise_7_5_6_b (h : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z)
    (k : ∀ z ∈ Icc a b, HasDerivWithinAt G (g z) (Icc a b) z)
    (u : RiemannIntegrable f a b) (v : RiemannIntegrable g a b) :
    (∫ z in a..b, F z*g z) = F b*G b-F a*G a-(∫ z in a..b, f z*G z) := by
  obtain ⟨J,s,t⟩ := exercise_8_7_2 h k u v
  rw [← (theorem_8_17_value t).2,(theorem_8_17_value s).2]
abbrev PartsIntegrable := @exercise_7_5_6_b

theorem exercise_7_5_6_a (r : a < b) (h : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z)
    (k : ∀ z ∈ Icc a b, HasDerivWithinAt G (g z) (Icc a b) z)
    (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b)) :
    (∫ z in a..b, F z*g z) = F b*G b-F a*G a-(∫ z in a..b, f z*G z) :=
  exercise_7_5_6_b h k (theorem_7_2_9 r u) (theorem_7_2_9 r v)
abbrev PartsContinuous := @exercise_7_5_6_a

theorem exercise_7_5_7 (r : a < b) (h : ContinuousOn f (Icc a b))
    (d : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) :
    (∫ z in a..b, f z) = F b-F a := theorem_7_5_1_i (theorem_7_2_9 r h) d
abbrev ContinuousFundamental := @exercise_7_5_7

noncomputable def L (x : ℝ) := ∫ z in (1:ℝ)..x, 1/z
theorem logValue (h : 0 < x) : L x = Real.log x := by
  simpa [L] using integral_one_div_of_pos zero_lt_one h

theorem exercise_7_5_8_a (h : 0 < x) : L 1 = 0 ∧ HasDerivAt L (1/x) x := by
  refine ⟨by simp [L],?_⟩
  rw [one_div]
  exact (Real.hasDerivAt_log h.ne').congr_of_eventuallyEq
    ((lt_mem_nhds h : ∀ᶠ z in 𝓝 x, 0 < z).mono fun _ hz => logValue hz)
abbrev LogDerivative := @exercise_7_5_8_a

theorem exercise_7_5_8_b (h : 0 < x) (k : 0 < y) : L (x*y) = L x+L y := by
  rw [logValue (mul_pos h k),logValue h,logValue k,Real.log_mul h.ne' k.ne']
abbrev LogProduct := @exercise_7_5_8_b

theorem exercise_7_5_8_c (h : 0 < x) (k : 0 < y) : L (x/y) = L x-L y := by
  rw [logValue (div_pos h k),logValue h,logValue k,Real.log_div h.ne' k.ne']
abbrev LogQuotient := @exercise_7_5_8_c

theorem exercise_7_5_8_d : Tendsto (fun n : ℕ => (harmonic n:ℝ)-L n) atTop (𝓝 Real.eulerMascheroniConstant) := by
  apply Real.tendsto_harmonic_sub_log.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [logValue (by positivity)]
abbrev EulerConstant := @exercise_7_5_8_d

theorem exercise_7_5_8_e : Tendsto (fun n => ∑ i ∈ Finset.range n, Chapter06.altH i) atTop (𝓝 (L 2)) := by
  rw [logValue (by norm_num)]; exact Chapter06.exercise_6_6_4
abbrev AlternatingLog := @exercise_7_5_8_e

end Abbott.UnderstandingAnalysis.Chapter07

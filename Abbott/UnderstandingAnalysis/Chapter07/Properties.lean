import Abbott.UnderstandingAnalysis.Chapter07.Darboux
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannReciprocals
import Bruckner.ElementaryRealAnalysis.Chapter08.IntegralChallenges

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem theorem_7_4_2_i (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    RiemannIntegrable (fun z => f z+g z) a b ∧
    (∫ z in a..b, f z+g z) = (∫ z in a..b, f z)+(∫ z in a..b, g z) := by
  simpa using theorem_8_23 h k 1 1
abbrev IntegralAddition := @theorem_7_4_2_i

theorem theorem_7_4_2_ii (h : RiemannIntegrable f a b) (c : ℝ) :
    RiemannIntegrable (fun z => c*f z) a b ∧ (∫ z in a..b, c*f z) = c*(∫ z in a..b, f z) := by
  simpa using theorem_8_23 h h c 0
abbrev IntegralScaling := @theorem_7_4_2_ii

theorem theorem_7_4_2_iii (h : RiemannIntegrable f a b) (k : ∀ z ∈ Icc a b, f z ∈ Icc c d) :
    (∫ z in a..b, f z) ∈ Icc (c*(b-a)) (d*(b-a)) := by
  have r := (riemannFacts h).1
  have s (y : ℝ) := theorem_7_2_9 (f := fun _ => y) r continuousOn_const
  simpa [mul_comm] using And.intro (theorem_8_24 (s c) h fun z hz => (k z hz).1)
    (theorem_8_24 h (s d) fun z hz => (k z hz).2)
abbrev IntegralBounds := @theorem_7_4_2_iii

theorem theorem_7_4_2_iv (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b)
    (r : ∀ z ∈ Icc a b, f z ≤ g z) : (∫ z in a..b, f z) ≤ ∫ z in a..b, g z :=
  theorem_8_24 h k r
abbrev IntegralOrder := @theorem_7_4_2_iv

theorem theorem_7_4_2_v (h : RiemannIntegrable f a b) : RiemannIntegrable (fun z => |f z|) a b ∧
    |∫ z in a..b, f z| ≤ ∫ z in a..b, |f z| := theorem_8_25 h
abbrev AbsoluteIntegral := @theorem_7_4_2_v

theorem definition_7_4_3 (f : ℝ → ℝ) (a b c : ℝ) : (∫ z in b..a, f z) = -(∫ z in a..b, f z) ∧
    (∫ z in c..c, f z) = 0 := ⟨intervalIntegral.integral_symm _ _,by simp⟩
abbrev Orientation := @definition_7_4_3

theorem exercise_7_4_1_b (h : RiemannIntegrable f a b) : RiemannIntegrable (fun z => |f z|) a b :=
  (theorem_7_4_2_v h).1
abbrev AbsoluteClosure := @exercise_7_4_1_b

theorem exercise_7_4_1_c (h : RiemannIntegrable f a b) : |∫ z in a..b, f z| ≤ ∫ z in a..b, |f z| :=
  (theorem_7_4_2_v h).2
abbrev IntegralTriangle := @exercise_7_4_1_c

theorem exercise_7_4_2_a : 0 < (∫ z : ℝ in 0..-1, z^3)+(∫ z : ℝ in 0..1, z^3) ∧
    (∫ z : ℝ in 1..0, z^3)+(∫ z : ℝ in 0..1, z^3) = 0 ∧
    0 < (∫ z : ℝ in 1..-2, z^3)+(∫ z : ℝ in 0..1, z^3) := by norm_num [integral_pow]
abbrev CubicSigns := @exercise_7_4_2_a

theorem exercise_7_4_2_b (h : IntervalIntegrable f volume a c) (k : IntervalIntegrable f volume c b) :
    (∫ z in a..b, f z) = (∫ z in a..c, f z)+(∫ z in c..b, f z) :=
  (intervalIntegral.integral_add_adjacent_intervals h k).symm
abbrev ArbitraryOrder := @exercise_7_4_2_b

theorem exercise_7_4_3_a : ∃ g : ℝ → ℝ, (∀ z, |g z| = 1) ∧ RiemannIntegrable (fun z => |g z|) 0 1 ∧
    ¬ RiemannIntegrable g 0 1 := exercise_8_6_11
abbrev AbsoluteConverse := @exercise_7_4_3_a

theorem exercise_7_4_3_c (hab : a < b) (h : ContinuousOn f (Icc a b)) (k : ∀ z ∈ Icc a b, 0 ≤ f z)
    (w : ∃ z ∈ Icc a b, 0 < f z) : 0 < ∫ z in a..b, f z := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) hab continuousOn_const h (fun z hz => k z (Ioc_subset_Icc_self hz)) w
abbrev PositiveAtOnePoint := @exercise_7_4_3_c

theorem exercise_7_4_4 (h : RiemannIntegrable f a b) (k : ∀ z ∈ Icc a b, 0 < f z) :
    0 < ∫ z in a..b, f z := by
  obtain ⟨r,_,v⟩ := riemannFacts h
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ v).mpr
  · refine ⟨r,lt_of_lt_of_le (show 0 < volume (Ioc a b) by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr r)) (measure_mono ?_)⟩
    exact fun z hz => ⟨(k z (Ioc_subset_Icc_self hz)).ne',hz⟩
  rw [uIoc_of_le r.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact (k z (Ioc_subset_Icc_self hz)).le
abbrev StrictPositivity := @exercise_7_4_4

theorem exercise_7_4_5_b (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    (∫ z in a..b, f z+g z) = (∫ z in a..b, f z)+(∫ z in a..b, g z) :=
  (theorem_7_4_2_i h k).2
abbrev AdditiveProof := @exercise_7_4_5_b

theorem exercise_7_4_6_a (h : |x| ≤ M) (k : |y| ≤ M) : |x^2-y^2| ≤ 2*M * |x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)
abbrev SquareDifference := @exercise_7_4_6_a

theorem exercise_7_4_6_b (h : RiemannIntegrable f a b) : RiemannIntegrable (fun z => (f z)^2) a b := by
  simpa [sq] using exercise_8_6_2 h h
abbrev IntegralSquare := @exercise_7_4_6_b

theorem exercise_7_4_6_c (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    RiemannIntegrable (fun z => f z*g z) a b := exercise_8_6_2 h k
abbrev IntegralProduct := @exercise_7_4_6_c

theorem exercise_7_4_11 : ∃ f g : ℝ → ℝ, GloballyBoundedOn f (Icc 0 1) ∧ GloballyBoundedOn g (Icc 0 1) ∧
    UpperIntegral (fun z => f z+g z) 0 1 < UpperIntegral f 0 1 + UpperIntegral g 0 1 :=
  exercise_8_10_1_e_strict
abbrev UpperIntegralFailure := @exercise_7_4_11

end Abbott.UnderstandingAnalysis.Chapter07

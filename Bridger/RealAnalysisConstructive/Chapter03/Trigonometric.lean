import Bridger.RealAnalysisConstructive.Chapter03.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

def wave (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := f (((n:ℝ)+1)*x)
def fourier (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := harm n * wave f x n
variable {x : ℝ}

theorem p142_l62 (u v : ℝ) : cos u-cos v = -2*sin ((u+v)/2)*sin ((u-v)/2) :=
  Real.cos_sub_cos _ _

theorem p143_l03 (x : ℝ) (n : ℕ) :
    2*sin (x/2)*pref (wave sin x) n = cos (x/2)-cos (((n:ℝ)+1/2)*x) ∧
    2*sin (x/2)*pref (wave cos x) n = sin (((n:ℝ)+1/2)*x)-sin (x/2) := by
  induction n with
  | zero => simp [div_eq_mul_inv,mul_comm]
  | succ n ih =>
    let u := ((n:ℝ)+1+1/2)*x
    let v := ((n:ℝ)+1/2)*x
    have a := Real.cos_sub_cos u v
    have b := Real.sin_sub_sin u v
    rw [show (u+v)/2 = ((n:ℝ)+1)*x by unfold u v; ring,
        show (u-v)/2 = x/2 by unfold u v; ring] at a b
    rw [step,step (wave cos x),Nat.cast_succ,wave,wave]
    unfold u v at a b
    constructor <;> linarith [ih.1,ih.2]

theorem p143_l25 (p : sin (x/2) ≠ 0) (n : ℕ) :
    pref (wave sin x) n = 1/sin (x/2)*(sin (((n:ℝ)+1)*x/2)*sin (n*x/2)) := by
  have k := (p143_l03 x n).1
  rw [Real.cos_sub_cos,show (x/2+((n:ℝ)+1/2)*x)/2 = (n+1)*x/2 by ring,
    show (x/2-((n:ℝ)+1/2)*x)/2 = -(n*x/2) by ring,sin_neg] at k
  field_simp
  rw [mul_comm x ((n:ℝ)+1),mul_comm x (n:ℝ)]
  linarith

theorem p143_l36 (p : sin (x/2) ≠ 0) :
    boundedPrefixes (wave sin x) |1/sin (x/2)| ∧
    boundedPrefixes (wave cos x) |1/sin (x/2)| := by
  have k {v u w : ℝ} (e : 2*sin (x/2)*v = u-w) (h : |u| ≤ 1) (l : |w| ≤ 1) :
      |v| ≤ |1/sin (x/2)| := by
    have b := congrArg abs e
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
    rw [abs_div,abs_one,le_div_iff₀ (abs_pos.mpr p)]
    have t : |u-w| ≤ |u|+|w| := by simpa using abs_sub_le u 0 w
    linarith
  exact ⟨fun n => k (p143_l03 x _).1 (abs_cos_le_one _) (abs_cos_le_one _),
    fun n => k (p143_l03 x _).2 (abs_sin_le_one _) (abs_sin_le_one _)⟩

theorem p143_l43 (h : sin x = 0) : ∀ i, wave sin x i = 0 := by
  intro i
  induction i with
  | zero => simpa [wave] using h
  | succ i ih =>
    unfold wave at *
    rw [Nat.cast_succ,add_mul _ 1,one_mul,sin_add,ih,h]; ring

lemma posHarm (i : ℕ) : 0 < harm i := by unfold harm; positivity
theorem exercise_3_3_15 (p : sin (x/2) ≠ 0) : Conv (fourier cos x) :=
  theorem_3_3_38 (fun i => (posHarm i).le) harmAnti p133_l119.1 (p143_l36 p).2

theorem example_3_3_39 (x : ℝ) : Conv (fourier sin x) ∧ (sin (x/2) ≠ 0 → Conv (fourier cos x)) := by
  refine ⟨?_,exercise_3_3_15⟩
  by_cases p : sin (x/2) = 0
  · have q : sin x = 0 := by rw [← show 2*(x/2) = x by ring, sin_two_mul,p]; ring
    exact ⟨0,by unfold SumTo Lim pref fourier; simp [p143_l43 q]⟩
  exact theorem_3_3_38 (fun i => (posHarm i).le) harmAnti p133_l119.1 (p143_l36 p).1

theorem p143_l44_counterexample : sin (π/2) ≠ 0 ∧ Absolute (fourier sin π) :=
  ⟨by simp,⟨0,by simp [SumTo,Lim,pref,fourier,p143_l43 sin_pi]⟩⟩

def squareWave (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := harm n * (wave f x n)^2
theorem p147_l13 (x : ℝ) (n : ℕ) :
    harm n = fourier cos (2*x) n+2*squareWave sin x n ∧
    harm n = -fourier cos (2*x) n+2*squareWave cos x n := by
  unfold fourier squareWave wave
  rw [show ((n:ℝ)+1)*(2*x) = 2*((n+1)*x) by ring]
  constructor
  · rw [cos_two_mul_eq_one_sub]; ring
  · rw [cos_two_mul]; ring

theorem p147_l29 (p : sin x ≠ 0) :
    ¬Conv (squareWave sin x) ∧ ¬Conv (squareWave cos x) := by
  have t := exercise_3_3_15 (x := 2*x) (by simpa using p)
  constructor <;> intro k <;> apply p133_l119.2
  · convert convCombine t k 1 2 using 1
    ext i; simpa using (p147_l13 x i).1
  · convert convCombine t k (-1) 2 using 1
    ext i; simpa using (p147_l13 x i).2

lemma squareEscape {f : ℝ → ℝ} (h : ∀ u, |f u| ≤ 1) (t : ¬Conv (squareWave f x)) :
    Tendsto (pref (fun i => |fourier f x i|)) atTop atTop := by
  apply theorem_3_3_17_2 _ t
  filter_upwards with i
  have u : |wave f x i| ≤ 1 := h _
  rw [squareWave,fourier,abs_mul,abs_mul,abs_of_nonneg (a := (wave f x i)^2) (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (wave f x i),abs_nonneg (wave f x i)])
    (abs_nonneg _)

theorem exercise_3_3_16 (p : sin x ≠ 0) :
    Tendsto (pref (fun i => |fourier sin x i|)) atTop atTop :=
  squareEscape abs_sin_le_one (p147_l29 p).1

theorem exercise_3_3_17 (x : ℝ) : Tendsto (pref (fun i => |fourier cos x i|)) atTop atTop := by
  by_cases p : sin x = 0
  · have e (i : ℕ) : |fourier cos x i| = harm i := by
      have v := cos_sq' (((i:ℝ)+1)*x)
      change (wave cos x i)^2 = 1-(wave sin x i)^2 at v
      rw [p143_l43 p] at v
      have w : |wave cos x i| = 1 := by nlinarith [abs_nonneg (wave cos x i),sq_abs (wave cos x i)]
      rw [fourier,abs_mul,w,abs_of_pos (posHarm _),mul_one]
    simpa only [e] using proposition_3_3_16
  exact squareEscape abs_cos_le_one (p147_l29 p).2

theorem p143_l44_corrected (p : sin x ≠ 0) :
    Conditional (fourier sin x) ∧ (sin (x/2) ≠ 0 → Conditional (fourier cos x)) :=
  ⟨⟨(example_3_3_39 x).1,(escapesUp fun _ => abs_nonneg _).mpr (exercise_3_3_16 p)⟩,
    fun h => ⟨exercise_3_3_15 h,(escapesUp fun _ => abs_nonneg _).mpr (exercise_3_3_17 _)⟩⟩

def harmonicWeight (i : ℕ) := pref harm (i+1)/((i:ℝ)+1)
theorem p147_l57 : Antitone harmonicWeight ∧ Lim harmonicWeight 0 := by
  constructor
  · apply antitone_nat_of_succ_le
    intro i
    have h : ((i:ℝ)+1)*harm (i+1) ≤ pref harm (i+1) := by
      simpa [pref] using sum_le_sum (s := range (i+1))
        (fun j l => show harm (i+1) ≤ harm j from harmAnti (mem_range.mp l).le)
    rw [harmonicWeight,harmonicWeight,step _ (i+1),Nat.cast_succ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · have v : Lim (fun n => pref harm n/(n:ℝ)) 0 := by
      simpa [pref,div_eq_mul_inv,mul_comm] using p133_l119.1.cesaro
    unfold harmonicWeight Lim
    simpa using (tendsto_add_atTop_iff_nat 1).mpr v

theorem exercise_3_3_18 : Conv (fun n => fourier sin 1 n*pref harm (n+1)) := by
  have p : sin (1/2) ≠ 0 := by linarith [sin_gt_sub_cube (by norm_num : (0:ℝ) < 1/2)]
  have u : ∀ n, 0 ≤ harmonicWeight n := fun n =>
    div_nonneg (sum_nonneg fun i _ => (posHarm i).le) (by positivity)
  convert theorem_3_3_38 u p147_l57.1 p147_l57.2 (p143_l36 p).1 using 1
  ext i; unfold harmonicWeight fourier harm; ring

abbrev TrigonometricSeries := @example_3_3_39
abbrev CosineDifference := @p142_l62
abbrev TrigTelescoping := @p143_l03
abbrev SineProduct := @p143_l25
abbrev UniformTrigBound := @p143_l36
abbrev ZeroSineSeries := @p143_l43
abbrev ZeroAtPi := @p143_l44_counterexample
abbrev ConditionalWaves := @p143_l44_corrected
abbrev CosineByDirichlet := @exercise_3_3_15
abbrev SineAbsoluteEscape := @exercise_3_3_16
abbrev DoubleAngleSplit := @p147_l13
abbrev DivergentSquares := @p147_l29
abbrev CosineAbsoluteEscape := @exercise_3_3_17
abbrev HarmonicSineWeight := @exercise_3_3_18
abbrev HarmonicAverage := @p147_l57

end
end Bridger.RealAnalysisConstructive.Chapter03

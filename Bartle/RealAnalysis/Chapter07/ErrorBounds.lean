import Bartle.RealAnalysis.Chapter07.Kernels
import Mathlib.Analysis.Convex.Deriv

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Real MeasureTheory
variable {a b B e : ℝ} {D : Jet} {m n : ℕ} {f : ℝ → ℝ}

theorem twoBand (l : a < b) (A : Smooth D 2 a b) (p : 0 < n)
    (H : ∀ x ∈ Icc a b, |D 2 x| ≤ B) :
    |trap (D 0) a b n-J (D 0) a b| ≤ (b-a)*pitch a b n^2/12*B ∧
    |midpointRule (D 0) a b n-J (D 0) a b| ≤ (b-a)*pitch a b n^2/24*B := by
  obtain ⟨x,i,X⟩ := theorem_7_4_3 l p A
  obtain ⟨y,j,Y⟩ := theorem_7_4_6 l p A
  have q := sub_pos.mpr l
  rw [X,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b-a)*pitch a b n^2/12),
    abs_sub_comm (midpointRule _ _ _ _),Y,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (b-a)*pitch a b n^2/24)]
  exact ⟨mul_le_mul_of_nonneg_left (H _ i) (by positivity),
    mul_le_mul_of_nonneg_left (H _ j) (by positivity)⟩

theorem corollary_7_4_4 (l : a < b) (p : 0 < n) (A : Smooth D 2 a b)
    (H : ∀ x ∈ Icc a b, |D 2 x| ≤ B) :
    |trap (D 0) a b n-J (D 0) a b| ≤ (b-a)^3/(12*n^2)*B := by
  convert (twoBand l A p H).1 using 1; unfold pitch; ring
theorem corollary_7_4_7 (l : a < b) (p : 0 < n) (A : Smooth D 2 a b)
    (H : ∀ x ∈ Icc a b, |D 2 x| ≤ B) :
    |midpointRule (D 0) a b n-J (D 0) a b| ≤ (b-a)^3/(24*n^2)*B := by
  convert (twoBand l A p H).2 using 1; unfold pitch; ring
theorem corollary_7_4_9 (l : a < b) (p : 0 < n) (e : Even n) (A : Smooth D 4 a b)
    (H : ∀ x ∈ Icc a b, |D 4 x| ≤ B) :
    |simpson (D 0) a b n-J (D 0) a b| ≤ (b-a)^5/(180*n^4)*B := by
  obtain ⟨x,i,X⟩ := theorem_7_4_8 l p e A
  have q := sub_pos.mpr l
  rw [X,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b-a)*pitch a b n^4/180)]
  convert mul_le_mul_of_nonneg_left (H x i) (by positivity : 0 ≤ (b-a)*pitch a b n^4/180) using 1 <;> try rfl
  unfold pitch; ring

theorem p234_l05_corrected (l : a < b) (p : 0 < n) (A : Smooth D 2 a b)
    (h : ∀ x ∈ Icc a b, e ≤ D 2 x) :
    e*(b-a)*pitch a b n^2/12 ≤ trap (D 0) a b n-J (D 0) a b ∧
    e*(b-a)*pitch a b n^2/24 ≤ J (D 0) a b-midpointRule (D 0) a b n := by
  obtain ⟨x,i,X⟩ := theorem_7_4_3 l p A
  obtain ⟨y,j,Y⟩ := theorem_7_4_6 l p A
  rw [X,Y]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (h x i)
    (mul_nonneg (sub_nonneg.mpr l.le) (sq_nonneg (pitch a b n))),
    mul_le_mul_of_nonneg_left (h y j) (mul_nonneg (sub_nonneg.mpr l.le) (sq_nonneg (pitch a b n)))]

theorem p234_l05_counterexample :
    (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => t^2) (2*x) x ∧
      HasDerivAt (fun t => 2*t) 2 x) ∧
    trap (fun t => t^2) 0 1 1-J (fun t => t^2) 0 1 = 2*(1-0)*pitch 0 1 1^2/12 ∧
    trap (fun _ => 1) 0 1 1 = J (fun _ => 1) 0 1 ∧
    midpointRule (fun _ => 1) 0 1 1 = J (fun _ => 1) 0 1 := by
  refine ⟨fun x _ => ⟨p170_l55 x,by simpa using (hasDerivAt_id' x).const_mul 2⟩,?_⟩
  rw [HasR.val zero_lt_one (exercise_7_3_2 zero_lt_one 2),
    HasR.val zero_lt_one (example_7_1_3_a 1 0 1)]
  norm_num [trap,trapezoidal_integral,pitch,midpointRule]

theorem p234_l61_counterexample :
    |trap (fun x => x^4) 0 1 1-J (fun x => x^4) 0 1| ≠
    2*|midpointRule (fun x => x^4) 0 1 1-J (fun x => x^4) 0 1| := by
  rw [HasR.val zero_lt_one (exercise_7_3_2 zero_lt_one 4)]
  norm_num [trap,trapezoidal_integral,pitch,midpointRule]
theorem p234_l61_corrected (a b B : ℝ) (n : ℕ) :
    (b-a)^3/(12*n^2)*B = 2*((b-a)^3/(24*n^2)*B) := by ring

theorem exercise_7_4_11_corrected (l : a < b) (p : 0 < n) (A : Smooth D 2 a b)
    (H : ∀ x ∈ Icc a b, |D 2 x| ≤ B) :
    |simpson (D 0) a b (2*n)-J (D 0) a b| ≤ (b-a)^3/(18*n^2)*B := by
  have T := abs_le.mp (corollary_7_4_4 l p A H)
  have M := abs_le.mp (corollary_7_4_7 l p A H)
  rw [exercise_7_4_10 _ _ _ p,abs_le]
  rcases T with ⟨Tl,Tu⟩; rcases M with ⟨Ml,Mu⟩
  simp only [div_eq_mul_inv,mul_inv_rev] at Tl Tu Ml Mu ⊢
  norm_num at Tl Tu Ml Mu ⊢
  constructor <;> linarith

abbrev quarticJet : Jet
  | 0 => fun x => x^4
  | 1 => fun x => 4*x^3
  | 2 => fun x => 12*x^2
  | 3 => fun x => 24*x
  | _ => fun _ => 24
theorem quarticSmooth (a b : ℝ) : Smooth quarticJet 4 a b := by
  refine ⟨fun k h x _ => ?_,continuousOn_const⟩
  apply HasDerivAt.hasDerivWithinAt
  interval_cases k
  · simpa [quarticJet] using hasDerivAt_pow 4 x
  · convert (hasDerivAt_pow 3 x).const_mul 4 using 1 <;> first | rfl | (norm_num [quarticJet] <;> ring)
  · convert (p170_l55 x).const_mul 12 using 1 <;> first | rfl | (norm_num [quarticJet] <;> ring)
  simpa [quarticJet] using (hasDerivAt_id' x).const_mul 24

theorem exercise_7_4_11_counterexample :
    Smooth quarticJet 2 0 30 ∧ (∀ x ∈ Icc (0:ℝ) 30, |quarticJet 2 x| ≤ 10800) ∧
    (30-0)^2/(18*(2:ℝ)^2)*10800 < |simpson (fun x => x^4) 0 30 2-J (fun x => x^4) 0 30| := by
  refine ⟨⟨fun k h => (quarticSmooth 0 30).1 k (by omega),by simp [quarticJet]; fun_prop⟩,
    fun x i => ?_,?_⟩
  · rw [quarticJet,abs_of_nonneg (by positivity)]
    nlinarith [i.1,i.2]
  rw [HasR.val (by norm_num) (exercise_7_3_2 (by norm_num : (0:ℝ) < 30) 4)]
  norm_num [simpson,combine,spanel,node,pitch]

theorem exercise_7_4_7 (l : a < b) (p : 0 < n) (e : Even n) (A B C E : ℝ) :
    let f := fun x => A*x^3+B*x^2+C*x+E
    simpson f a b n = J f a b := by
  intro f
  let T : Jet := fun k => match k with
    | 0 => f
    | 1 => fun x => 3*A*x^2+2*B*x+C
    | 2 => fun x => 6*A*x+2*B
    | 3 => fun _ => 6*A
    | _ => fun _ => 0
  have h : Smooth T 4 a b := by
    refine ⟨fun k j x _ => ?_,continuousOn_const⟩
    apply HasDerivAt.hasDerivWithinAt
    interval_cases k
    · convert ((((hasDerivAt_pow 3 x).const_mul A).add ((p170_l55 x).const_mul B)).add
        ((hasDerivAt_id' x).const_mul C)).add_const E using 1 <;> first | rfl | (norm_num [T,Pi.add_apply] <;> ring)
    · convert (((p170_l55 x).const_mul (3*A)).add ((hasDerivAt_id' x).const_mul (2*B))).add_const C
        using 1 <;> first | rfl | (norm_num [T,Pi.add_apply] <;> ring)
    · convert ((hasDerivAt_id' x).const_mul (6*A)).add_const (2*B) using 1 <;> first | rfl | simp [T]
    exact hasDerivAt_const x _
  obtain ⟨c,_,u⟩ := theorem_7_4_8 l p e h
  simpa [T,sub_eq_zero] using u

theorem p235_l62 :
    ConvexOn ℝ (Icc 0 1) (fun x : ℝ => x^4) ∧
    ConvexOn ℝ (Icc 0 1) (fun x : ℝ => 6*x^2-x^4) ∧
    J (fun x => x^4) 0 1 < simpson (fun x => x^4) 0 1 2 ∧
    simpson (fun x => 6*x^2-x^4) 0 1 2 < J (fun x => 6*x^2-x^4) 0 1 := by
  have U (x : ℝ) : HasDerivAt (fun x => 6*x^2-x^4) (12*x-4*x^3) x := by
    convert ((p170_l55 x).const_mul 6).sub (hasDerivAt_pow 4 x) using 1 <;> first | rfl | (norm_num <;> ring)
  have V (x : ℝ) : HasDerivAt (fun x => 12*x-4*x^3) (12-12*x^2) x := by
    convert ((hasDerivAt_id' x).const_mul 12).sub ((hasDerivAt_pow 3 x).const_mul 4) using 1 <;> first | rfl | (norm_num <;> ring)
  have W := funext fun x => (U x).deriv
  refine ⟨(convexOn_pow 4).subset (fun x i => i.1) (convex_Icc _ _),
    convexOn_of_deriv2_nonneg (convex_Icc _ _) (by fun_prop)
      (fun x _ => (U x).differentiableAt.differentiableWithinAt)
      (by rw [W]; exact fun x _ => (V x).differentiableAt.differentiableWithinAt) ?_,?_⟩
  · intro x i; rw [interior_Icc] at i
    change 0 ≤ deriv (deriv _) x; rw [W,(V x).deriv]; nlinarith [i.1,i.2]
  rw [HasR.val zero_lt_one (exercise_7_3_2 zero_lt_one 4),HasR.val zero_lt_one
    ((theorem_7_1_4_a (exercise_7_3_2 zero_lt_one 2) 6).sub (exercise_7_3_2 zero_lt_one 4))]
  norm_num [simpson,combine,spanel,node,pitch]

abbrev CurvatureEqualityWitness := @p234_l05_counterexample
abbrev NonStrictCurvatureErrors := @p234_l05_corrected
abbrev TrapezoidAbsoluteError := @corollary_7_4_4
abbrev ActualErrorRatioFailure := @p234_l61_counterexample
abbrev UniformErrorRatio := @p234_l61_corrected
abbrev MidpointAbsoluteError := @corollary_7_4_7
abbrev ConvexSimpsonBothSigns := @p235_l62
abbrev SimpsonAbsoluteError := @corollary_7_4_9
abbrev SimpsonCubicExactness := @exercise_7_4_7
abbrev SimpsonScaleFailure := @exercise_7_4_11_counterexample
abbrev SimpsonSecondDerivativeEstimate := @exercise_7_4_11_corrected

end
end Bartle.RealAnalysis.Chapter07

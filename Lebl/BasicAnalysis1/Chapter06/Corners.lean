import Lebl.BasicAnalysis1.Chapter06.Derivatives
import Lebl.BasicAnalysis1.Chapter06.PointwiseLimits
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04 Chapter05 Real
open scoped Topology

theorem example_6_2_8 :
    UC (fun n x => sin (idx n*x)/idx n) (fun _ => 0) univ ∧
    (∀ n x, HasDerivAt (fun y => sin (idx n*y)/idx n) (cos (idx n*x)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x) ∧
    (∀ n, cos (idx n*π) = swing n) ∧ ¬conv (fun n => cos (idx n*π)) ∧
    (∀ n, cos (idx n*0) = 1) := by
  have w (n) : cos (idx n*π) = swing n := by simpa [idx,swing] using cos_nat_mul_pi (n+1)
  refine ⟨uniformMajorant example_2_1_4 ?_,fun n x => ?_,fun x => hasDerivAt_const x 0,w,
    by simpa only [w] using example_2_1_5,by simp⟩
  · intro n x _
    rw [sub_zero,abs_div,abs_of_pos (idxPos n)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (idxPos n).le
  · convert! (((hasDerivAt_id' x).const_mul (idx n)).sin.div_const (idx n)) using 1
    field_simp [(idxPos n).ne']
abbrev SineDerivativesEscape := example_6_2_8

def bell (n : ℕ) (x : ℝ) := 1/(1+idx n*x^2)
def bellD (n : ℕ) (x : ℝ) := -2*idx n*x/(1+idx n*x^2)^2
theorem example_6_2_9 :
    PW bell pin univ ∧ (∀ n x, HasDerivAt (bell n) (bellD n x) x) ∧
    PW bellD (fun _ => 0) univ ∧ ¬ContinuousAt pin 0 ∧ ¬DifferentiableAt ℝ pin 0 := by
  have j : ¬ContinuousAt pin 0 := fun h => pinJump h.continuousWithinAt
  refine ⟨fun x _ => ?_,fun n x => ?_,fun x _ => ?_,j,fun h => j h.continuousAt⟩
  · by_cases i : x = 0
    · simp [i,bell,pin,Lim]
    have s := example_2_1_4.div (example_2_1_4.add_const (x^2)) (by simpa using pow_ne_zero 2 i)
    simp only [zero_add,zero_div] at s
    rw [pin,if_neg i]
    refine s.congr' (Eventually.of_forall fun n => ?_)
    have p := idxPos n
    simp only [Pi.div_apply,Pi.add_apply,Pi.pow_apply]
    unfold bell reciprocal
    field_simp
    <;> ring
  · have p := idxPos n
    convert! (hasDerivAt_const x (1:ℝ)).div
      ((((hasDerivAt_id' x).fun_pow 2).const_mul (idx n)).const_add 1) (by positivity) using 1
    unfold bellD; ring
  · by_cases i : x = 0
    · simp [i,bellD,Lim]
    have s := (example_2_1_4.const_mul (-2*x)).div ((example_2_1_4.add_const (x^2)).pow 2)
      (by simp [i])
    simp only [mul_zero,zero_div] at s
    refine s.congr' (Eventually.of_forall fun n => ?_)
    have p := idxPos n
    simp only [Pi.div_apply,Pi.add_apply,Pi.pow_apply]
    unfold bellD reciprocal
    field_simp
    <;> ring
abbrev ConcentratingBell := example_6_2_9

theorem p239_l15 {I : Set ℝ} (s : I.OrdConnected) (h : (0:ℝ) ∈ I)
    (u : ∃ x ∈ I, x ≠ (0:ℝ)) : ¬UC bellD (fun _ => 0) I := by
  intro t
  obtain ⟨x,hx,i⟩ := u
  have k := passDeriv s (fun n x _ => (example_6_2_9.2.1 n x).hasDerivWithinAt)
    t (fun x _ => example_6_2_9.1 x trivial)
  simpa [pin,i] using proposition_4_2_6 s k h hx
abbrev BellDerivativeNotUniform := @p239_l15

theorem signedSquareD (x : ℝ) : HasDerivAt (fun t : ℝ => t*|t|) (2*|x|) x := by
  rcases lt_trichotomy x 0 with i|rfl|i
  · convert! (hasDerivAt_id' x).mul (hasDerivAt_abs_neg i) using 1
    rw [abs_of_neg i]; ring
  · rw [hasDerivAt_iff_tendsto_slope,abs_zero,mul_zero]
    have z : Tendsto abs (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ)).tendsto
    refine z.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : y ≠ 0 := hy
    rw [slope_def_field]; simp [this]
  · convert! (hasDerivAt_id' x).mul (hasDerivAt_abs_pos i) using 1
    rw [abs_of_pos i]; ring

def rounded (n : ℕ) (x : ℝ) := √(x^2+reciprocal n^2)
theorem exercise_6_2_1 :
    (∀ n, DifferentiableOn ℝ (rounded n) (Icc (-1) 1)) ∧ UC rounded abs (Icc (-1) 1) ∧
    ¬DifferentiableOn ℝ abs (Icc (-1:ℝ) 1) := by
  refine ⟨fun n x _ => ?_,uniformMajorant example_2_1_4 ?_,fun h => not_differentiableAt_abs_zero
    ((h 0 (by norm_num)).differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))⟩
  · have p := recPos n
    exact ((((hasDerivAt_id' x).fun_pow 2).add_const (reciprocal n^2)).sqrt
      (by positivity)).differentiableAt.differentiableWithinAt
  · intro n x _
    have p := recPos n
    have q : |x| ≤ rounded n x := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr q)]
    unfold rounded
    have w := sq_sqrt (show 0 ≤ x^2+reciprocal n^2 by positivity)
    nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) p.le,abs_nonneg x]
abbrev SmoothUniformCorner := exercise_6_2_1

def patch (n : ℕ) (x : ℝ) :=
  ((x+reciprocal n)*|x+reciprocal n|-(x-reciprocal n)*|x-reciprocal n|)/(4*reciprocal n)
theorem p243_l06 : (∀ n, Differentiable ℝ (patch n)) ∧
    (∀ n x, patch n x = if |x| ≤ reciprocal n then idx n/2*x^2+1/(2*idx n) else |x|) ∧
    UC patch abs (Icc (-1:ℝ) 1) := by
  have w (n : ℕ) (x : ℝ) : patch n x =
      if |x| ≤ reciprocal n then idx n/2*x^2+1/(2*idx n) else |x| := by
    have p := recPos n
    have j := idxPos n
    unfold patch
    split
    · rename_i i; obtain ⟨l,r⟩ := abs_le.mp i
      rw [abs_of_nonneg (by linarith : 0 ≤ x+reciprocal n),abs_of_nonpos
        (by linarith : x-reciprocal n ≤ 0)]
      unfold reciprocal; field_simp; ring
    · rename_i i
      rcases lt_abs.mp (not_le.mp i) with r|r
      · rw [abs_of_pos (by linarith : 0 < x+reciprocal n),abs_of_pos
          (by linarith : 0 < x-reciprocal n),abs_of_pos (by linarith : 0 < x)]
        field_simp; ring
      · rw [abs_of_neg (by linarith : x+reciprocal n < 0),abs_of_neg
          (by linarith : x-reciprocal n < 0),abs_of_neg (by linarith : x < 0)]
        field_simp; ring
  refine ⟨fun n x => ?_,w,uniformMajorant example_2_1_4 (fun n x _ => ?_)⟩
  · exact ((((signedSquareD _).comp x ((hasDerivAt_id' x).add_const (reciprocal n))).sub
      ((signedSquareD _).comp x ((hasDerivAt_id' x).sub_const (reciprocal n)))).div_const
      (4*reciprocal n)).differentiableAt
  rw [w]; split
  · rename_i i
    have e : 1/(2*idx n) = reciprocal n/2 := by unfold reciprocal; field_simp [(idxPos n).ne']
    rw [e]
    have q := mul_le_mul_of_nonneg_left i (idxPos n).le
    rw [recMul] at q
    have k := mul_le_mul_of_nonneg_right q (abs_nonneg x)
    rw [mul_assoc,← sq,sq_abs] at k
    exact abs_le.mpr ⟨by nlinarith [recPos n,mul_nonneg (idxPos n).le (sq_nonneg x)],
      by nlinarith [abs_nonneg x,recPos n]⟩
  · simp [(idxPos n).le]
abbrev QuadraticCornerPatch := p243_l06

theorem exercise_6_2_2 :
    UC (fun n (x : ℝ) => x^(n+1)/idx n) (fun _ => 0) (Icc 0 1) ∧
    (∀ n, Differentiable ℝ (fun x : ℝ => x^(n+1)/idx n)) ∧
    DifferentiableOn ℝ (fun _ : ℝ => (0:ℝ)) (Icc 0 1) ∧
    Lim (fun n => derivWithin (fun x : ℝ => x^(n+1)/idx n) (Icc 0 1) 1) 1 ∧
    derivWithin (fun _ : ℝ => (0:ℝ)) (Icc 0 1) 1 ≠ 1 := by
  have i := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) 1 (right_mem_Icc.mpr zero_le_one)
  have d (n : ℕ) : HasDerivWithinAt (fun x : ℝ => x^(n+1)/idx n) 1 (Icc 0 1) 1 := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [idx,show (n:ℝ)+1 ≠ 0 by positivity] using
      (((hasDerivAt_id' (1:ℝ)).fun_pow (n+1)).div_const (idx n))
  refine ⟨uniformMajorant example_2_1_4 ?_,fun n x =>
    (((hasDerivAt_id' x).fun_pow (n+1)).div_const _).differentiableAt,differentiableOn_const _,
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((d n).derivWithin i).symm),?_⟩
  · intro n x hx
    rw [sub_zero,abs_div,abs_pow,abs_of_nonneg hx.1,abs_of_pos (idxPos n)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (idxPos n).le
  · rw [((hasDerivAt_const (1:ℝ) (0:ℝ)).hasDerivWithinAt).derivWithin i]
    exact zero_ne_one
abbrev EndpointDerivativesDoNotCommute := exercise_6_2_2

def moving (n : ℕ) (x : ℝ) := max (1-|2*idx n*x-1|) 0
theorem p243_l35 : (∀ n, Continuous (moving n)) ∧ PW moving (fun _ => 0) (Icc 0 1) ∧
    Continuous (fun _ : ℝ => (0:ℝ)) ∧ ¬UC moving (fun _ => 0) (Icc 0 1) := by
  have i (n : ℕ) : reciprocal n/2 ∈ Ioo (0:ℝ) 1 :=
    ⟨half_pos (recPos n),by linarith [(recUnit n).2]⟩
  have z (n : ℕ) : moving n (reciprocal n/2) = 1 := by
    rw [moving,show 2*idx n*(reciprocal n/2) = 1 by nlinarith [recMul n]]; norm_num
  refine ⟨fun n => by unfold moving; fun_prop,fun x hx => ?_,continuous_const,fun h => ?_⟩
  · rcases hx.1.eq_or_lt with e|e
    · simp [← e,Lim,moving]
    apply tendsto_const_nhds.congr'
    filter_upwards [example_2_1_4.eventually (gt_mem_nhds e)] with n hn
    have u := mul_lt_mul_of_pos_left hn (idxPos n)
    rw [recMul] at u
    exact (max_eq_right (by linarith [le_abs_self (2*idx n*x-1)] : 1-|2*idx n*x-1| ≤ 0)).symm
  · obtain ⟨n,t⟩ := p229_l35.mp h 1 one_pos
    have k := t n le_rfl _ (Ioo_subset_Icc_self (i n))
    rw [z] at k
    norm_num at k
abbrev ContinuousMovingPeakClosed := p243_l35
theorem exercise_6_2_5 : (∀ n, ContinuousOn (moving n) (Ioo 0 1)) ∧
    PW moving (fun _ => 0) (Ioo 0 1) ∧ ContinuousOn (fun _ => (0:ℝ)) (Ioo (0:ℝ) 1) ∧
    ¬UC moving (fun _ => 0) (Ioo 0 1) := by
  refine ⟨fun n => (p243_l35.1 n).continuousOn,fun _ hx => p243_l35.2.1 _ (Ioo_subset_Icc_self hx),
    continuousOn_const,fun h => ?_⟩
  obtain ⟨n,t⟩ := p229_l35.mp h 1 one_pos
  have k := t n le_rfl (reciprocal n/2) ⟨half_pos (recPos n),by linarith [(recUnit n).2]⟩
  rw [moving,show 2*idx n*(reciprocal n/2) = 1 by nlinarith [recMul n]] at k
  norm_num at k
abbrev ContinuousMovingPeakOpen := exercise_6_2_5

theorem nearbyBoth {x δ : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (d : 0 < δ) :
    ∃ q : ℚ, ∃ y : ℝ, Irrational y ∧ (q:ℝ) ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧
      |(q:ℝ)-x| < δ ∧ |y-x| < δ := by
  have e : max 0 (x-δ) < min 1 (x+δ) := max_lt
    (lt_min zero_lt_one (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨q,l,r⟩ := exists_rat_btwn e
  obtain ⟨y,i,j,k⟩ := exists_irrational_btwn e
  simp only [max_lt_iff,lt_min_iff] at l r j k
  exact ⟨q,y,i,⟨l.1.le,r.1.le⟩,⟨j.1.le,k.1.le⟩,
    abs_lt.mpr ⟨by linarith [l.2],by linarith [r.2]⟩,
    abs_lt.mpr ⟨by linarith [j.2],by linarith [k.2]⟩⟩

theorem exercise_6_2_6 :
    (∀ n, ∀ x ∈ Icc (0:ℝ) 1, ¬ContinuousWithinAt
      (fun y => reciprocal n*dirichlet y) (Icc 0 1) x) ∧
    UC (fun n y => reciprocal n*dirichlet y) (fun _ => 0) (Icc 0 1) ∧
    ContinuousOn (fun _ => (0:ℝ)) (Icc (0:ℝ) 1) := by
  refine ⟨fun n x hx c => ?_,uniformMajorant example_2_1_4 ?_,continuousOn_const⟩
  · obtain ⟨δ,d,w⟩ := (Chapter03.definition_3_2_1 hx).mp c _ (half_pos (recPos n))
    obtain ⟨q,y,i,j,k,l,r⟩ := nearbyBoth hx d
    have u := (abs_lt.mp (w j l)).2
    have v := (abs_lt.mp (w k r)).1
    rw [show dirichlet y = 0 from if_pos i] at v
    rw [show dirichlet q = 1 from if_neg (fun h => h ⟨q,rfl⟩)] at u
    linarith
  intro n x _
  unfold dirichlet; split <;> simp [abs_of_pos (idxPos n),(idxPos n).le]
abbrev EverywhereDiscontinuousApproximants := exercise_6_2_6

def liftRoot (n : ℕ) (x : ℝ) := √(x+reciprocal n^2)
theorem exercise_6_2_18_a : (∀ n, Chapter03.Lip (liftRoot n) (Icc 0 1)) ∧
    UC liftRoot sqrt (Icc 0 1) ∧ ¬Chapter03.Lip sqrt (Icc 0 1) := by
  have h (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : reciprocal n ≤ liftRoot n x ∧
      (liftRoot n x)^2 = x+reciprocal n^2 :=
    ⟨(le_abs_self _).trans (abs_le_sqrt (le_add_of_nonneg_left hx.1)),
      sq_sqrt (add_nonneg hx.1 (sq_nonneg _))⟩
  refine ⟨fun n => ⟨idx n,fun x hx y hy => ?_⟩,uniformMajorant example_2_1_4 ?_,?_⟩
  · have p := (h n x hx).1
    have j := (h n y hy).1
    have q : |x-y| = |liftRoot n x-liftRoot n y| * (liftRoot n x+liftRoot n y) := by
      rw [← abs_of_pos (show 0 < liftRoot n x+liftRoot n y by linarith [recPos n]),← abs_mul,
        mul_comm,← sq_sub_sq,(h n x hx).2,(h n y hy).2,add_sub_add_right_eq_sub]
    rw [q]
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1 ≤ idx n*(liftRoot n x+liftRoot n y) by
        nlinarith [recMul n,idxPos n,recPos n]) (abs_nonneg (liftRoot n x-liftRoot n y))]
  · intro n x hx
    have k : √x ≤ liftRoot n x := sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr k)]
    nlinarith [(h n x hx).2,sq_sqrt hx.1,sqrt_nonneg x,recPos n]
  · intro t
    obtain ⟨K,p,u⟩ := Chapter03.p141_l24_corrected t
    obtain ⟨n,i⟩ := (idxTop.eventually (eventually_gt_atTop K)).exists
    have m := recUnit n
    have j := u (reciprocal n^2) ⟨sq_nonneg _,pow_le_one₀ m.1 m.2⟩ 0 (left_mem_Icc.mpr zero_le_one)
    rw [sqrt_sq m.1,sqrt_zero,sub_zero,sub_zero,abs_of_nonneg m.1,abs_of_nonneg (sq_nonneg _)] at j
    nlinarith [mul_lt_mul_of_pos_right i (sq_pos_of_pos (recPos n)),
      congrArg (fun t : ℝ => t*reciprocal n) (recMul n)]
abbrev LipschitzApproximationsToRoot := exercise_6_2_18_a
theorem exercise_6_2_18_b {F : ℕ → ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ n, Chapter03.SlopeBound (F n) S K) (w : PW F f S) : Chapter03.SlopeBound f S K :=
  fun x hx y hy => le_of_tendsto ((w x hx).sub (w y hy)).abs
    (Eventually.of_forall fun n => h n x hx y hy)
abbrev CommonLipschitzConstant := @exercise_6_2_18_b

end Lebl.BasicAnalysis1.Chapter06

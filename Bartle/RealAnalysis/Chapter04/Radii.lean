import Bartle.RealAnalysis.Chapter04.Limits

/-! §4.1.7 and exercises with explicit error controls. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Chapter03
variable {A : Set ℝ} {a b c x r K L : ℝ} {f : ℝ → ℝ}

theorem example_4_1_7_a (c b : ℝ) : Has univ c (fun _ => b) b ∧
    ∀ ε > 0, ∀ δ > 0, ∀ x : ℝ, |x-c| < δ → |b-b| < ε :=
  ⟨tendsto_const_nhds,fun _ he _ _ _ _ => by simpa⟩

theorem example_4_1_7_b (c : ℝ) : Has univ c (fun x => x) c :=
  radius.mpr fun ε he => ⟨ε,he,fun _ _ _ h => h⟩

theorem localBound (hr : 0 < r) (hk : 0 < K)
    (h : ∀ x ∈ A, x ≠ c → |x-c| < r → |f x-L| ≤ K*|x-c|) :
    Has A c f L := by
  apply radius.mpr
  intro ε he
  refine ⟨min r (ε/K),lt_min hr (div_pos he hk),?_⟩
  intro x hx hn e
  obtain ⟨u,v⟩ := lt_min_iff.mp e
  exact (h x hx hn u).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp v)

theorem p112_l20 (h : |x-c| < 1) :
    |x| ≤ |c|+1 ∧ |x+c| ≤ 2*|c|+1 ∧ |x^2-c^2| ≤ (2*|c|+1)*|x-c| := by
  have t := abs_add_le (x-c) c
  rw [sub_add_cancel] at t
  have e : |x+c| ≤ 2*|c|+1 := by linarith [abs_add_le x c]
  refine ⟨by linarith,e,?_⟩
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right e (abs_nonneg _)

theorem example_4_1_7_c (c : ℝ) : Has univ c (fun x => x^2) (c^2) :=
  localBound zero_lt_one (K := 2*|c|+1) (by positivity) fun _ _ _ h => (p112_l20 h).2.2

theorem p112_l76 (hc : 0 < c) (h : |x-c| < c/2) :
    c/2 < x ∧ x < 3*c/2 ∧ 0 < 1/(c*x) ∧ 1/(c*x) < 2/c^2 ∧
    |1/x-1/c| ≤ 2/c^2*|x-c| := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  have hx : 0 < x := by linarith
  have e : 1/(c*x) < 2/c^2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (show 0 < x-c/2 by linarith)]
  refine ⟨by linarith, by linarith, by positivity,e,?_⟩
  rw [show 1/x-1/c = 1/(c*x)*(c-x) by field_simp; ring, abs_mul,
    abs_of_pos (show 0 < 1/(c*x) by positivity), abs_sub_comm c x]
  exact mul_le_mul_of_nonneg_right e.le (abs_nonneg _)

theorem example_4_1_7_d (hc : 0 < c) : Has (Ioi 0) c (fun x => 1/x) (1/c) :=
  localBound (half_pos hc) (K := 2/c^2) (by positivity) fun _ _ _ h => (p112_l76 hc h).2.2.2.2

theorem p113_l25 (h : |x-2| < 1) :
    |(x^3-4)/(x^2+1)-4/5| = |5*x^2+6*x+12|/(5*(x^2+1))*|x-2| ∧
    |(x^3-4)/(x^2+1)-4/5| ≤ 15/2*|x-2| := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  have hp : 0 < x := by linarith
  have hd : 0 < 5*(x^2+1) := by positivity
  have e : (x^3-4)/(x^2+1)-4/5 = (5*x^2+6*x+12)/(5*(x^2+1))*(x-2) := by
    field_simp
    ring
  rw [e,abs_mul,abs_div,abs_of_pos hd,abs_of_pos (show 0 < 5*x^2+6*x+12 by positivity)]
  refine ⟨rfl,mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr ?_) (abs_nonneg _)⟩
  have h₁ : 5*x^2+6*x+12 ≤ 75 := by nlinarith
  have h₂ : 10 ≤ 5*(x^2+1) := by nlinarith
  linarith

theorem example_4_1_7_e : Has univ 2 (fun x => (x^3-4)/(x^2+1)) (4/5) :=
  localBound zero_lt_one (K := 15/2) (by norm_num) fun _ _ _ h => (p113_l25 h).2

theorem hint_4_1_1_a (h : |x-1| ≤ 1) : |x+1| ≤ 3 ∧ |x^2-1| ≤ 3*|x-1| := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have e : |x+1| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨e,?_⟩
  rw [show x^2-1 = (x+1)*(x-1) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right e (abs_nonneg _)

theorem exercise_4_1_1_a (h : |x-1| < 1/6) : |x^2-1| < 1/2 := by
  linarith [(hint_4_1_1_a (x := x) (by linarith)).2]

theorem exercise_4_1_1_b (h : |x-1| < 1/3000) : |x^2-1| < 1/10^(-3:ℤ) ∧
    |x^2-1| < 10^(-3:ℤ) := by
  have e := (hint_4_1_1_a (x := x) (by linarith)).2
  norm_num
  constructor <;> linarith

theorem exercise_4_1_1_c (n : ℕ) (hn : 0 < n) (h : |x-1| < (1/(n:ℝ))/3) :
    |x^2-1| < 1/(n:ℝ) := by
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have e : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [(hint_4_1_1_a (x := x) (by linarith)).2]

theorem hint_4_1_1_d (h : |x-1| < 1) : |x^3-1| ≤ 7*|x-1| := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  rw [show x^3-1 = (x^2+x+1)*(x-1) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith

theorem exercise_4_1_1_d (n : ℕ) (hn : 0 < n) (h : |x-1| < (1/(n:ℝ))/7) :
    |x^3-1| < 1/(n:ℝ) := by
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have e : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [hint_4_1_1_d (x := x) (by linarith)]

theorem hint_4_1_2_a (hx : 0 ≤ x) : |√x-2| = |x-4|/(√x+2) ∧ |√x-2| ≤ |x-4|/2 := by
  have hp := Real.sqrt_nonneg x
  have e : |√x-2|*(√x+2) = |x-4| := by
    rw [← abs_of_pos (show 0 < √x+2 by positivity),← abs_mul,
      show (√x-2)*(√x+2) = x-4 by nlinarith [Real.sq_sqrt hx]]
  exact ⟨(eq_div_iff (by positivity)).mpr e,by nlinarith [abs_nonneg (√x-2)]⟩

theorem exercise_4_1_2_a (h : |x-4| < 1) : |√x-2| < 1/2 := by
  linarith [(hint_4_1_2_a (x := x) (by linarith [(abs_lt.mp h).1])).2]

theorem exercise_4_1_2_b (h : |x-4| < 2*10^(-2:ℤ)) : |√x-2| < 10^(-2:ℤ) := by
  norm_num at h ⊢
  linarith [(hint_4_1_2_a (x := x) (by linarith [(abs_lt.mp h).1])).2]

theorem hint_4_1_5 (hx : x ∈ Ioo 0 a) (hc : c ∈ Ioo 0 a) :
    0 < x+c ∧ x+c < a+c ∧ a+c < 2*a ∧ |x^2-c^2| ≤ 2*a*|x-c| := by
  obtain ⟨l,u⟩ := hx
  obtain ⟨m,v⟩ := hc
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos l m)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem exercise_4_1_5 (ha : 0 < a) (hc : c ∈ Ioo 0 a) :
    (∀ x ∈ Ioo 0 a, |x^2-c^2| ≤ 2*a*|x-c|) ∧ Has (Ioo 0 a) c (fun x => x^2) (c^2) := by
  have H := fun x hx => (hint_4_1_5 (x := x) hx hc).2.2.2
  refine ⟨H,radius.mpr fun ε he => ⟨ε/(2*a),by positivity,?_⟩⟩
  intro x hx _ h
  exact (H x hx).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h)

theorem exercise_4_1_6 (_I : OrdConnected A) (_c : c ∈ A)
    (h : ∀ x ∈ A, |f x-L| ≤ K*|x-c|) : Has A c f L := by
  apply localBound zero_lt_one (K := |K|+1) (by positivity)
  intro x hx _ _
  exact (h x hx).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (abs_nonneg _))

theorem exercise_4_1_7 (c : ℝ) : Has univ c (fun x => x^3) (c^3) := (inputLim univ c).pow 3

theorem hint_4_1_8 (hc : 0 < c) (hx : 0 ≤ x) : |√x-√c| ≤ (1/√c)*|x-c| := by
  have e : |√x-√c|*(√x+√c) = |x-c| := by
    rw [← abs_of_pos (show 0 < √x+√c by positivity),← abs_mul,
      show (√x-√c)*(√x+√c) = x-c by nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hc.le]]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg x,abs_nonneg (√x-√c)]

theorem hint_4_1_8_zero {ε : ℝ} (he : 0 < ε) (hx : 0 ≤ x) (h : |x-0| < ε^2) :
    |√x-√0| < ε := by
  simp only [Real.sqrt_zero,sub_zero,abs_of_nonneg (Real.sqrt_nonneg x)]
  rw [sub_zero,abs_of_nonneg hx] at h
  nlinarith [Real.sq_sqrt hx]

theorem exercise_4_1_8 (hc : 0 ≤ c) : Has (Ici 0) c Real.sqrt (√c) := by
  apply radius.mpr
  intro ε he
  rcases hc.eq_or_lt with e|p
  · subst c
    exact ⟨ε^2,by positivity,fun x hx _ h => hint_4_1_8_zero he hx h⟩
  · refine ⟨ε*√c,by positivity,fun x hx _ h => (hint_4_1_8 p hx).trans_lt ?_⟩
    rwa [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)]

abbrev ConstantLimit := @example_4_1_7_a
abbrev IdentityLimit := @example_4_1_7_b
abbrev LocalSquareBound := @p112_l20
abbrev SquareLimit := @example_4_1_7_c
abbrev ReciprocalCoefficient := @p112_l76
abbrev PositiveReciprocal := @example_4_1_7_d
abbrev CubicQuotientEstimate := @p113_l25
abbrev CubicQuotientLimit := @example_4_1_7_e
abbrev SquareAtOneBound := @hint_4_1_1_a
abbrev HalfSquareTolerance := @exercise_4_1_1_a
abbrev DecimalSquareTolerance := @exercise_4_1_1_b
abbrev ReciprocalSquareTolerance := @exercise_4_1_1_c
abbrev CubeAtOneBound := @hint_4_1_1_d
abbrev ReciprocalCubeTolerance := @exercise_4_1_1_d
abbrev RootErrorAtFour := @hint_4_1_2_a
abbrev HalfRootTolerance := @exercise_4_1_2_a
abbrev DecimalRootTolerance := @exercise_4_1_2_b
abbrev IntervalSquareBound := @hint_4_1_5
abbrev IntervalSquareLimit := @exercise_4_1_5
abbrev LinearErrorTest := @exercise_4_1_6
abbrev CubeLimit := @exercise_4_1_7
abbrev RootErrorPositive := @hint_4_1_8
abbrev RootErrorZero := @hint_4_1_8_zero
abbrev RootLimit := @exercise_4_1_8

end
end Bartle.RealAnalysis.Chapter04

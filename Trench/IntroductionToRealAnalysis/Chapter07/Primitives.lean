import Trench.IntroductionToRealAnalysis.Chapter07.Solids
import Lebl.BasicAnalysis1.Chapter05.Fundamental

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Set Real Lebl.BasicAnalysis2.Chapter10
open Lebl.BasicAnalysis1.Chapter05 (Has RI area lemma_5_2_7 theorem_5_3_1 p188_l43)
open scoped Classical

variable {a b v : ℝ} {f g l h : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

lemma calcArea (P : ℝ → ℝ) (k : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt P (f t) t) (e : P b - P a = v)
    (pc : ContinuousOn P (Icc a b) := by fun_prop) : Has f a b v :=
  let r := lemma_5_2_7 k c
  ⟨r,(theorem_5_3_1 pc d r).trans e⟩

def twice (a b : ℝ) (l h : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (v : ℝ) :=
  (∀ x ∈ Icc a b, RI (F x) (l x) (h x)) ∧ Has (fun x => area (F x) (l x) (h x)) a b v

lemma rows (g : ℝ → ℝ) (r : ∀ x ∈ Icc a b, Has (F x) (l x) (h x) (g x))
    (s : Has g a b v) : twice a b l h F v := by
  obtain ⟨p,e⟩ := p188_l43 s.1 (g := fun x => area (F x) (l x) (h x))
    (fun x hx => (r x hx).2.symm)
  exact ⟨fun x hx => (r x hx).1,p,e.trans s.2⟩

abbrev region (a b : ℝ) (l h : ℝ → ℝ) :=
  column (segmentBox a b) (fun x => l (x 0)) (fun x => h (x 0))
abbrev onPair (F : ℝ → ℝ → ℝ) (x : X (Fin 1 ⊕ Fin 1)) :=
  F (x (.inl 0)) (x (.inr 0))
def double (a b : ℝ) (l h : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (v : ℝ) :=
  twice a b l h F v ∧ OnRegion (region a b l h) (onPair F) ∧
  RegionInt (region a b l h) (onPair F) = v

lemma doubleOfRows (p : ContinuousOn l (Icc a b)) (q : ContinuousOn h (Icc a b))
    (c : ContinuousOn (onPair F) (region a b l h)) (r : twice a b l h F v) :
    double a b l h F v := by
  let g := fun x => area (F x) (l x) (h x)
  obtain ⟨_,_,i,e⟩ := p091_l07 r.2.1.1 g
  refine ⟨r,columnValue (f := fun x => g (x 0)) ?_ ?_ c ?_ (i.mpr r.2.1) (e.trans r.2.2)⟩
  · exact p.comp (continuous_apply 0).continuousOn fun _ k => segmentMem.mp k
  · exact q.comp (continuous_apply 0).continuousOn fun _ k => segmentMem.mp k
  exact fun _ k => ⟨r.1 _ (segmentMem.mp k),rfl⟩

lemma affine (p : a ≤ b) (m n : ℝ) :
    Has (fun t => m*t+n) a b (m*(b^2-a^2)/2+n*(b-a)) := by
  refine calcArea (fun t => m*t^2/2+n*t) p (by fun_prop) ?_ (by ring)
  intro t _
  convert! ((((hasDerivAt_id' t).pow 2).const_mul m).div_const 2).add
    ((hasDerivAt_id' t).const_mul n) using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def] <;> ring

lemma constant (k : a ≤ b) (z : ℝ) : Has (fun _ => z) a b (z*(b-a)) :=
  Lebl.BasicAnalysis1.Chapter05.example_5_1_11 k z

lemma power (p : a ≤ b) (m : ℝ) (n : ℕ) :
    Has (fun t => m*t^n) a b (m*(b^(n+1)-a^(n+1))/(n+1)) := by
  refine calcArea (fun t => m*t^(n+1)/(n+1)) p (by fun_prop) ?_ (by ring)
  intro t _
  convert! (((hasDerivAt_id' t).pow (n+1)).const_mul m).div_const ((n:ℝ)+1) using 1
  all_goals norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def] <;> field_simp

theorem example_7_2_1 :
    twice 1 2 (fun _ => 0) (fun _ => 1) (fun y x => x+y) 2 ∧
    twice 0 1 (fun _ => 1) (fun _ => 2) (fun x y => x+y) 2 := by
  constructor
  · refine rows (fun y => y+1/2) ?_ ?_
    · intro y _; convert affine (show (0:ℝ) ≤ 1 by norm_num) 1 y using 1 <;> simp <;> ring
    convert affine (show (1:ℝ) ≤ 2 by norm_num) 1 (1/2) using 1 <;> simp <;> ring
  refine rows (fun x => x+3/2) ?_ ?_
  · intro x _
    convert affine (show (1:ℝ) ≤ 2 by norm_num) 1 x using 1 <;> try funext y
    all_goals ring
  convert affine (show (0:ℝ) ≤ 1 by norm_num) 1 (3/2) using 1 <;> simp <;> ring

theorem example_7_2_2 :
    double 1 2 (fun _ => 0) (fun _ => 1) (fun y x => x+y) 2 ∧
    double 0 1 (fun _ => 1) (fun _ => 2) (fun x y => x+y) 2 :=
  ⟨doubleOfRows continuousOn_const continuousOn_const (by unfold onPair; fun_prop) example_7_2_1.1,
    doubleOfRows continuousOn_const continuousOn_const (by unfold onPair; fun_prop) example_7_2_1.2⟩

theorem exercise_7_2_1_a : twice 0 2 (fun _ => -1) (fun _ => 1) (fun y x => x+3*y) 12 := by
  refine rows (fun y => 6*y) ?_ ?_
  · intro y _
    convert affine (show (-1:ℝ) ≤ 1 by norm_num) 1 (3*y) using 1 <;> simp <;> ring
  convert affine (show (0:ℝ) ≤ 2 by norm_num) 6 0 using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def]

theorem exercise_7_2_1_b : twice 1 2 (fun _ => 0) (fun _ => 1) (fun x y => x^3+y^4) (79/20) := by
  refine rows (fun x => x^3+1/5) ?_ ?_
  · intro x _
    refine calcArea (fun y => x^3*y+y^5/5) zero_le_one (by fun_prop) ?_ (by ring)
    intro y _
    convert! ((hasDerivAt_id' y).const_mul (x^3)).add (((hasDerivAt_id' y).pow 5).div_const 5)
      using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def] <;> ring
  refine calcArea (fun x => x^4/4+x/5) (by norm_num) (by fun_prop) ?_ (by norm_num)
  intro x _
  convert! (((hasDerivAt_id' x).pow 4).div_const 4).add ((hasDerivAt_id' x).div_const 5)
    using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def] <;> ring

theorem exercise_7_2_1_c :
    (∀ x ∈ Icc (π/2) (2*π), RI (fun y => sin (x*y)) 1 2) ∧
    Has (fun x => x*area (fun y => sin (x*y)) 1 2) (π/2) (2*π) (-1) := by
  have l : Has (fun x => cos x-cos (2*x)) (π/2) (2*π) (-1) := by
    refine calcArea (fun x => sin x-sin (2*x)/2) (by linarith [pi_pos]) (by fun_prop) ?_ ?_
    · intro x _
      convert! (hasDerivAt_sin x).sub (((hasDerivAt_id' x).const_mul 2).sin.div_const 2)
        using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def] <;> ring
    rw [sin_two_pi,sin_pi_div_two,show 2*(π/2) = π by ring,sin_pi,sin_two_mul,sin_two_pi]
    ring
  refine ⟨fun x _ => lemma_5_2_7 (by norm_num) (by fun_prop),?_⟩
  rw [← l.2]
  apply p188_l43 l.1
  intro x hx
  have p : x ≠ 0 := by linarith [hx.1,pi_pos]
  have v : Has (fun y => sin (x*y)) 1 2 ((cos x-cos (2*x))/x) := by
    refine calcArea (fun y => -cos (x*y)/x) (by norm_num) (by fun_prop) ?_
      (by rw [mul_one,mul_comm x 2]; ring)
    intro y _
    convert! (((hasDerivAt_id' y).const_mul x).cos.neg.div_const x) using 1
    all_goals simp [Pi.neg_def,Pi.div_def,Pi.mul_def] <;> field_simp <;> ring
  dsimp only; erw [v.2,mul_div_cancel₀ _ p]

theorem exercise_7_2_1_d :
    (∀ y ∈ Icc 0 (log 2), RI (fun x => x*exp (x^2*y)) 0 1) ∧
    Has (fun y => y*area (fun x => x*exp (x^2*y)) 0 1) 0 (log 2) ((1-log 2)/2) := by
  have l : Has (fun y => (exp y-1)/2) 0 (log 2) ((1-log 2)/2) := by
    refine calcArea (fun y => (exp y-y)/2) (log_nonneg (by norm_num)) (by fun_prop) ?_
      (by rw [exp_log (by norm_num : (0:ℝ) < 2),exp_zero]; ring)
    intro y _
    exact ((hasDerivAt_exp y).sub (hasDerivAt_id' y)).div_const 2
  refine ⟨fun _ _ => lemma_5_2_7 zero_le_one (by fun_prop),?_⟩
  rw [← l.2]
  apply p188_l43 l.1
  intro y _
  by_cases p : y = 0
  · simp [p]
  have v : Has (fun x => x*exp (x^2*y)) 0 1 ((exp y-1)/2/y) := by
    refine calcArea (fun x => exp (x^2*y)/2/y) zero_le_one (by fun_prop) ?_ (by simp; ring)
    intro x _
    convert! (((((hasDerivAt_id' x).pow 2).mul_const y).exp.div_const 2).div_const y)
      using 1 <;> norm_num [Pi.add_def,Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.neg_def] <;> field_simp <;> ring
  dsimp only; erw [v.2,mul_div_cancel₀ _ p]

theorem exercise_7_2_5_a :
    double 0 1 (fun _ => 1) (fun _ => 2) (fun x y => x*y+1) (7/4) := by
  apply doubleOfRows continuousOn_const continuousOn_const (by unfold onPair; fun_prop)
  refine rows (fun x => 3/2*x+1) ?_ ?_
  · intro x _; convert affine (show (1:ℝ) ≤ 2 by norm_num) x 1 using 1; ring
  convert affine zero_le_one (3/2) 1 using 1; norm_num

theorem exercise_7_2_5_b :
    double 1 3 (fun _ => 1) (fun _ => 2) (fun x y => 2*x+3*y) 17 := by
  apply doubleOfRows continuousOn_const continuousOn_const (by unfold onPair; fun_prop)
  refine rows (fun x => 2*x+9/2) ?_ ?_
  · intro x _; convert affine (show (1:ℝ) ≤ 2 by norm_num) 3 (2*x) using 1 <;> try funext t
    all_goals ring
  convert affine (show (1:ℝ) ≤ 3 by norm_num) 2 (9/2) using 1; norm_num

abbrev TwoAffineOrders := @example_7_2_1 -- 473:37-114
abbrev JointAffineValue := @example_7_2_2 -- 476:31-111
abbrev SymmetricFirstInterval := @exercise_7_2_1_a -- 490:12-20
abbrev CubicPlusQuartic := @exercise_7_2_1_b -- 490:21-27
abbrev CancelFrequencyWeight := @exercise_7_2_1_c -- 490:28-34
abbrev CancelExponentialParameter := @exercise_7_2_1_d -- 490:35-41
abbrev BilinearRectangle := @exercise_7_2_5_a -- 491:25-31
abbrev WeightedLinearRectangle := @exercise_7_2_5_b -- 491:32-36
end Trench.IntroductionToRealAnalysis.Chapter07

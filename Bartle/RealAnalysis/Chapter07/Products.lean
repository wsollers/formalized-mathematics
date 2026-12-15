import Bartle.RealAnalysis.Chapter07.NullSets
import Bartle.RealAnalysis.Chapter06.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Filter MeasureTheory Real
variable {a b c d t M : ℝ} {f g F G : ℝ → ℝ}

theorem theorem_7_3_14 (l : a < b) (r : R f a b) (m : MapsTo f (Icc a b) (Icc c d))
    (C : ContinuousOn g (Icc c d)) : R (g ∘ f) a b := by
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  apply (theorem_7_3_12 l ⟨|K|+1,by positivity,fun x i =>
    (show |g (f x)| ≤ K by simpa using h _ (m i)).trans (by linarith [le_abs_self K])⟩).mpr
  apply p226_l72 ((theorem_7_3_12 l (theorem_7_1_5 l r)).mp r)
  exact fun x hx => ⟨hx.1,fun H => hx.2 ((C _ (m hx.1)).comp H m)⟩

theorem theorem_7_3_15 (l : a < b) (r : R f a b) :
    R (fun x => |f x|) a b ∧ |J f a b| ≤ J (fun x => |f x|) a b ∧
      ∀ M : ℝ, (∀ x ∈ Icc a b, |f x| ≤ M) → J (fun x => |f x|) a b ≤ M*(b-a) := by
  obtain ⟨K,_,B⟩ := theorem_7_1_5 l r
  have u := theorem_7_3_14 l r (c := -K) (d := K) (fun x i => abs_le.mp (B x i))
    continuous_abs.continuousOn
  have H := value l u
  refine ⟨u,abs_le.mpr ⟨?_,theorem_7_1_4_c l (value l r) H fun x _ => le_abs_self _⟩,
    fun N A => theorem_7_1_4_c l H (example_7_1_3_a N a b) A⟩
  have T := theorem_7_1_4_c l (theorem_7_1_4_a (value l r) (-1)) H
    (fun x _ => by simpa using neg_le_abs (f x))
  change (-1) * J f a b ≤ J (fun x => |f x|) a b at T
  linarith

theorem p228_l31 (x y : ℝ) : x*y = ((x+y)^2-x^2-y^2)/2 := by ring
theorem theorem_7_3_16 (l : a < b) (r : R f a b) (s : R g a b) : R (fun x => f x*g x) a b := by
  obtain ⟨⟨M,p,B⟩,h⟩ := regular l r
  obtain ⟨⟨N,q,C⟩,k⟩ := regular l s
  refine ⟨_,regularHasR l ⟨⟨M*N,mul_pos p q,fun x hx => ?_⟩,?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (B x hx) (C x hx) (abs_nonneg _) p.le
  filter_upwards [h,k] with x i j using fun hx => (i hx).mul (j hx)

theorem theorem_7_3_17 (l : a < b) (D : Relative F f (Icc a b)) (E : Relative G g (Icc a b))
    (r : R f a b) (s : R g a b) :
    R (fun x => F x*g x) a b ∧ R (fun x => f x*G x) a b ∧
    J (fun x => F x*g x) a b = F b*G b-F a*G a-J (fun x => f x*G x) a b := by
  have H := theorem_7_3_16 l (theorem_7_2_6 l fun x i => (D x i).continuousWithinAt) s
  have K := theorem_7_3_16 l r (theorem_7_2_6 l fun x i => (E x i).continuousWithinAt)
  have T := exercise_7_3_1 (F := fun x => F x*G x) l finite_empty
    (fun x i => ((D x i).mul (E x i)).continuousWithinAt)
    (fun x i _ => (D x i).mul (E x i)) ⟨_,theorem_7_1_4_b (value l K) (value l H)⟩
  have A := HasR.val l (theorem_7_1_4_b (value l K) (value l H))
  exact ⟨H,K,by linarith⟩

theorem p229_l03 (l : a < b) (C : ContinuousOn f (Icc a b)) (D : ContinuousOn g (Icc a b)) :
    J (fun x => J f a x*g x) a b = J f a b*J g a b-J (fun x => f x*J g a x) a b := by
  simpa [J] using (theorem_7_3_17 l (theorem_7_3_6 l C) (theorem_7_3_6 l D)
    (theorem_7_2_6 l C) (theorem_7_2_6 l D)).2.2

theorem p229_l24_counterexample :
    J (fun _ => (1:ℝ)-0) 0 1 ≠ J (fun t => 1-t) 0 1 := by
  change J (fun _ => (1:ℝ)-0) 0 1 ≠ J (fun t => 1-id t) 0 1
  rw [HasR.val zero_lt_one (example_7_1_3_a (1-0) 0 1),
    HasR.val zero_lt_one ((example_7_1_3_a 1 0 1).sub (example_7_3_2_a zero_lt_one))]
  norm_num

theorem p229_l24_corrected (n : ℕ) (b x : ℝ) :
    HasDerivAt (fun t => (b-t)^(n+1)) (-((n:ℝ)+1)*(b-x)^n) x := by
  convert ((hasDerivAt_id' x).const_sub b).pow (n+1) using 1 <;> first | rfl | (simp; ring)

theorem theorem_7_3_18 (l : a < b) {D : Jet} {n : ℕ} (h : p196_l03 D (n+1) (Icc a b))
    (r : R (D (n+1)) a b) :
    D 0 b = p196_l21 D n a b + 1/n.factorial*J (fun x => D (n+1) x*(b-x)^n) a b := by
  induction n with
  | zero =>
    have E := exercise_7_3_1 l finite_empty (fun x i => (h 0 (by decide) x i).continuousWithinAt)
      (fun x i _ => h 0 (by decide) x i) r
    simp [p196_l21,E]
  | succ n ih =>
    have A := h (n+1) (by omega)
    have C := theorem_7_2_6 l (fun x i => (A x i).continuousWithinAt)
    have k := ih (fun i hi => h i (by omega)) C
    let g x := -((n:ℝ)+1)*(b-x)^n
    have P : R (fun x => (b-x)^n) a b := theorem_7_2_6 l (by fun_prop)
    have H := (theorem_7_3_17 l A
      (G := fun x => (b-x)^(n+1)) (g := g)
      (fun x _ => (p229_l24_corrected n b x).hasDerivWithinAt)
      r (theorem_7_2_6 l (by unfold g; fun_prop))).2.2
    have V := HasR.val l ((theorem_7_1_4_a (value l (theorem_7_3_16 l C P)) (-((n:ℝ)+1))).congr
      (g := fun x => D (n+1) x*g x) (by intro x _; unfold g; ring))
    rw [V,sub_self,zero_pow (Nat.succ_ne_zero n),mul_zero] at H
    rw [k,p196_l21,p196_l21,Finset.sum_range_succ (n := n+1),Nat.factorial_succ]
    push_cast
    have p : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp; linarith only [H]

abbrev energy (f : ℝ → ℝ) (a b : ℝ) := J (fun x => (f x)^2) a b
theorem squareR (l : a < b) (r : R f a b) : R (fun x => f x^2) a b := by
  simpa only [sq] using theorem_7_3_16 l r r
theorem squarePos (l : a < b) (r : R f a b) : 0 ≤ energy f a b := by
  simpa using theorem_7_1_4_c l (example_7_1_3_a 0 a b) (value l (squareR l r)) fun x _ => sq_nonneg _

theorem exercise_7_3_21_a (l : a < b) (r : R f a b) (s : R g a b) (t : ℝ) :
    0 ≤ energy (fun x => t*f x+g x) a b ∧ 0 ≤ energy (fun x => t*f x-g x) a b :=
  ⟨squarePos l ⟨_,theorem_7_1_4_b (theorem_7_1_4_a (value l r) t) (value l s)⟩,
    squarePos l ⟨_,(theorem_7_1_4_a (value l r) t).sub (value l s)⟩⟩

theorem hint_7_3_21_b (l : a < b) (r : R f a b) (s : R g a b) (t : ℝ) :
    |2*t*J (fun x => f x*g x) a b| ≤ t^2*energy f a b+energy g a b := by
  have H := theorem_7_1_4_b (theorem_7_1_4_a (value l (squareR l r)) (t^2)) (value l (squareR l s))
  have T := theorem_7_1_4_a (value l (theorem_7_3_16 l r s)) (2*t)
  have A := exercise_7_3_21_a l r s t
  unfold energy at *
  rw [HasR.val l ((theorem_7_1_4_b H T).congr (g := fun x => (t*f x+g x)^2)
    (by intro x _; ring)),HasR.val l ((H.sub T).congr (g := fun x => (t*f x-g x)^2)
    (by intro x _; ring))] at A
  rw [abs_le]; constructor <;> linarith

theorem exercise_7_3_21_b (l : a < b) (r : R f a b) (s : R g a b) (p : 0 < t) :
    2*|J (fun x => f x*g x) a b| ≤ t*energy f a b+1/t*energy g a b := by
  have H := hint_7_3_21_b l r s t
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*t)] at H
  field_simp; nlinarith

theorem exercise_7_3_21_c (l : a < b) (r : R f a b) (s : R g a b) (h : energy f a b = 0) :
    J (fun x => f x*g x) a b = 0 := by
  have H := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := (0:ℝ))).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (energy g a b)))
    ((eventually_gt_atTop (0:ℝ)).mono fun t p => by
      simpa [one_div,h] using exercise_7_3_21_b l r s p)
  exact abs_nonpos_iff.mp (by linarith)

theorem hint_7_3_21_d (l : a < b) (r : R f a b) (s : R g a b) :
    |J (fun x => f x*g x) a b|^2 ≤ energy f a b*energy g a b := by
  rcases (squarePos l r).eq_or_lt with p|p
  · rw [exercise_7_3_21_c l r s p.symm,← p]; norm_num
  rcases (squarePos l s).eq_or_lt with q|q
  · simp_rw [mul_comm (f _) (g _)]
    rw [exercise_7_3_21_c l s r q.symm,← q]; norm_num
  let t := √(energy g a b/energy f a b)
  have z : 0 < t := by unfold t; positivity
  have e : t^2*energy f a b = energy g a b := by
    unfold t; rw [sq_sqrt (by positivity)]; field_simp
  have H := hint_7_3_21_b l r s t
  rw [abs_mul,abs_of_pos (show 0 < 2*t by positivity)] at H
  have K := le_of_mul_le_mul_left (show t*|J (fun x => f x*g x) a b| ≤ t*(t*energy f a b)
    by nlinarith) z
  calc
    _ ≤ (t*energy f a b)^2 := by gcongr
    _ = _ := by rw [mul_pow, sq (energy f a b),← mul_assoc,e,mul_comm]

theorem exercise_7_3_21_d (l : a < b) (r : R f a b) (s : R g a b) :
    |J (fun x => f x*g x) a b|^2 ≤ J (fun x => |f x*g x|) a b ^ 2 ∧
    J (fun x => |f x*g x|) a b ^ 2 ≤ energy f a b*energy g a b := by
  constructor
  · gcongr; exact (theorem_7_3_15 l (theorem_7_3_16 l r s)).2.1
  simpa only [energy,← abs_mul,sq_abs] using hint_7_3_21_d l
    (theorem_7_3_15 l r).1 (theorem_7_3_15 l s).1

abbrev RiemannContinuousPostcomposition := @theorem_7_3_14
abbrev AbsoluteIntegralBounds := @theorem_7_3_15
abbrev RiemannProduct := @theorem_7_3_16
abbrev ProductViaSquares := @p228_l31
abbrev RiemannParts := @theorem_7_3_17
abbrev PrimitiveParts := @p229_l03
abbrev IntegralTaylorRemainder := @theorem_7_3_18
abbrev ConstantKernelFailure := @p229_l24_counterexample
abbrev VariableKernelDerivative := @p229_l24_corrected
abbrev IntegralSquarePositivity := @exercise_7_3_21_a
abbrev IntegralYoungBound := @exercise_7_3_21_b
abbrev ZeroEnergyProduct := @exercise_7_3_21_c
abbrev IntegralSchwarzChain := @exercise_7_3_21_d
abbrev QuadraticCrossTermBound := @hint_7_3_21_b
abbrev OptimizeEnergyRatio := @hint_7_3_21_d

end
end Bartle.RealAnalysis.Chapter07

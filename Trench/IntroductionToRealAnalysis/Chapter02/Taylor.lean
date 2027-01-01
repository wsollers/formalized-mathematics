import Trench.IntroductionToRealAnalysis.Chapter02.Indeterminate
import Trench.IntroductionToRealAnalysis.Chapter02.DerivativeExercises
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! §2.5. Only lower derivatives need to exist in a neighborhood. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology
variable {n k : ℕ} {a x : ℝ} {f g : ℝ → ℝ}

-- @107:35-39 PolynomialInDisplacement
def p107_l35 (c : ℕ → ℝ) (n : ℕ) (a x : ℝ) :=
  ∑ j ∈ Finset.range (n+1), c j*(x-a)^j

-- @107:40-48 DegreeWithBottom
abbrev p107_l40 (p : Polynomial ℝ) : WithBot ℕ := p.degree

open Polynomial in
def shiftedPolynomial (c : ℕ → ℝ) (n : ℕ) (a : ℝ) :=
  ∑ j ∈ Finset.range (n+1), C (c j)*(X-C a)^j

-- @107:41-48 DegreeOfDisplacedExpansion
open Polynomial in
theorem p107_l41 (c : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    (∀ x, (shiftedPolynomial c n a).eval x = p107_l35 c n a x) ∧
    p107_l40 (shiftedPolynomial c n a) ≤ n ∧
    (p107_l40 (shiftedPolynomial c n a) = n ↔ c n ≠ 0) ∧
    (p107_l40 (shiftedPolynomial c n a) = ⊥ ↔ shiftedPolynomial c n a = 0) := by
  have top (k : ℕ) (e : c k ≠ 0) : (C (c k)*(X-C a)^k).degree = (k : WithBot ℕ) := by
    rw [degree_C_mul e,degree_pow,degree_X_sub_C,nsmul_one]
  have term (k : ℕ) : (C (c k)*(X-C a)^k).degree ≤ (k : WithBot ℕ) := by
    by_cases e : c k = 0
    · simp [e]
    exact (top k e).le
  have bound (k : ℕ) :
      (∑ j ∈ Finset.range k, C (c j)*(X-C a)^j).degree < (k : WithBot ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (degree_add_le _ _).trans_lt
        ((max_le ih.le (term k)).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)))
  refine ⟨fun x => by simp [shiftedPolynomial,eval_finsetSum,p107_l35],?_,?_,degree_eq_bot⟩
  · unfold p107_l40 shiftedPolynomial
    rw [Finset.sum_range_succ]
    exact (degree_add_le _ _).trans (max_le (bound n).le (term n))
  · unfold p107_l40 shiftedPolynomial
    rw [Finset.sum_range_succ]
    by_cases e : c n = 0
    · simp [e,(bound n).ne]
    rw [degree_add_eq_right_of_degree_lt ((bound n).trans_eq (top n e).symm),top n e]
    exact iff_of_true rfl e

-- @108:19-52 TaylorAtPoint
abbrev p108_l19 (f : ℝ → ℝ) (n : ℕ) (a : ℝ) := taylorWithinEval f n univ a

def jet (f : ℝ → ℝ) (a : ℝ) (k : ℕ) := iteratedDeriv k f a / (k.factorial:ℝ)

-- @108:27-51 CoefficientsAndMatchingDerivatives
theorem p108_l27 (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    p108_l19 f n a = p107_l35 (jet f a) n a ∧
    (∀ k ≤ n, iteratedDeriv k (p108_l19 f n a) a = iteratedDeriv k f a) ∧
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ x, p.eval x = p108_l19 f n a x := by
  have e : p108_l19 f n a = p107_l35 (jet f a) n a := funext (RealFunctions.taylorSum f n a)
  have p := p107_l41 (jet f a) n a
  refine ⟨e,fun k hk => ?_,_,Polynomial.natDegree_le_iff_degree_le.mpr p.2.1,
    fun x => (p.1 x).trans (congrFun e x).symm⟩
  rw [e]; change iteratedDeriv k (fun x => ∑ j ∈ Finset.range (n+1), jet f a j*(x-a)^j) a = _
  rw [iteratedDeriv_fun_sum fun _ _ => by fun_prop,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)) fun j _ h => ?_]
  all_goals
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const k (fun x : ℝ => x^_) a]
    dsimp only
    rw [sub_self,iteratedDeriv_fun_pow_zero]
  · rw [if_pos rfl,jet,div_mul_cancel₀ _ (by positivity)]
  · rw [if_neg h.symm,Nat.cast_zero,mul_zero]

theorem pointFirst (h : p082_l40 (n+1) f a) : DifferentiableAt ℝ f a := by
  induction n with
  | zero => simpa using h.2
  | succ n ih => exact ih h.1.self_of_nhds

theorem pointShift (h : p082_l40 (n+1) f a) : p082_l40 n (deriv f) a := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    exact ⟨h.1.mono fun _ hx => ih hx,by simpa only [iteratedDeriv_succ'] using h.2⟩

theorem pointOfTower (d : ∀ k < n, Differentiable ℝ (iteratedDeriv k f)) :
    p082_l40 n f a := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    exact ⟨Eventually.of_forall fun _ => ih (fun k hk => d k (by omega)), d n (by omega) a⟩

theorem expansionStep (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    p108_l19 f (n+1) a x = p108_l19 f n a x + jet f a (n+1)*(x-a)^(n+1) := by
  rw [(p108_l27 ..).1,(p108_l27 f n a).1,p107_l35,Finset.sum_range_succ]
  rfl

theorem firstCoefficient (h : p082_l40 (n+1) f a) :
    Tendsto (fun x => (f x-p108_l19 f n a x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 (jet f a (n+1))) := by
  induction n generalizing f with
  | zero =>
    simpa [p108_l19,jet,show slope f a = (fun x => (f x-f a)/(x-a)) from funext fun x => slope_def_field f a x] using
      hasDerivAt_iff_tendsto_slope.mp (pointFirst h).hasDerivAt
  | succ n ih =>
    have d := pointFirst h
    have p (x : ℝ) : HasDerivAt (p108_l19 f (n+1) a) (p108_l19 (deriv f) n a x) x := by
      simpa only [p108_l19,derivWithin_univ] using
        (hasDerivAt_taylorWithinEval_succ (s := univ) (x₀ := a) (x := x) f n)
    have c := (d.continuousAt.sub (p a).continuousAt).tendsto
    have b := ((approach a).sub_const a).pow (n+1+1)
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => deriv f x-p108_l19 (deriv f) n a x)
      (g' := fun x => ((n:ℝ)+2)*(x-a)^(n+1)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [h.1.filter_mono nhdsWithin_le_nhds] with x hx
      exact (pointFirst hx).hasDerivAt.fun_sub (p x)
    · refine Eventually.of_forall fun x => ?_
      exact (((hasDerivAt_id' x).sub_const a).pow (n+1+1)).congr_deriv (by push_cast; ring)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
      exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hx))
    · simpa [p108_l19,Pi.sub_def] using! c.mono_left (nhdsWithin_le_nhds (s := ({a} : Set ℝ)ᶜ))
    · simpa using b
    · have v := (ih (pointShift h)).div_const ((n:ℝ)+2)
      have e : jet (deriv f) a (n+1) / ((n:ℝ)+2) = jet f a (n+1+1) := by
        unfold jet
        rw [iteratedDeriv_succ' (n := n+1),Nat.factorial_succ (n+1)]
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]; ring
      rw [e] at v
      exact v.congr' (Eventually.of_forall fun x => by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

-- @108:54-109:45 PeanoRemainderAtOnePoint
theorem theorem_2_5_1 (h : p082_l40 (n+1) f a) :
    Tendsto (fun x => (f x-p108_l19 f (n+1) a x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 0) := by
  have t := (firstCoefficient h).sub_const (jet f a (n+1))
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
  rw [expansionStep]; field_simp [sub_ne_zero.mpr hx]; ring

-- @107:49-108:18 TangentAsFirstTaylorPolynomial
theorem p107_l49 (d : DifferentiableAt ℝ f a) :
    p108_l19 f 1 a = (fun x => f a+deriv f a*(x-a)) ∧
    Tendsto (fun x => (f x-p108_l19 f 1 a x)/(x-a)) (𝓝[≠] a) (𝓝 0) := by
  refine ⟨funext fun x => by rw [expansionStep]; simp [p108_l19,jet],?_⟩
  simpa using theorem_2_5_1 (n := 0) (f := f) (a := a)
    ⟨Eventually.of_forall fun _ => trivial, by simpa using d⟩

-- @110:3-16 NormalizedError
def p110_l03 (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) := (f x-p108_l19 f n a x)/(x-a)^n

-- @109:61-72 CenteredTaylorError
theorem lemma_2_5_2 (h : p082_l40 (n+1) f a) :
    ContinuousAt (p110_l03 f (n+1) a) a ∧ p110_l03 f (n+1) a a = 0 ∧
    ∀ x, f x = p108_l19 f (n+1) a x + p110_l03 f (n+1) a x*(x-a)^(n+1) := by
  have z : p110_l03 f (n+1) a a = 0 := by simp [p110_l03,p108_l19]
  refine ⟨continuousAt_iff_punctured_nhds.mpr (z.symm ▸ theorem_2_5_1 h),z,fun x => ?_⟩
  by_cases hx : x = a
  · simp [hx,p108_l19]
  · unfold p110_l03; rw [div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hx))]; ring

-- @116:29-43 DerivativeOfNormalizedError
theorem exercise_2_5_2 (h : p082_l40 (n+1) f a) :
    HasDerivAt (p110_l03 f n a) (jet f a (n+1)) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (firstCoefficient h).congr' (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field,p110_l03,p108_l19,taylorWithinEval_self,sub_self,
    pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring

-- @116:45-52 ReadOffAffineApproximation
theorem exercise_2_5_3_a_corrected {u v : ℝ} (c : ContinuousAt f a)
    (h : Tendsto (fun x => (f x-u-v*(x-a))/(x-a)) (𝓝[≠] a) (𝓝 0)) :
    u = f a ∧ HasDerivAt f v a := by
  have s := (approach a).sub_const a
  have q := h.mul s
  have t : Tendsto (fun x => f x-u-v*(x-a)) (𝓝[≠] a) (𝓝 0) := by
    rw [zero_mul] at q
    refine q.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have w := tendsto_nhds_unique t
    (((continuousAt_iff_punctured_nhds.mp c).sub_const u).sub (s.const_mul v))
  have e : u = f a := by simpa [eq_comm,sub_eq_zero] using w
  refine ⟨e,exercise_2_3_1.mpr ?_⟩
  simpa only [p084_l21,e,sub_add_eq_sub_sub] using h

theorem vanishCoefficients {u : ℕ → ℝ}
    (h : Tendsto (fun x => p107_l35 u n a x/(x-a)^n) (𝓝[≠] a) (𝓝 0)) :
    ∀ j ≤ n, u j = 0 := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    have v : Tendsto (fun _ : ℝ => u 0) (𝓝[≠] a) (𝓝 0) := by simpa [p107_l35] using h
    exact tendsto_nhds_unique tendsto_const_nhds v
  | succ n ih =>
    have t := (h.sub_const (u (n+1))).mul ((approach a).sub_const a)
    have l : Tendsto (fun x => p107_l35 u n a x/(x-a)^n) (𝓝[≠] a) (𝓝 0) := by
      rw [sub_self,mul_zero] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
      unfold p107_l35; rw [Finset.sum_range_succ _ (n+1)]
      field_simp [sub_ne_zero.mpr hx]; ring
    have z := ih l
    intro j hj
    rcases hj.eq_or_lt with e|e
    · subst j
      have w : ∀ x, p107_l35 u n a x = 0 :=
        fun _ => Finset.sum_eq_zero fun k hk => by rw [z k (Nat.le_of_lt_succ
          (Finset.mem_range.mp hk)),zero_mul]
      apply tendsto_nhds_unique (f := fun x => p107_l35 u (n+1) a x/(x-a)^(n+1)) _ h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
      unfold p107_l35 at w ⊢
      rw [Finset.sum_range_succ,w,zero_add,mul_div_cancel_right₀ _ (pow_ne_zero _
        (sub_ne_zero.mpr hx))]
    · exact z j (Nat.le_of_lt_succ e)

-- @117:41-49 NoInvisiblePolynomial
abbrev exercise_2_5_8_a := @vanishCoefficients

-- @118:3-17 UniqueTaylorExpansion
theorem exercise_2_5_8_b {u : ℕ → ℝ} (d : p082_l40 (n+1) f a)
    (h : Tendsto (fun x => (f x-p107_l35 u (n+1) a x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 0)) :
    ∀ j ≤ n+1, u j = jet f a j := by
  have v := (theorem_2_5_1 d).sub h
  rw [sub_self] at v
  have t : Tendsto (fun x => p107_l35 (fun j => u j-jet f a j) (n+1) a x/(x-a)^(n+1))
      (𝓝[≠] a) (𝓝 0) := by
    apply v.congr' (Eventually.of_forall fun x => ?_)
    rw [(p108_l27 ..).1]
    simp only [p107_l35,sub_mul,Finset.sum_sub_distrib]
    ring
  exact fun j hj => sub_eq_zero.mp (vanishCoefficients t j hj)

-- @109:46-59 UniquenessOfPolynomialContact
theorem p109_l46 {u : ℕ → ℝ} (d : p082_l40 (n+1) f a)
    (h : Tendsto (fun x => (f x-p107_l35 u (n+1) a x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 0)) :
    p107_l35 u (n+1) a = p108_l19 f (n+1) a := by
  rw [(p108_l27 ..).1]
  funext x
  exact Finset.sum_congr rfl fun j hj =>
    congrArg (fun v => v * (x-a)^j) (exercise_2_5_8_b d h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

-- @118:18-25 EqualJetsByComparison
theorem exercise_2_5_9 (df : p082_l40 (n+1) f a) (dg : p082_l40 (n+1) g a)
    (h : Tendsto (fun x => (f x-g x)/(x-a)^(n+1)) (𝓝[≠] a) (𝓝 0)) :
    ∀ j ≤ n+1, iteratedDeriv j f a = iteratedDeriv j g a := by
  have t := h.add (theorem_2_5_1 dg)
  rw [add_zero] at t
  have u : Tendsto (fun x => (f x-p107_l35 (jet g a) (n+1) a x)/(x-a)^(n+1))
      (𝓝[≠] a) (𝓝 0) := by
    refine t.congr' (Eventually.of_forall fun x => ?_)
    rw [(p108_l27 ..).1]; ring
  exact fun j hj => (div_left_inj' (by positivity : (j.factorial:ℝ) ≠ 0)).mp
    (exercise_2_5_8_b df u j hj).symm

abbrev PolynomialInDisplacement := @p107_l35
abbrev DegreeWithBottom := @p107_l40
abbrev DegreeOfDisplacedExpansion := @p107_l41
abbrev TaylorAtPoint := @p108_l19
abbrev CoefficientsAndMatchingDerivatives := @p108_l27
abbrev PeanoRemainderAtOnePoint := @theorem_2_5_1
abbrev TangentAsFirstTaylorPolynomial := @p107_l49
abbrev NormalizedError := @p110_l03
abbrev CenteredTaylorError := @lemma_2_5_2
abbrev DerivativeOfNormalizedError := @exercise_2_5_2
abbrev ReadOffAffineApproximation := @exercise_2_5_3_a_corrected
abbrev NoInvisiblePolynomial := @exercise_2_5_8_a
abbrev UniqueTaylorExpansion := @exercise_2_5_8_b
abbrev UniquenessOfPolynomialContact := @p109_l46
abbrev EqualJetsByComparison := @exercise_2_5_9

end
end Trench.IntroductionToRealAnalysis.Chapter02

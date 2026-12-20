import Trench.IntroductionToRealAnalysis.Chapter02.DerivativeModels
import Trench.IntroductionToRealAnalysis.Chapter02.Taylor

/-! §2.3 and §2.5. Losing a derivative at a corner. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology
variable {a : ℝ} {n k : ℕ} {f g : ℝ → ℝ}

def corner (n : ℕ) (x : ℝ) := x^n*|x|

theorem cornerStep (n : ℕ) (x : ℝ) :
    HasDerivAt (corner (n+1)) ((↑n+2)*corner n x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have d := (hasDerivAt_pow (n+2) x).neg
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [corner,abs_of_neg h,pow_succ] <;> ring
    · filter_upwards [Iio_mem_nhds h] with y (hy : y < 0)
      simp [corner,pow_succ,abs_of_neg hy] <;> ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have t := ((approach 0).pow n).mul (approach 0).abs
    simp only [corner,abs_zero,mul_zero] at t ⊢
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [slope_def_field,corner,pow_succ]; field_simp
  · have d := hasDerivAt_pow (n+2) x
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [corner,abs_of_pos h,pow_succ] <;> ring
    · filter_upwards [Ioi_mem_nhds h] with y (hy : 0 < y)
      simp [corner,pow_succ,abs_of_pos hy]

theorem cornerLower (h : k ≤ n) :
    iteratedDeriv k (corner n) = fun x =>
      ((n+1).descFactorial k : ℝ)*corner (n-k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega),deriv_const_mul_field']
    funext x
    rw [show n-k = n-(k+1)+1 by omega,(cornerStep _ x).deriv,Nat.descFactorial_succ,
      show n+1-k = n-(k+1)+2 by omega]
    push_cast <;> ring

theorem cornerLast (n : ℕ) :
    iteratedDeriv n (corner n) = fun x : ℝ => ((n+1).factorial : ℝ)*|x| := by
  rw [cornerLower le_rfl]
  have h := Nat.descFactorial_self (n+1)
  rw [Nat.descFactorial_succ,show n+1-n = 1 by omega,one_mul] at h
  simp [h,corner]

theorem cornerBreak (n : ℕ) : ¬ DifferentiableAt ℝ (iteratedDeriv n (corner n)) 0 := by
  rw [cornerLast]
  intro h
  have q : ((n+1).factorial : ℝ) ≠ 0 := by positivity
  exact example_2_3_2.2.1 (by simpa [← mul_assoc,q] using h.const_mul ((n+1).factorial:ℝ)⁻¹)

theorem orderDown (h : p082_l40 n f a) (e : k ≤ n) : p082_l40 k f a := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih h.1.self_of_nhds

theorem cornerSide (n : ℕ) {x : ℝ} (h : x ≠ 0) :
    HasDerivAt (iteratedDeriv n (corner n))
      (if x < 0 then -((n+1).factorial : ℝ) else ((n+1).factorial : ℝ)) x := by
  rw [cornerLast]
  rcases h.lt_or_gt with p|p
  · simpa [p] using (example_2_3_2.2.2.2.1 x p).const_mul ((n+1).factorial : ℝ)
  · simpa [p.not_gt] using (example_2_3_2.2.2.1 x p).const_mul ((n+1).factorial : ℝ)

theorem cornerHigher (h : n+1 ≤ k) {x : ℝ} (p : x ≠ 0) :
    HasDerivAt (iteratedDeriv k (corner n)) 0 x := by
  induction h generalizing x with
  | refl =>
    rw [iteratedDeriv_succ]
    rcases p.lt_or_gt with m|m
    · refine (hasDerivAt_const x (-((n+1).factorial:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds m] with y (q : y < 0)
      simp [(cornerSide n q.ne).deriv,q]
    · refine (hasDerivAt_const x ((n+1).factorial:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds m] with y (q : 0 < y)
      simp [(cornerSide n q.ne').deriv,q.not_gt]
  | step _ ih =>
    rw [iteratedDeriv_succ]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds p] with y q using (ih q).deriv

-- @94:30-31 SignedMonomialDerivatives
theorem exercise_2_3_5 (n k : ℕ) (x : ℝ) :
    (p082_l40 k (corner n) x ↔ k ≤ n ∨ x ≠ 0) ∧
    (k ≤ n → iteratedDeriv k (corner n) x = ((n+1).descFactorial k : ℝ)*x^(n-k)*|x|) ∧
    (x ≠ 0 → iteratedDeriv (n+1) (corner n) x =
      if x < 0 then -((n+1).factorial : ℝ) else ((n+1).factorial : ℝ)) ∧
    (n+1 < k → x ≠ 0 → iteratedDeriv k (corner n) x = 0) := by
  refine ⟨⟨fun h => ?_,?_⟩,fun h => by rw [cornerLower h]; simp [corner,mul_assoc],
    fun h => by rw [iteratedDeriv_succ,(cornerSide n h).deriv],?_⟩
  · by_cases u : x = 0
    · subst x
      exact Or.inl (le_of_not_gt fun p => cornerBreak n (orderDown h p).2)
    · exact Or.inr u
  · induction k generalizing x with
    | zero => exact fun _ => trivial
    | succ k ih =>
      intro p
      refine ⟨?_,?_⟩
      · rcases p with h|h
        · exact Eventually.of_forall fun _ => ih _ (.inl (by omega))
        · filter_upwards [isOpen_ne.mem_nhds h] with y hy using ih y (.inr hy)
      · rcases lt_trichotomy k n with q|rfl|q
        · rw [cornerLower q.le,show n-k = n-k-1+1 by omega]
          exact ((cornerStep _ x).const_mul _).differentiableAt
        · exact (cornerSide _ (p.resolve_left (by omega))).differentiableAt
        · exact (cornerHigher q (p.resolve_left (by omega))).differentiableAt
  · intro h p
    obtain _|j := k
    · omega
    rw [iteratedDeriv_succ,(cornerHigher (n := n) (k := j) (by omega) p).deriv]

-- @562:30-33 CorrectFirstCoefficientAtTwo
theorem answer_2_3_5_counterexample : deriv (corner 1) 1 = 2 ∧
    (2:ℝ)*(2-1-1) ≠ deriv (corner 1) 1 := by
  norm_num [(cornerStep 0 1).deriv,corner]

-- @116:45-52 AffineErrorDoesNotGiveTwoDerivatives
theorem exercise_2_5_3_a_counterexample :
    ContinuousAt (corner 1) 0 ∧ Tendsto (fun x => corner 1 x/x) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv (corner 1)) 0 := by
  have d : HasDerivAt (corner 1) 0 0 := by simpa [corner] using cornerStep 0 0
  exact ⟨d.continuousAt,atOrigin d (by simp [corner]),by simpa using cornerBreak 1⟩

-- @116:63-69 SymmetricSecondDifferenceLimit
theorem exercise_2_5_4_a (h : p082_l40 2 f a) :
    Tendsto (fun t => (f (a+t)-2*f a+f (a-t))/t^2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f a)) := by
  have p : Tendsto (fun t => a+t) (𝓝[≠] 0) (𝓝[≠] a) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach 0).const_add a,by
      filter_upwards [self_mem_nhdsWithin] with t (u : t ≠ 0) using by simpa using u⟩
  have m : Tendsto (fun t => a-t) (𝓝[≠] 0) (𝓝[≠] a) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach 0).const_sub a,by
      filter_upwards [self_mem_nhdsWithin] with t (u : t ≠ 0) using by simpa using u⟩
  have t := firstCoefficient h
  rw [(p107_l49 (pointFirst h)).1] at t
  have w := (t.comp p).add (t.comp m)
  rw [show jet f a 2 + jet f a 2 = iteratedDeriv 2 f a by norm_num [jet] <;> ring] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  simp only [Function.comp_def,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,neg_sq]
  field_simp <;> ring

-- @117:3-5 SymmetricDifferenceMissesCorner
theorem exercise_2_5_4_b :
    Tendsto (fun x => (corner 1 x-2*corner 1 0+corner 1 (-x))/x^2) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ p082_l40 2 (corner 1) 0 := by
  refine ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun x => ?_),fun h => cornerBreak 1 h.2⟩
  simp [corner]

-- @117:7-8 SimpleZero
def p117_l07 (f : ℝ → ℝ) (a : ℝ) :=
  (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) ∧ f a = 0 ∧ deriv f a ≠ 0

-- @117:17-18 DoubleZero
def p117_l17 (f : ℝ → ℝ) (a : ℝ) :=
  (∀ᶠ x in 𝓝 a, p082_l40 2 f x) ∧ f a = 0 ∧ deriv f a = 0 ∧ iteratedDeriv 2 f a ≠ 0

-- @117:29-31 ExactMultiplicity
def p117_l29 (n : ℕ) (f : ℝ → ℝ) (a : ℝ) :=
  0 < n ∧ (∀ᶠ x in 𝓝 a, p082_l40 n f x) ∧
    (∀ k < n, iteratedDeriv k f a = 0) ∧ iteratedDeriv n f a ≠ 0

-- @117:9-13 SimpleZeroFactorization
theorem exercise_2_5_5_a : p117_l07 f a ↔ ∃ g : ℝ → ℝ,
    ContinuousAt g a ∧ g a ≠ 0 ∧ (∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ g x) ∧
    ∀ x, f x = g x*(x-a) := by
  constructor
  · rintro ⟨d,z,p⟩
    let u := fun x => if x = a then deriv f a else f x/(x-a)
    refine ⟨u,continuousAt_iff_punctured_nhds.mpr ?_,by simpa [u] using p,?_,?_⟩
    · have t := hasDerivAt_iff_tendsto_slope.mp d.self_of_nhds.hasDerivAt
      rw [show u a = deriv f a by simp [u]]
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ a)
      simp [u,h,slope_def_field,z]
    · filter_upwards [self_mem_nhdsWithin,d.filter_mono nhdsWithin_le_nhds] with x (h : x ≠ a) hx
      exact (hx.div (differentiableAt_id.sub_const a) (sub_ne_zero.mpr h)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_ne.mem_nhds h) fun _ m => if_neg m)
    · intro x; by_cases h : x = a
      · simp [h,z]
      · simp [u,h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  · rintro ⟨u,c,p,d,e⟩
    have z : f a = 0 := by rw [e]; simp
    have h : HasDerivAt f (u a) a := by
      refine hasDerivAt_iff_tendsto_slope.mpr ((continuousAt_iff_punctured_nhds.mp c).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x (m : x ≠ a)
      rw [slope_def_field,z,e,sub_zero,mul_div_cancel_right₀ _ (sub_ne_zero.mpr m)]
    refine ⟨?_,z,h.deriv.symm ▸ p⟩
    rw [eventually_nhdsWithin_iff] at d
    filter_upwards [d] with x hx
    by_cases m : x = a
    · exact m.symm ▸ h.differentiableAt
    · rw [show f = fun x => u x*(x-a) from funext e]
      exact (hx m).mul (differentiableAt_id.sub_const a)

def roughFactor (x : ℝ) := 1+|x|

theorem roughAtZero : ContinuousAt roughFactor 0 ∧ roughFactor 0 = 1 ∧
    ¬ DifferentiableAt ℝ roughFactor 0 := by
  refine ⟨by unfold roughFactor; fun_prop,by simp [roughFactor],fun h => ?_⟩
  exact example_2_3_2.2.1 (by simpa [roughFactor] using h.sub_const 1)

-- @117:14-15 RoughSimpleFactor
theorem exercise_2_5_5_b :
    p117_l07 (fun x => roughFactor x*x) 0 ∧ ¬ DifferentiableAt ℝ roughFactor 0 := by
  refine ⟨exercise_2_5_5_a.mpr ⟨roughFactor,roughAtZero.1,by simp [roughFactor],?_,
    by simp⟩,roughAtZero.2.2⟩
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  exact (differentiableAt_abs h).const_add _

-- @117:26-27 RoughDoubleFactor
theorem exercise_2_5_6_b :
    p117_l17 (fun x => roughFactor x*x^2) 0 ∧ ¬ DifferentiableAt ℝ roughFactor 0 := by
  let F := fun x => roughFactor x*x^2
  have d (x) : HasDerivAt F (2*x+3*corner 1 x) x := by
    have eq : F = fun y => y^2+corner 2 y := by
      funext y; simp [F,roughFactor,corner] <;> ring
    rw [eq]
    simpa [show (1:ℝ)+2 = 3 by norm_num] using! (hasDerivAt_pow 2 x).add (cornerStep 1 x)
  have u (x) : HasDerivAt (deriv F) (2+3*(2*corner 0 x)) x := by
    rw [show deriv F = fun x => 2*x+3*corner 1 x from funext fun x => (d x).deriv]
    simpa using! ((hasDerivAt_id' x).const_mul 2).add ((cornerStep 0 x).const_mul 3)
  refine ⟨⟨Eventually.of_forall fun x => ⟨Eventually.of_forall fun y =>
    ⟨Eventually.of_forall fun _ => trivial,by simpa using (d y).differentiableAt⟩,
    by simpa using (u x).differentiableAt⟩,by simp,?_,?_⟩,roughAtZero.2.2⟩
  · simpa [corner] using (d 0).deriv
  · change iteratedDeriv 2 F 0 ≠ 0
    rw [iteratedDeriv_succ,iteratedDeriv_one,(u 0).deriv]
    norm_num [corner]

abbrev SignedMonomialDerivatives := @exercise_2_3_5
abbrev CorrectFirstCoefficientAtTwo := @answer_2_3_5_counterexample
abbrev AffineErrorDoesNotGiveTwoDerivatives := @exercise_2_5_3_a_counterexample
abbrev SymmetricSecondDifferenceLimit := @exercise_2_5_4_a
abbrev SymmetricDifferenceMissesCorner := @exercise_2_5_4_b
abbrev SimpleZero := @p117_l07
abbrev DoubleZero := @p117_l17
abbrev ExactMultiplicity := @p117_l29
abbrev SimpleZeroFactorization := @exercise_2_5_5_a
abbrev RoughSimpleFactor := @exercise_2_5_5_b
abbrev RoughDoubleFactor := @exercise_2_5_6_b

end
end Trench.IntroductionToRealAnalysis.Chapter02

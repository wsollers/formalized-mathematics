import Lebl.BasicAnalysis2.Chapter11.Approximation
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Metric Polynomial
open scoped Topology Real ComplexConjugate

variable {X K ι : Type*} [MetricSpace X] [RCLike K]

def spanFamily (u : ι → C(X,K))
    (p : ∀ i j, u i * u j ∈ Submodule.span K (range u)) : FamilyAlgebra X K where
  toSubmodule := Submodule.span K (range u)
  product := by
    intro f g hf hg
    let S := Submodule.span K (range u)
    induction hf using Submodule.span_induction with
    | zero => simp
    | add f g _ _ a b => rw [add_mul]; exact S.add_mem a b
    | smul r f _ a => rw [smul_mul_assoc]; exact S.smul_mem r a
    | mem f h =>
      obtain ⟨i,rfl⟩ := h
      induction hg using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
      | smul r f _ a => rw [mul_smul_comm]; exact S.smul_mem r a
      | mem g h => obtain ⟨j,rfl⟩ := h; exact p i j

theorem inSpan (u : ι → C(X,K)) (i : ι) : u i ∈ Submodule.span K (range u) :=
  Submodule.subset_span (mem_range_self i)

def expGen (a b : ℝ) (n : ℕ) : C(Icc a b,ℝ) :=
  ⟨fun x => Real.exp ((n+1:ℝ)*x.val),by fun_prop⟩
theorem example_11_7_13 (a b : ℝ) :
    Dense (↑(Submodule.span ℝ (range (expGen a b))) : Set C(Icc a b,ℝ)) := by
  let u := expGen a b
  have p (i j : ℕ) : u i*u j ∈ Submodule.span ℝ (range u) := by
    rw [show u i * u j = u (i+j+1) by
      ext x; simp [u,expGen,← Real.exp_add]; congr 1; ring]
    exact inSpan _ _
  apply dense_iff_closure_eq.mpr
  refine theorem_11_7_12_corrected (spanFamily u p) (fun x y h => ⟨u 0,inSpan u 0,?_⟩)
    (fun x => ⟨u 0,inSpan u 0,Real.exp_ne_zero _⟩)
  simpa [u,expGen,Real.exp_injective.eq_iff] using (show x.val ≠ y.val from fun e => h (Subtype.ext e))
abbrev PositiveExponentialSpan := example_11_7_13 -- 187:43-188:7 Strictly positive integer exponents suffice even without adjoining constants.

theorem p184_l40_counterexample :
    let u := fun n : ℤ => (⟨fun x => Real.cos (n*x.val),by fun_prop⟩ : C(Icc (-(0:ℝ)) 0,ℝ))
    ∀ x y : Icc (-(0:ℝ)) 0, x ≠ y → ∃ f ∈ Submodule.span ℝ (range u), f x ≠ f y := by
  intro u x y h
  exact (h (Subtype.ext (by linarith [x.property.1,x.property.2,y.property.1,y.property.2]))).elim
abbrev VacuousCosineSeparation := p184_l40_counterexample -- 184:39-41 A zero-width symmetric interval has no distinct pair, so every family separates points there.
theorem p184_l40_corrected (a : ℝ) (h : 0 < a) :
    let u := fun n : ℤ => (⟨fun x => Real.cos (n*x.val),by fun_prop⟩ : C(Icc (-a) a,ℝ))
    ∃ A : FamilyAlgebra (Icc (-a) a) ℝ, A.toSubmodule = Submodule.span ℝ (range u) ∧
      NoCommonZero A ∧ ¬ Distinguishes A := by
  intro u
  let V := Submodule.span ℝ (range u)
  have m (i j : ℤ) : u i * u j ∈ V := by
    rw [show u i*u j = (1/2:ℝ) • (u (j+i)+u (j-i)) by
      ext x; simp [u,(example_11_7_9 j i x.val).1]; ring]
    exact V.smul_mem _ (V.add_mem (inSpan u _) (inSpan u _))
  refine ⟨spanFamily u m,rfl,fun x => ⟨u 0,inSpan u 0,by simp [u]⟩,?_⟩
  let x : Icc (-a) a := ⟨-a,le_rfl,by linarith⟩
  let y : Icc (-a) a := ⟨a,by linarith,le_rfl⟩
  intro s
  obtain ⟨f,hf,n⟩ := s x y (fun e => by have k : -a = a := congrArg Subtype.val e; linarith)
  apply n
  change f ∈ Submodule.span ℝ (range u) at hf
  clear n
  induction hf using Submodule.span_induction with
  | mem f e => obtain ⟨i,rfl⟩ := e; simp [u,x,y,Real.cos_neg]
  | zero => rfl
  | add f g _ _ l r => simp [l,r]
  | smul c f _ l => simp [l]
abbrev ReflectedCosineObstruction := p184_l40_corrected -- 184:28-41 Cosine polynomials contain one and form an algebra, but opposite endpoints on a nontrivial symmetric interval cannot be separated.

def cosineGen (n : ℤ) : C(Icc (0:ℝ) π,ℝ) := ⟨fun x => Real.cos (n*x.val),by fun_prop⟩
theorem example_11_7_14 :
    Dense (↑(Submodule.span ℝ (range cosineGen)) : Set C(Icc (0:ℝ) π,ℝ)) := by
  let S := Submodule.span ℝ (range cosineGen)
  have p (i j : ℤ) : cosineGen i*cosineGen j ∈ S := by
    rw [show cosineGen i*cosineGen j =
      (1/2:ℝ) • (cosineGen (j+i)+cosineGen (j-i)) by
        ext x; simp [cosineGen,(example_11_7_9 j i x.val).1]; ring]
    exact S.smul_mem _ (S.add_mem (inSpan _ _) (inSpan _ _))
  apply dense_iff_closure_eq.mpr
  refine theorem_11_7_12_corrected (spanFamily cosineGen p)
    (fun x y h => ⟨cosineGen 1,inSpan _ _,?_⟩) (fun x => ⟨cosineGen 0,inSpan _ _,by simp [cosineGen]⟩)
  intro he
  exact h (Subtype.ext (Real.strictAntiOn_cos.injOn x.property y.property (by simpa [cosineGen] using he)))
abbrev HalfPeriodCosines := example_11_7_14 -- 188:8-22 Signed indices give the same cosine span by evenness; density does not specify the coefficients of successive approximants.

private theorem starSpan (u : ι → C(X,ℂ)) (p) (s : ∀ i, ∃ j, star (u i) = u j) :
    StarClosed (spanFamily u p) := by
  let S := Submodule.span ℂ (range u)
  intro f hf
  change f ∈ S at hf
  change star f ∈ S
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b => rw [star_add]; exact S.add_mem a b
  | smul r f _ a => rw [star_smul]; exact S.smul_mem _ a
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    obtain ⟨j,e⟩ := s i
    rw [e]; exact inSpan _ _

abbrev Factors := C(Segment,ℂ) × C(Segment,ℂ)
def tensorGen (f : Factors) : C(Segment × Segment,ℂ) :=
  ⟨fun x => f.1 x.1*f.2 x.2,by fun_prop⟩
theorem example_11_7_17 :
    Dense (↑(Submodule.span ℂ (range tensorGen)) : Set C(Segment × Segment,ℂ)) := by
  let u : C(Segment,ℂ) := ⟨fun x => (x.val:ℂ),by fun_prop⟩
  have p (i j : Factors) : tensorGen i*tensorGen j ∈ Submodule.span ℂ (range tensorGen) := by
    rw [show tensorGen i*tensorGen j = tensorGen (i*j) by ext; simp [tensorGen]; ring]
    exact inSpan _ _
  apply dense_iff_closure_eq.mpr
  refine theorem_11_7_16_corrected (spanFamily tensorGen p) ?_
    (fun x => ⟨tensorGen (1,1),inSpan _ _,by simp [tensorGen]⟩)
    (starSpan _ p (fun i => ⟨star i,by ext; simp [tensorGen,mul_comm]⟩))
  intro x y h
  by_cases e : x.1 = y.1
  · refine ⟨tensorGen (1,u),inSpan _ _,fun w => h (Prod.ext e (Subtype.ext ?_))⟩
    simpa [tensorGen,u] using w
  refine ⟨tensorGen (u,1),inSpan _ _,fun w => e (Subtype.ext ?_)⟩
  simpa [tensorGen,u] using w
abbrev SeparatedVariableApproximation := example_11_7_17 -- 189:9-19 Products of one-variable functions give uniform approximants on the square by finite linear combination.

theorem p190_l22 (z : ℂ) (h : ‖z‖ = 1) : z*conj z = 1 ∧ z⁻¹ = conj z := by
  have v : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
  exact ⟨v,inv_eq_of_mul_eq_one_right v⟩
abbrev ConjugateReciprocal := p190_l22 -- 190:22-22 On the circle conjugation is inversion.
def laurentGen (n : ℤ) : C(Circle,ℂ) :=
  ⟨fun z => (z.val:ℂ)^n,continuous_subtype_val.zpow₀ _ (fun z => Or.inl
    (norm_pos_iff.mp (by simp)))⟩
theorem exercise_11_7_7_a :
    Dense (↑(Submodule.span ℂ (range laurentGen)) : Set C(Circle,ℂ)) := by
  have p (i j : ℤ) : laurentGen i*laurentGen j ∈ Submodule.span ℂ (range laurentGen) := by
    rw [show laurentGen i*laurentGen j = laurentGen (i+j) by
      ext z; exact (zpow_add₀ (norm_pos_iff.mp (by simp : 0 < ‖z.val‖)) _ _).symm]
    exact inSpan _ _
  apply dense_iff_closure_eq.mpr
  refine theorem_11_7_16_corrected (spanFamily laurentGen p)
    (fun x y h => ⟨laurentGen 1,inSpan _ _,by simpa [laurentGen] using
      (show x.val ≠ y.val from fun e => h (Subtype.ext e))⟩)
    (fun x => ⟨laurentGen 0,inSpan _ _,by simp [laurentGen]⟩)
    (starSpan _ p (fun i => ⟨-i,?_⟩))
  ext z
  simp [laurentGen,← (p190_l22 z.val (by simp)).2,zpow_neg]
abbrev LaurentApproximation := exercise_11_7_7_a -- 190:3-9 All integer powers generate a dense linear span on the unit circle.
def harmonicGen (n : ℤ) : C(Circle,ℂ) :=
  if 0 ≤ n then ⟨fun z => z.val^n.toNat,by fun_prop⟩
  else ⟨fun z => (conj z.val)^(-n).toNat,by fun_prop⟩
theorem exercise_11_7_7_b :
    Dense (↑(Submodule.span ℂ (range harmonicGen)) : Set C(Circle,ℂ)) := by
  suffices harmonicGen = laurentGen by rw [this]; exact exercise_11_7_7_a
  funext n
  ext z
  by_cases h : 0 ≤ n
  · simp [harmonicGen,h,laurentGen,← zpow_natCast,Int.toNat_of_nonneg h]
  simp [harmonicGen,h,laurentGen,← (p190_l22 z.val (by simp)).2,
    ← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -n)]
abbrev HarmonicApproximation := exercise_11_7_7_b -- 190:10-21 Replace negative powers by positive powers of the conjugate coordinate.

def p190_l31 (f : ℂ → ℂ) := ∮ z in C(0,1), f z
abbrev UnitContour := p190_l31 -- 190:30-38 Use the positive angular orientation of the unit circle.
theorem exercise_11_7_9_a (k : ℕ) : UnitContour (fun z => z^k) = 0 :=
  DiffContOnCl.circleIntegral_eq_zero zero_le_one
    ((differentiable_id.pow k).diffContOnCl)
abbrev NonnegativeContourMoments := exercise_11_7_9_a -- 190:39-41 Each holomorphic monomial integrates to zero.
theorem exercise_11_7_9_b (P : ℂ[X]) : UnitContour P.eval = 0 :=
  DiffContOnCl.circleIntegral_eq_zero zero_le_one P.differentiable.diffContOnCl
abbrev PolynomialContour := exercise_11_7_9_b -- 190:42-45 Polynomial traces lie in the kernel of the contour functional.
theorem exercise_11_7_9_c : UnitContour conj = 2*π*Complex.I ∧ UnitContour conj ≠ 0 := by
  have e : UnitContour conj = 2*π*Complex.I := by
    refine Eq.trans ?_ (circleIntegral.integral_sub_center_inv 0 one_ne_zero)
    apply circleIntegral.integral_congr zero_le_one
    intro z hz
    simpa using (p190_l22 z (by simpa [mem_sphere] using hz)).2.symm
  exact ⟨e,by rw [e]; exact mul_ne_zero (by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0)) Complex.I_ne_zero⟩
abbrev ConjugateContour := exercise_11_7_9_c -- 190:46-48 The conjugate coordinate integrates to twice pi times i.
theorem exercise_11_7_9_d (P : ℂ[X]) :
    ¬ ∀ z : ℂ, ‖z‖ = 1 → ‖conj z-P.eval z‖ ≤ 1/2 := by
  intro h
  have b := circleIntegral.norm_integral_le_of_norm_le_const (f := fun z => conj z-P.eval z)
    (c := 0) zero_le_one (C := 1/2) (fun z hz => h z (by simpa [mem_sphere] using hz))
  rw [circleIntegral.integral_sub (ContinuousOn.circleIntegrable zero_le_one (by fun_prop))
    (ContinuousOn.circleIntegrable zero_le_one P.continuous.continuousOn)] at b
  change ‖UnitContour conj - UnitContour P.eval‖ ≤ _ at b
  rw [exercise_11_7_9_c.1,exercise_11_7_9_b,sub_zero,norm_mul,norm_mul,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at b
  norm_num at b
  linarith [Real.pi_pos]
abbrev HolomorphicTraceObstruction := exercise_11_7_9_d -- 190:49-49 No holomorphic polynomial even comes within one half of conjugation uniformly.

end Lebl.BasicAnalysis2.Chapter11

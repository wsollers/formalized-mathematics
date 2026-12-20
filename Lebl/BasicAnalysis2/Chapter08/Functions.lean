import Lebl.BasicAnalysis2.Chapter08.Linear
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Module Set Submodule Polynomial Function
open Lebl.BasicAnalysis1.Chapter05 Lebl.BasicAnalysis1.Chapter07

theorem example_8_1_5 (p q : ℝ[X]) (a : ℝ) (n : ℕ) :
    (p+q).coeff n = p.coeff n + q.coeff n ∧ (a • p).coeff n = a*p.coeff n :=
  ⟨coeff_add _ _ _,coeff_smul _ _ _⟩
abbrev PolynomialOperations := example_8_1_5 -- 9:18-26 Add or scale coefficients with implicit zero padding.

theorem p009_l27 : ¬ FiniteDimensional ℝ ℝ[X] := by
  intro h
  letI := h
  exact Module.Finite.not_linearIndependent_of_infinite _ (basisMonomials ℝ).linearIndependent
abbrev PolynomialSpaceInfinite := p009_l27 -- 9:27-28 The monomial family prevents finite dimension.

def p009_l29 (n : ℕ) : degreeLT ℝ (n+1) ≃ₗ[ℝ] E (n+1) :=
  (degreeLTEquiv ℝ (n+1)).trans (WithLp.linearEquiv 2 ℝ _).symm
abbrev BoundedDegreeCoordinates := p009_l29 -- 9:28-30 Degrees through n require n plus one coordinates.

def polyMap (s : Set ℝ) : ℝ[X] →ₗ[ℝ] C(s,ℝ) where
  toFun p := ⟨fun x => p.eval x, p.continuous.comp continuous_subtype_val⟩
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp [eval_smul]

theorem p009_l31 (s : Set ℝ) (h : s.Infinite) : Injective (polyMap s) := by
  intro p q e
  apply eq_of_infinite_eval_eq
  exact h.mono fun x hx => congrArg (fun f : C(s,ℝ) => f ⟨x,hx⟩) e
abbrev PolynomialRestriction := p009_l31 -- 9:31-33 Evaluation on any infinite subset, including the line and unit interval, embeds polynomials.

theorem example_8_1_10 (s : Set ℕ) (p : ℝ[X]) :
    p ∈ span ℝ ((fun i : ℕ => (X : ℝ[X])^i) '' s) ↔ ∀ i ∉ s, p.coeff i = 0 := by
  constructor
  · intro h
    induction h using span_induction with
    | mem q h =>
      obtain ⟨i,hi,rfl⟩ := h
      exact fun j hj => by simp [coeff_X_pow,show j ≠ i from fun e => hj (e.symm ▸ hi),
        show i ≠ j from fun e => hj (e ▸ hi)]
    | zero => simp
    | add x y _ _ hx hy => exact fun i hi => by simp [hx i hi,hy i hi]
    | smul a x _ hx => exact fun i hi => by simp [coeff_smul,hx i hi]
  · intro h
    rw [← sum_monomial_eq p]
    apply Submodule.sum_mem
    intro i hi
    have hs : i ∈ s := by
      by_contra e
      exact (mem_support_iff.mp hi) (h i e)
    simpa [X_pow_eq_monomial,smul_monomial] using
      (smul_mem (span ℝ ((fun i : ℕ => (X : ℝ[X])^i) '' s)) (p.coeff i)
        (subset_span (mem_image_of_mem _ hs)))
abbrev MonomialSpanBySupport := example_8_1_10 -- 10:40-43 All exponents generate everything; selecting even indices kills precisely the odd coefficients.

theorem exercise_8_1_5 : ¬ FiniteDimensional ℝ Curves := by
  intro h
  letI := h
  exact p009_l27 (FiniteDimensional.of_injective (polyMap I) (p009_l31 I (Set.Icc_infinite zero_lt_one)))
abbrev IntervalFunctionsInfinite := exercise_8_1_5 -- 18:30-32 The polynomial subspace already forces infinite dimension.

theorem p018_l32 (n : ℕ) : ∃ f : Curves, f ≠ 0 ∧
    ∀ x : I, f x ≠ 0 → (x:ℝ) ∈ Ioo (1/((n:ℝ)+2)) (1/((n:ℝ)+1)) := by
  let a := 1/((n:ℝ)+2)
  let b := 1/((n:ℝ)+1)
  have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : b ≤ 1 := by unfold b; rw [div_le_iff₀ (by positivity)]; simp
  let f : Curves := ⟨fun x => max 0 (min (x.val-a) (b-x.val)),by fun_prop⟩
  refine ⟨f,?_,fun x h => ?_⟩
  · let c : I := ⟨(a+b)/2,by constructor <;> linarith⟩
    have pos : 0 < f c := lt_max_of_lt_right (lt_min (by dsimp [c]; linarith) (by dsimp [c]; linarith))
    intro e
    rw [e] at pos
    exact (lt_irrefl (0:ℝ)) pos
  · have pos : 0 < min (x.val-a) (b-x.val) :=
      lt_of_not_ge fun e => h (max_eq_left e)
    exact ⟨sub_pos.mp (lt_min_iff.mp pos).1,sub_pos.mp (lt_min_iff.mp pos).2⟩
abbrev DisjointBumpHint := p018_l32 -- 18:32-32 Positive triangular bumps fit inside successive reciprocal intervals starting with indices one and two.

theorem exercise_8_1_7 (n : ℕ) : finrank ℝ (degreeLT ℝ (n+1)) = n+1 :=
  (p009_l29 n).finrank_eq.trans (p012_l54 _)
abbrev BoundedPolynomialDimension := exercise_8_1_7 -- 18:41-42 The constant term adds one to the degree bound.

abbrev exercise_8_1_8 : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative
abbrev FormalDifferentiation := exercise_8_1_8 -- 18:43-44 Polynomial differentiation is a real linear endomorphism.

theorem exercise_8_1_9 : ∃ A : ℝ[X] →ₗ[ℝ] ℝ[X], (∀ p, A p = X*p) ∧ Injective A ∧ ¬Surjective A := by
  let A : ℝ[X] →ₗ[ℝ] ℝ[X] := LinearMap.mul ℝ _ X
  refine ⟨A,fun _ => rfl,fun _ _ e => mul_left_cancel₀ X_ne_zero e,?_⟩
  intro h
  obtain ⟨p,e⟩ := h 1
  change X*p = 1 at e
  simpa using congrArg (Polynomial.eval (0:ℝ)) e
abbrev PolynomialShift := exercise_8_1_9 -- 19:3-6 Multiplication by the variable is injective but cannot hit one.

def mass : Curves →ₗ[ℝ] ℝ where
  toFun f := area (stretch zero_le_one f) 0 1
  map_add' f g := (exercise_5_2_2 (lemma_5_2_7 zero_le_one (stretchCont _ f).continuousOn)
    (lemma_5_2_7 zero_le_one (stretchCont _ g).continuousOn)).2
  map_smul' r f := ((lemma_5_2_7 zero_le_one (stretchCont _ f).continuousOn).scale r).2

theorem mass_one : mass 1 = 1 := by
  change area (fun _ => (1:ℝ)) 0 1 = 1
  simpa using (example_5_1_11 zero_le_one (1:ℝ)).2

theorem exercise_8_1_4 : ∃ p : Submodule ℝ Curves, (p : Set Curves) = {f | mass f = 0} :=
  ⟨LinearMap.ker mass,rfl⟩
abbrev ZeroIntegralSubspace := exercise_8_1_4 -- 18:25-29 Zero integral cuts out a kernel.

def exercise_8_1_6 (k : C(I × I,ℝ)) : Curves →ₗ[ℝ] Curves where
  toFun f := kernelMap ⟨fun z => k z.swap,k.continuous.comp continuous_swap⟩ f
  map_add' f g := by
    ext y
    let K : Curves := ⟨fun x => k (x,y),by fun_prop⟩
    change mass (K*(f+g)) = mass (K*f) + mass (K*g)
    rw [mul_add,map_add]
  map_smul' a f := by
    ext y
    let K : Curves := ⟨fun x => k (x,y),by fun_prop⟩
    change mass (K*(a • f)) = a • mass (K*f)
    rw [mul_smul_comm,map_smul]
abbrev ContinuousKernelLinearOperator := exercise_8_1_6 -- 18:33-40 Integrate in the first argument; continuity comes from the compact parameter theorem before linearity.

end Lebl.BasicAnalysis2.Chapter08

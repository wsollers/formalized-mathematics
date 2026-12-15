import Zoerich.MathematicalAnalysis1.Chapter04.Examples
import Mathlib.Topology.Algebra.Polynomial

namespace Zoerich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Real
variable {E U Y : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ}

-- 178:6-13 claim LocalProperty | Agreement in a relative neighborhood preserves continuity and limits.
theorem p178_l06 (ha : a ∈ E) (e : f =ᶠ[𝓝[E] a] g) :
    (ContinuousWithinAt f E a ↔ ContinuousWithinAt g E a) ∧
    ∀ F ≤ 𝓝[E] a, Tendsto f F (𝓝 b) ↔ Tendsto g F (𝓝 b) :=
  ⟨e.congr_continuousWithinAt_of_mem ha,fun _ h => tendsto_congr' (e.filter_mono h)⟩

-- 178:14-16 theorem LocalBound | On a relative neighborhood all values are within one of the central value.
theorem theorem_4_2_1_1 (ha : a ∈ E) (h : ContinuousWithinAt f E a) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U ∩ E, |f x| ≤ |f a|+1 := by
  obtain ⟨U,u,k⟩ := (p171_l35 ha).mp h 1 one_pos
  refine ⟨U,u,fun x i => ?_⟩
  linarith [abs_sub_abs_le_abs_sub (f x) (f a),k x i]

-- 178:17-18 theorem SignPersistence | A nonzero central value excludes zero and sign changes nearby.
theorem theorem_4_2_1_2 (ha : a ∈ E) (h : ContinuousWithinAt f E a) (p : f a ≠ 0) :
    ∀ᶠ x in 𝓝[E] a, Real.sign (f x) = Real.sign (f a) ∧ f x ≠ 0 :=
  (h.tendsto.eventually (example_4_1_8 p).1).and (h.tendsto.eventually_ne p)

-- 178:19-22 theorem LocalSum | A second summand defined just near the point suffices.
theorem theorem_4_2_1_3_a (ha : a ∈ E) (h : ContinuousWithinAt f E a)
    (u : U ∈ 𝓝[E] a) (k : ContinuousWithinAt g U a) :
    ContinuousWithinAt (fun x => f x + g x) E a := h.add (k.mono_of_mem_nhdsWithin u)

-- 178:19-23 theorem LocalProduct | Multiplication has the same neighborhood convention.
theorem theorem_4_2_1_3_b (ha : a ∈ E) (h : ContinuousWithinAt f E a)
    (u : U ∈ 𝓝[E] a) (k : ContinuousWithinAt g U a) :
    ContinuousWithinAt (fun x => f x * g x) E a := h.mul (k.mono_of_mem_nhdsWithin u)

-- 178:24-26 theorem LocalQuotient | The quotient is continuous and genuinely defined on a relative neighborhood.
theorem theorem_4_2_1_3_c (ha : a ∈ E) (h : ContinuousWithinAt f E a)
    (u : U ∈ 𝓝[E] a) (k : ContinuousWithinAt g U a) (p : g a ≠ 0) :
    ContinuousWithinAt (fun x => f x / g x) E a ∧
    {x ∈ U | g x ≠ 0} ∈ 𝓝[E] a :=
  ⟨h.div (k.mono_of_mem_nhdsWithin u) p,inter_mem u
    ((k.mono_of_mem_nhdsWithin u).tendsto.eventually_ne p)⟩

-- 178:38-43 claim DenominatorNeighborhood | Exclude zeros before forming a quotient.
theorem p178_l38 (h : ContinuousWithinAt g E a) (p : g a ≠ 0) :
    ∀ᶠ x in 𝓝[E] a, g x ≠ 0 := h.tendsto.eventually_ne p

-- 178:27-179:15 theorem LocalComposition | The inner map takes the original domain into the outer domain.
theorem theorem_4_2_1_4 (ha : a ∈ E) (hb : b ∈ Y) (e : f a = b) (m : MapsTo f E Y)
    (h : ContinuousWithinAt f E a) (k : ContinuousWithinAt g Y b) :
    ContinuousWithinAt (g ∘ f) E a := by
  subst b
  exact k.comp h m

-- 179:16-23 claim CompositionBase | The image filter refines the undeleted relative base at the intermediate point.
theorem p179_l16 (m : MapsTo f E Y) (h : ContinuousWithinAt f E a) :
    Tendsto f (𝓝[E] a) (𝓝[Y] (f a)) := h.tendsto_nhdsWithin m

-- 179:27-29 claim FiniteArithmetic | Finite sums and products preserve continuity at a point.
theorem p179_l27 {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, ContinuousWithinAt (u i) E a) :
    ContinuousWithinAt (fun x => ∑ i ∈ s, u i x) E a ∧
    ContinuousWithinAt (fun x => ∏ i ∈ s, u i x) E a :=
  ⟨tendsto_finsetSum s fun i hi => (h i hi).tendsto,
    tendsto_finsetProd s fun i hi => (h i hi).tendsto⟩

-- 179:25-38 example PolynomialContinuity | All real polynomials, including each scalar monomial.
theorem example_4_2_1 (P : Polynomial ℝ) (c : ℝ) (m : ℕ) :
    Continuous (fun x => P.eval x) ∧ Continuous (fun x : ℝ => c*x^m) :=
  ⟨P.continuous,continuous_const.mul (continuous_id.pow _)⟩

-- 179:39-42 example RationalContinuity | Restrict to the nonzero locus of the denominator polynomial.
theorem example_4_2_2 (P Q : Polynomial ℝ) :
    ContinuousOn (fun x => P.eval x / Q.eval x) {x | Q.eval x ≠ 0} :=
  P.continuous.continuousOn.div Q.continuous.continuousOn fun _ h => h

def chain : List ((ℝ → ℝ) × Set ℝ) → ℝ → ℝ
  | [] => id
  | (g,_) :: l => g ∘ chain l

def domain : List ((ℝ → ℝ) × Set ℝ) → Set ℝ
  | [] => univ
  | (_,Y) :: l => domain l ∩ chain l ⁻¹' Y

-- 179:43-45 example FiniteComposition | At each stage pull the next domain back along the inner composition.
theorem example_4_2_3 (l : List ((ℝ → ℝ) × Set ℝ)) (h : ∀ p ∈ l, ContinuousOn p.1 p.2) :
    ContinuousOn (chain l) (domain l) := by
  induction l with
  | nil => exact continuousOn_id
  | cons p l ih =>
    rcases p with ⟨g,Y⟩
    exact (h (g,Y) (by simp)).comp ((ih (fun q i => h q (by simp [i]))).mono
      inter_subset_left) fun _ j => j.2

-- 179:45-47 claim CompositeDomain | Only the odd half-periods violate positivity of the logarithm argument.
theorem p179_l45 :
    (∀ x : ℝ, 0 < |cos x| ↔ ¬ ∃ k : ℤ, x = π/2*(2*k+1)) ∧
    ContinuousOn (fun x : ℝ => exp (sin (log |cos x|)^2))
      {x | ¬ ∃ k : ℤ, x = π/2*(2*k+1)} := by
  have eq (x : ℝ) : 0 < |cos x| ↔ ¬ ∃ k : ℤ, x = π/2*(2*k+1) := by
    have e : cos x = 0 ↔ sin (x-π/2) = 0 := by rw [sin_sub_pi_div_two,neg_eq_zero]
    rw [abs_pos,Ne,e,sin_eq_zero_iff]
    apply not_congr
    apply exists_congr
    intro k
    constructor <;> intro h <;> linarith
  refine ⟨eq,?_⟩
  exact continuous_exp.comp_continuousOn
    ((continuous_sin.comp_continuousOn (continuous_cos.abs.continuousOn.log
      fun x h => ((eq x).mpr h).ne')).pow 2)

abbrev LocalProperty := @p178_l06
abbrev LocalBound := @theorem_4_2_1_1
abbrev SignPersistence := @theorem_4_2_1_2
abbrev LocalSum := @theorem_4_2_1_3_a
abbrev LocalProduct := @theorem_4_2_1_3_b
abbrev LocalQuotient := @theorem_4_2_1_3_c
abbrev DenominatorNeighborhood := @p178_l38
abbrev LocalComposition := @theorem_4_2_1_4
abbrev CompositionBase := @p179_l16
abbrev FiniteArithmetic := @p179_l27
abbrev PolynomialContinuity := @example_4_2_1
abbrev RationalContinuity := @example_4_2_2
abbrev FiniteComposition := @example_4_2_3
abbrev CompositeDomain := @p179_l45

end
end Zoerich.MathematicalAnalysis1.Chapter04

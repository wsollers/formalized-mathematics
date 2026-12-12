import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.SourceDetails
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def definition_5_1 (a b : ℝ) (f : ℝ → V) (x : ℝ) (D : V) : Prop :=
  a < b ∧ x ∈ Icc a b ∧ definition_4_1 (Ioo a b) (slope f x) x D
noncomputable abbrev IntervalDerivative := @definition_5_1

theorem definition_5_1_slope (t : ℝ) : slope f x t = (f t - f x)/(t-x) :=
  slope_def_field _ _ _
noncomputable abbrev DifferenceQuotient := @definition_5_1_slope

theorem helper_interval_filter (hab : a < b) (hx : x ∈ Icc a b) :
    𝓝[Ioo a b \ {x}] x = 𝓝[Icc a b \ {x}] x ∧ (𝓝[Ioo a b \ {x}] x).NeBot := by
  rcases hx.1.eq_or_lt with rfl|hl
  · rw [show Ioo a b \ {a} = Ioo a b by ext; simp,
      show Icc a b \ {a} = Ioc a b by ext; simp,
      nhdsWithin_Ioo_eq_nhdsGT hab, nhdsWithin_Ioc_eq_nhdsGT hab]
    exact ⟨rfl,inferInstance⟩
  rcases hx.2.eq_or_lt with rfl|hr
  · rw [show Ioo a x \ {x} = Ioo a x by ext; simp,
      show Icc a x \ {x} = Ico a x by ext; simp,
      nhdsWithin_Ioo_eq_nhdsLT hab, nhdsWithin_Ico_eq_nhdsLT hab]
    exact ⟨rfl,inferInstance⟩
  have he (s : Set ℝ) (hs : s ∈ 𝓝 x) : 𝓝[s \ {x}] x = 𝓝[≠] x := by
    rw [Set.sdiff_eq, nhdsWithin_inter, nhdsWithin_eq_nhds.mpr hs, inf_eq_right.mpr nhdsWithin_le_nhds]
  rw [he _ (Ioo_mem_nhds hl hr), he _ (Icc_mem_nhds hl hr)]
  exact ⟨rfl,inferInstance⟩
noncomputable abbrev PuncturedIntervalFilterAtMember := @helper_interval_filter

theorem definition_5_1_iff {u : ℝ → V} {D : V} (hab : a < b) (hx : x ∈ Icc a b) :
    definition_5_1 a b u x D ↔ HasDerivWithinAt u D (Icc a b) x := by
  obtain ⟨e,h⟩ := helper_interval_filter hab hx
  rw [definition_5_1, helper_punctured_iff,
    Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.helper_limit_point_iff,
    accPt_principal_iff_nhdsWithin, and_iff_right hab, and_iff_right hx, and_iff_right h,
    e, hasDerivWithinAt_iff_tendsto_slope]
noncomputable abbrev DerivativeIncludingOneSidedEndpoints := @definition_5_1_iff

theorem definition_5_1_domain {u : ℝ → V} (hab : a < b) (hx : x ∈ Icc a b) :
    (∃ D, definition_5_1 a b u x D) ↔ DifferentiableWithinAt ℝ u (Icc a b) x := by
  simp_rw [definition_5_1_iff hab hx]
  exact ⟨fun ⟨_,h⟩ => h.differentiableWithinAt, fun h => ⟨_,h.hasDerivWithinAt⟩⟩
noncomputable abbrev DerivativeDomain := @definition_5_1_domain

theorem theorem_5_2 {u : ℝ → V} {D : V} (h : definition_5_1 a b u x D) :
    definition_4_5 (Icc a b) u x :=
  helper_continuity_iff.mpr ⟨h.2.1, ((definition_5_1_iff h.1 h.2.1).mp h).continuousWithinAt⟩
noncomputable abbrev DifferentiabilityImpliesContinuity := @theorem_5_2

theorem theorem_5_3 {p q : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt f p s x) (k : HasDerivWithinAt g q s x) :
    HasDerivWithinAt (f+g) (p+q) s x ∧ HasDerivWithinAt (f*g) (p*g x+f x*q) s x ∧
    (g x ≠ 0 → HasDerivWithinAt (f/g) ((g x*p-q*f x)/g x^2) s x) := by
  refine ⟨h.add k,h.mul k,fun hn => ?_⟩
  rw [mul_comm (g x) p, mul_comm q (f x)]
  exact h.div k hn
noncomputable abbrev DerivativeAlgebra := @theorem_5_3

theorem theorem_5_3_increments (t : ℝ) (ht : g t ≠ 0) (hx : g x ≠ 0) :
    f t*g t - f x*g x = f t*(g t-g x)+g x*(f t-f x) ∧
    f t/g t - f x/g x = (g x*(f t-f x)-f x*(g t-g x))/(g t*g x) := by
  constructor
  · ring
  field_simp
  ring
noncomputable abbrev ProductAndQuotientIncrements := @theorem_5_3_increments

theorem example_5_4 (c : ℝ) (n : ℤ) (h : x ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun _ : ℝ => c) 0 x ∧ HasDerivAt id 1 x ∧
    HasDerivAt (fun t : ℝ => t^n) (n*x^(n-1)) x :=
  ⟨hasDerivAt_const _ _,hasDerivAt_id _,hasDerivAt_zpow n x h⟩
noncomputable abbrev ElementaryDerivatives := @example_5_4

theorem example_5_4_rational (p q : Polynomial ℝ) (hq : q.eval x ≠ 0) :
    DifferentiableAt ℝ (fun t => p.eval t) x ∧
    DifferentiableAt ℝ (fun t => p.eval t / q.eval t) x :=
  ⟨(p.hasDerivAt x).differentiableAt, ((p.hasDerivAt x).div (q.hasDerivAt x) hq).differentiableAt⟩
noncomputable abbrev PolynomialAndRationalDifferentiability := @example_5_4_rational

theorem theorem_5_5 {p q : ℝ} {s t : Set ℝ} (h : HasDerivWithinAt f p s x)
    (k : HasDerivWithinAt g q t (f x)) (hm : MapsTo f s t) :
    HasDerivWithinAt (g ∘ f) (q*p) s x := k.comp x h hm
noncomputable abbrev RelativeChainRule := @theorem_5_5

theorem theorem_5_5_error {p : ℝ} {s : Set ℝ} (h : HasDerivWithinAt f p s x) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[s] x) (𝓝 0) ∧ ∀ t, f t-f x = (t-x)*(p+u t) := by
  let u := fun t => if t=x then 0 else slope f x t - p
  refine ⟨u, ?_, fun t => ?_⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope] at h
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,k⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε he
    refine ⟨δ,hd,fun t ht ht' => ?_⟩
    by_cases e : t=x
    · simpa [u,e] using he
    simpa [u,e,Real.dist_eq] using k (show t ∈ s \ {x} from ⟨ht,e⟩) ht'
  by_cases e : t=x
  · simp [e]
  simp only [u,if_neg e,definition_5_1_slope]
  have hn := sub_ne_zero.mpr e
  field_simp
  ring
noncomputable abbrev VanishingDerivativeErrorFactorization := @theorem_5_5_error

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05

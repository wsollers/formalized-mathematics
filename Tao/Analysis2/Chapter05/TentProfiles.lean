import Tao.Analysis2.Chapter05.PeriodicTents

/-! PDF 112–113. Take the positive square root of an affine function
of the periodic triangular wave, as suggested in Exercise 5.2.3.
The same family with zero offset also gives moving and fixed spikes. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter03

variable {c d z r : ℝ}

def periodize (f : ℝ → ℂ) (x : ℝ) := f (Int.fract x)

theorem periodizeUnit (f : ℝ → ℂ) : Periodic 1 (periodize f) := by
  refine ⟨zero_lt_one,fun x => ?_⟩
  rw [periodize,Int.fract_add_one]
  rfl

theorem periodizeOnClosed {f : ℝ → ℂ} (he : f 0 = f 1) :
    EqOn (periodize f) f (Icc (0:ℝ) 1) := by
  rintro x ⟨hl,hu⟩
  rcases hu.eq_or_lt with rfl|hu
  · simpa [periodize] using he
  · rw [periodize,Int.fract_eq_self.mpr ⟨hl,hu⟩]

theorem periodizeContinuous {f : ℝ → ℂ} (he : f 0 = f 1)
    (hc : ContinuousOn f (Icc 0 1)) : ContinuousPeriodic (periodize f) :=
  ⟨periodizeUnit _,p109_l14_counterexample (periodizeUnit _)
    (hc.congr (periodizeOnClosed he))⟩

def tentProfile (c d z r : ℝ) := periodize (fun x => (Real.sqrt (c + d*tent z r x):ℂ))

theorem tentProfileEnds (h : TentFits z r) (c d : ℝ) :
    (Real.sqrt (c + d*tent z r 0):ℂ) = Real.sqrt (c + d*tent z r 1) := by
  rw [(tentEndpoints h).1,(tentEndpoints h).2]

theorem tentProfileContinuous (h : TentFits z r) (c d : ℝ) :
    ContinuousPeriodic (tentProfile c d z r) := by
  apply periodizeContinuous (tentProfileEnds h c d)
  unfold tent
  fun_prop

theorem tentProfileFormula (h : TentFits z r) (c d : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    tentProfile c d z r x = (Real.sqrt (c + d*tent z r x):ℂ) :=
  periodizeOnClosed (f := fun t => (Real.sqrt (c + d*tent z r t):ℂ))
    (tentProfileEnds h c d) hx

theorem tentProfilePeak (h : TentFits z r) (c d : ℝ) :
    tentProfile c d z r z = (Real.sqrt (c+d):ℂ) := by
  rw [tentProfileFormula h _ _ ⟨h.positive.le.trans h.left,
    (le_add_of_nonneg_right h.positive.le).trans h.right⟩,tentPeak,mul_one]

theorem tentProfileSup (h : TentFits z r) (c : ℝ) (hd : 0 ≤ d) :
    PeriodicSup (tentProfile c d z r) = Real.sqrt (c+d) := by
  apply le_antisymm
  · apply periodicSupLe
    intro x
    rw [tentProfile,periodize,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add_right
      (mul_le_of_le_one_right hd (tentBounds h _).2) _)
  · have hh := periodicSupBound (tentProfileContinuous h c d) z
    rwa [tentProfilePeak h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hh

theorem tentProfileMean (fits : TentFits z r) (offset : 0 ≤ c) (slope : 0 ≤ d) :
    ContinuousPeriodicNorm ⟨tentProfile c d z r, tentProfileContinuous fits c d⟩ =
      Real.sqrt (c + d * r) := by
  have periodic := tentProfileContinuous fits c d
  have transformed := (RiemannArea.constant zero_le_one c).add ((tentArea fits).scale d)
  rw [sub_zero, mul_one] at transformed
  have area : RiemannArea (fun x => ‖tentProfile c d z r x‖ ^ 2) 0 1 (c + d * r) := by
    apply transformed.congr
    intro t ht
    change c + d * tent z r t = ‖tentProfile c d z r t‖ ^ 2
    rw [tentProfileFormula fits _ _ ht, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (add_nonneg offset (mul_nonneg slope (tentBounds fits t).1))]
  rw [(p111_l33 periodic).1]
  exact congrArg Real.sqrt ((squareIntegralArea periodic.2).lower.unique area.lower)

end

end Tao.Analysis2.Chapter05

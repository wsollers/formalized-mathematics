import Tao.Analysis2.Chapter05.CharacterDividedDifference

/-! Remark 5.5.2 (PDF 121). Multiplication by the first character
shifts coefficients one place. The Fourier series at the base point
of the divided difference telescopes to two boundary terms, both
of which vanish by Plancherel. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology
open scoped ComplexConjugate

variable {x : ℝ} {a : ℂ}

def modulateByFirst (g : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨character 1 * g.val, (lemma_5_1_5_b (p113_l29 1) g.property 0).2.2.1⟩

def scaledInput (b : ℂ) (g : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨fun t => b * g.val t, scalePeriodic b g.property⟩

def constantInput (b : ℂ) : ContinuousPeriodicFunction := ⟨fun _ => b, p109_l18 b⟩

theorem scaledCoefficient (b : ℂ) (g : ContinuousPeriodicFunction) (n : ℤ) :
    ContinuousFourierTransform (scaledInput b g) n = b * ContinuousFourierTransform g n :=
  (lemma_5_2_5_c g.property (p113_l29 n) g.property b).2

theorem differenceCoefficient (f g : ContinuousPeriodicFunction) (n : ℤ) :
    ContinuousFourierTransform (periodicDifference f g) n =
      ContinuousFourierTransform f n - ContinuousFourierTransform g n :=
  continuousInnerDifferenceLeft f g (characterFunction n)

/-- Both coefficients are the Darboux area of the same integrand. -/
theorem shiftedCoefficient (g : ContinuousPeriodicFunction) (n : ℤ) :
    ContinuousFourierTransform (modulateByFirst g) n = ContinuousFourierTransform g (n-1) := by
  have same : (fun t => (modulateByFirst g).val t * character (-n) t) =
      (fun t => g.val t * character (-(n-1)) t) := by
    funext t
    change character 1 t * g.val t * character (-n) t = _
    rw [show -(n-1) = 1 + -n by omega, characterAdd, Pi.mul_apply]
    ring
  have area := fourierCharacterArea (modulateByFirst g) n
  rw [same] at area
  exact area.unique (fourierCharacterArea g (n-1))

theorem constantCoefficient (b : ℂ) (n : ℤ) :
    ContinuousFourierTransform (constantInput b) n = if 0 = n then b else 0 := by
  have constant : constantInput b = scaledInput b (characterFunction 0) := by
    apply Subtype.ext
    funext t
    change b = b * character 0 t
    simp [characterZero]
  rw [constant, scaledCoefficient, ContinuousFourierTransform, (lemma_5_3_5 0 n).1]
  split <;> simp

theorem characterTelescoping (A : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ frequencyBand N, (A n - A (n+1)) = A (-N) - A (N+1) := by
  induction N with
  | zero => simp [frequencyBand]
  | succ N ih =>
    have he : frequencyBand (N+1) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (frequencyBand N)) := by
      ext n
      simp only [inFrequencyBand,Finset.mem_insert]
      omega
    have hl : -((N:ℤ)+1) ∉ insert ((N:ℤ)+1) (frequencyBand N) := by
      simp only [Finset.mem_insert,inFrequencyBand]
      omega
    have hr : (N:ℤ)+1 ∉ frequencyBand N := by rw [inFrequencyBand]; omega
    rw [he,Finset.sum_insert hl,Finset.sum_insert hr,ih,Nat.cast_succ,
      show -((N:ℤ)+1)+1 = -N by omega]
    ring

def quotientInput (f : ContinuousPeriodicFunction) (derivative : HasDerivAt f.val a x) :
    ContinuousPeriodicFunction :=
  ⟨characterQuotient f.val x a, characterQuotientContinuous f.property derivative⟩

theorem dividedCoefficient (f : ContinuousPeriodicFunction) (derivative : HasDerivAt f.val a x)
    (n : ℤ) :
    let g := quotientInput f derivative
    ContinuousFourierTransform f n - ContinuousFourierTransform (constantInput (f.val x)) n =
      ContinuousFourierTransform g (n-1) - character 1 x * ContinuousFourierTransform g n := by
  let g := quotientInput f derivative
  have identity : periodicDifference f (constantInput (f.val x)) =
      periodicDifference (modulateByFirst g) (scaledInput (character 1 x) g) := by
    apply Subtype.ext
    funext y
    change f.val y - f.val x = character 1 y * g.val y - character 1 x * g.val y
    rw [← sub_mul]
    exact characterQuotientIdentity f.property x y a
  rw [← differenceCoefficient, identity, differenceCoefficient, shiftedCoefficient, scaledCoefficient]

theorem dividedPartialSum (f : ContinuousPeriodicFunction) (derivative : HasDerivAt f.val a x)
    (N : ℕ) :
    let g := quotientInput f derivative
    continuousFourierSum N f x - f.val x =
      ContinuousFourierTransform g (-N-1) * character (-N) x -
      ContinuousFourierTransform g N * character (N+1) x := by
  let g := quotientInput f derivative
  let A (n : ℤ) := ContinuousFourierTransform g (n-1) * character n x
  have constant : (∑ n ∈ frequencyBand N,
      ContinuousFourierTransform (constantInput (f.val x)) n * character n x) = f.val x := by
    have included : (0:ℤ) ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem 0 included]
    · simp [constantCoefficient, characterZero]
    · intro n _ nonzero
      simp [constantCoefficient, Ne.symm nonzero]
  have expansion : continuousFourierSum N f x - f.val x =
      ∑ n ∈ frequencyBand N, (A n - A (n+1)) := by
    rw [continuousFourierSum, trigSumAt]
    conv_lhs => rhs; rw [← constant]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← sub_mul, dividedCoefficient f derivative n]
    unfold A g
    rw [add_sub_cancel_right, characterAdd, Pi.mul_apply]
    ring
  rw [expansion, characterTelescoping]
  unfold A
  rw [add_sub_cancel_right]

theorem coefficientVanish (g : ContinuousPeriodicFunction) (frequency : ℕ → ℤ)
    (injective : Function.Injective frequency) (phase : ℕ → ℤ) (x : ℝ) :
    Tendsto (fun N => ContinuousFourierTransform g (frequency N) * character (phase N) x)
      atTop (𝓝 0) := by
  have limit := ((theorem_5_5_4 g).1.summable.comp_injective injective).tendsto_atTop_zero.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_mul, characterUnitNorm, mul_one]
  simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using limit

/-- Differentiability at the single point x suffices for convergence there. -/
theorem remark_5_5_2_pointwise (f : ContinuousPeriodicFunction) (derivative : HasDerivAt f.val a x) :
    Tendsto (fun N => continuousFourierSum N f x) atTop (𝓝 (f.val x)) := by
  let g := quotientInput f derivative
  have left := coefficientVanish g (fun n => -(n:ℤ)-1)
    (by intro i j equal; simpa using equal) (fun n => -n) x
  have right := coefficientVanish g (fun n => (n:ℤ))
    (by intro i j equal; simpa using equal) (fun n => n+1) x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simp_rw [dividedPartialSum f derivative]
  simpa only [sub_zero] using left.sub right

abbrev DifferentiableFourierPointwise := @remark_5_5_2_pointwise

end

end Tao.Analysis2.Chapter05

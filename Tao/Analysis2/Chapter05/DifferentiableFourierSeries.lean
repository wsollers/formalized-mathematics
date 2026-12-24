import Tao.Analysis2.Chapter05.CharacterDividedDifference

/-! Remark 5.5.2 (PDF 121). Multiplication by the first character
shifts coefficients one place. The Fourier series at the base point
of the divided difference telescopes to two boundary terms, both
of which vanish by Plancherel. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology
open scoped ComplexConjugate

variable {f g : ℝ → ℂ} {x : ℝ} {a : ℂ}

theorem shiftedCoefficient (g : ℝ → ℂ) (n : ℤ) :
    FourierTransform (character 1 * g) n = FourierTransform g (n-1) := by
  unfold FourierTransform definition_5_3_7 PeriodicInner definition_5_2_1
  congr 1
  funext t
  rw [Pi.mul_apply,← characterNeg,← characterNeg,
    show -(n-1) = 1 + -n by omega,characterAdd,Pi.mul_apply]
  ring

theorem constantCoefficient (b : ℂ) (n : ℤ) :
    FourierTransform (fun _ => b) n = if 0 = n then b else 0 := by
  have he : (fun _ : ℝ => b) = fun t => b * character 0 t := by
    funext t
    simp [characterZero]
  rw [he,FourierTransform,definition_5_3_7,innerScaleLeft (p113_l29 0) (p113_l29 n) b,
    (lemma_5_3_5 0 n).1]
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

theorem dividedCoefficient (hf : ContinuousPeriodic f) (hd : HasDerivAt f a x) (n : ℤ) :
    let g := characterQuotient f x a
    FourierTransform f n - FourierTransform (fun _ => f x) n =
      FourierTransform g (n-1) - character 1 x * FourierTransform g n := by
  let g := characterQuotient f x a
  have hg : ContinuousPeriodic g := characterQuotientContinuous hf hd
  have he : f - (fun _ => f x) = character 1 * g - fun t => character 1 x * g t := by
    funext y
    rw [Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,characterQuotientIdentity hf x y a,sub_mul]
  have h := congrArg (fun u => PeriodicInner u (character n)) he
  change PeriodicInner (f - (fun _ => f x)) (character n) =
    PeriodicInner (character 1 * g - fun t => character 1 x * g t) (character n) at h
  rw [innerDifferenceLeft hf (p109_l18 _) (p113_l29 n),
    innerDifferenceLeft (lemma_5_1_5_b (p113_l29 1) hg 0).2.2.1
      (scalePeriodic _ hg) (p113_l29 n),innerScaleLeft hg (p113_l29 n)] at h
  exact h.trans (congrArg (fun z => z - character 1 x * FourierTransform g n)
    (shiftedCoefficient g n))

theorem dividedPartialSum (hf : ContinuousPeriodic f) (hd : HasDerivAt f a x) (N : ℕ) :
    let g := characterQuotient f x a
    fourierSum N f x - f x =
      FourierTransform g (-N-1) * character (-N) x -
      FourierTransform g N * character (N+1) x := by
  let g := characterQuotient f x a
  let A (n : ℤ) := FourierTransform g (n-1) * character n x
  have hc : (∑ n ∈ frequencyBand N, FourierTransform (fun _ => f x) n * character n x) = f x := by
    have hz : (0:ℤ) ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem 0 hz]
    · simp [constantCoefficient,characterZero]
    · intro n _ hn
      simp [constantCoefficient,Ne.symm hn]
  have ht : fourierSum N f x - f x = ∑ n ∈ frequencyBand N, (A n - A (n+1)) := by
    rw [fourierSum,trigSumAt]
    conv_lhs => rhs; rw [← hc]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← sub_mul,dividedCoefficient hf hd n]
    unfold A g
    rw [add_sub_cancel_right,characterAdd,Pi.mul_apply]
    ring
  rw [ht,characterTelescoping]
  unfold A
  rw [add_sub_cancel_right]

theorem coefficientVanish (hg : ContinuousPeriodic g) (φ : ℕ → ℤ)
    (hφ : Function.Injective φ) (ψ : ℕ → ℤ) (x : ℝ) :
    Tendsto (fun N => FourierTransform g (φ N) * character (ψ N) x) atTop (𝓝 0) := by
  have h := ((theorem_5_5_4 hg).1.summable.comp_injective hφ).tendsto_atTop_zero.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_mul,characterUnitNorm,mul_one]
  simpa only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

theorem remark_5_5_2_pointwise (hf : ContinuousPeriodic f) (hd : HasDerivAt f a x) :
    Tendsto (fun N => fourierSum N f x) atTop (𝓝 (f x)) := by
  have hg := characterQuotientContinuous hf hd
  have hl := coefficientVanish hg (fun n => -(n:ℤ)-1) (by intro i j h; simpa using h) (fun n => -n) x
  have hr := coefficientVanish hg (fun n => (n:ℤ)) (by intro i j h; simpa using h) (fun n => n+1) x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simp_rw [dividedPartialSum hf hd]
  simpa only [sub_zero] using hl.sub hr

abbrev DifferentiableFourierPointwise := @remark_5_5_2_pointwise

end

end Tao.Analysis2.Chapter05

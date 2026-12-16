import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.FejerLimit
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesCesaro

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
local notation "μ" => volume.restrict (Ioc (-π) π)
variable {f : ℝ → ℝ} {B : ℝ}

theorem helper_jump_integrable (C : Measurable f) (D : ∀ x, |f x| ≤ B) :
    Integrable f μ := by
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne C.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using D x)
noncomputable abbrev BoundedMonotoneIntegrability := @helper_jump_integrable

theorem helper_shift_bound (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π))
    {d : ℝ} (p : 0 < d) (h : d ≤ π) :
    (∫ t, |f (t+d) - f t| ∂μ) ≤ 4*B*d := by
  let s := Ioc (π-d) π
  let g := fun t => f (t+d)-f t
  let e := s.indicator (fun _ => 4*B)
  have J := helper_jump_integrable C D
  have A : Integrable (fun t => f (t+d)) μ := helper_jump_integrable
    (C.comp (measurable_id.add_const d)) (fun _ => D _)
  have G : Integrable g μ := A.sub J
  have E : Integrable e μ := (integrable_const _).indicator measurableSet_Ioc
  have Z : (∫ t, g t ∂μ) = 0 := by
    have L := P.intervalIntegral_add_eq (-π+d) (-π)
    rw [show -π+d+2*π = π+d by ring,show -π+2*π = π by ring,
      ← intervalIntegral.integral_comp_add_right] at L
    simp only [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)] at L
    unfold g
    rw [integral_sub A J,L,sub_self]
  have W : (∫ t, e t ∂μ) = 4*B*d := by
    unfold e
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
      (Ioc_subset_Ioc (by linarith [pi_pos]) le_rfl),setIntegral_const,smul_eq_mul,
      volume_real_Ioc_of_le (by linarith)]
    ring
  refine le_trans (integral_mono_ae G.abs (G.add E) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (π-d))] with t ht hn
    change |g t| ≤ g t + e t
    rcases lt_or_gt_of_ne hn with ht'|ht'
    · have Q : 0 ≤ g t := sub_nonneg.mpr (M ⟨ht.1.le,by linarith⟩
        ⟨by linarith [ht.1],by linarith⟩ (by linarith))
      rw [abs_of_nonneg Q,show e t = 0 from indicator_of_notMem
        (show t ∉ s from fun a => (not_lt.mpr ht'.le) a.1) _,add_zero]
    rw [show e t = 4*B from indicator_of_mem (show t ∈ s from ⟨ht',ht.2⟩) _]
    unfold g
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (D t)).2,(abs_le.mp (D (t+d))).1],
      by linarith [(abs_nonneg (f t)).trans (D t)]⟩
  · simp only [Pi.add_apply]
    rw [integral_add G E,Z,W,zero_add]
noncomputable abbrev MonotoneTranslationBound := @helper_shift_bound

theorem helper_mode_unit (m : ℤ) (x : ℝ) : ‖Mode m x‖ = 1 := by
  simp [Mode,definition_8_9_mode,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
noncomputable abbrev ModeNormOne := @helper_mode_unit

theorem helper_half_period {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : m = n ∨ m = -(n:ℤ))
    (t : ℝ) : Mode m (t+π/n) = -Mode m t := by
  have N : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Mode definition_8_9_mode
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  have H : (n:ℂ)*Complex.I*↑(π/(n:ℝ)) = π*Complex.I := by
    push_cast
    field_simp
  rcases hm with rfl|rfl
  · rw [Int.cast_natCast,H,Complex.exp_pi_mul_I,mul_neg_one]
  · rw [Int.cast_neg,Int.cast_natCast,neg_mul,neg_mul,neg_mul,H,Complex.exp_neg,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
noncomputable abbrev HalfPeriodSign := @helper_half_period

theorem exercise_8_17_bound (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π))
    {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : m = n ∨ m = -(n:ℤ)) :
    n*‖FourierCoefficient (fun x => ↑(f x)) m‖ ≤ B := by
  let d := π/(n:ℝ)
  have N : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < d := by unfold d; positivity
  have h : d ≤ π := div_le_self pi_pos.le N
  let g := fun t => (f t:ℂ)*Mode (-m) t
  have Q : Function.Periodic g (2*π) := fun t => by unfold g; rw [P t,definition_8_9_period _ t]
  have E : (∫ t, g (t+d) ∂μ) = ∫ t, g t ∂μ := by
    have V := Q.intervalIntegral_add_eq (-π+d) (-π)
    rw [show -π+d+2*π = π+d by ring,show -π+2*π = π by ring,
      ← intervalIntegral.integral_comp_add_right] at V
    simpa only [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)] using V
  have J : Measurable g := by unfold g Mode definition_8_9_mode; fun_prop
  have K (t : ℝ) : ‖g t‖ ≤ B := by
    unfold g
    simpa only [norm_mul,helper_mode_unit,mul_one,Complex.norm_real,Real.norm_eq_abs] using D t
  have I : Integrable g μ := Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    J.aestronglyMeasurable (Eventually.of_forall K)
  have U : Integrable (fun t => g (t+d)) μ := Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (J.comp (measurable_id.add_const d)).aestronglyMeasurable (Eventually.of_forall fun t => K _)
  have V : ‖(∫ t, g (t+d) + g t ∂μ)‖ ≤ 4*B*d := by
    apply le_trans (norm_integral_le_integral_norm _)
    convert! helper_shift_bound P C D M p h using 1
    apply integral_congr_ae
    filter_upwards with t
    have R : -m = n ∨ -m = -(n:ℤ) := by omega
    unfold g d
    rw [helper_half_period hn R, mul_neg,neg_add_eq_sub,← sub_mul,norm_mul,
      helper_mode_unit,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  rw [integral_add U I,E,← two_mul,norm_mul,Complex.norm_ofNat] at V
  unfold FourierCoefficient definition_8_9_coeff
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),norm_div,norm_mul,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  change (n:ℝ)*(‖∫ t, g t ∂μ‖/(2*π)) ≤ B
  unfold d at V
  field_simp at V ⊢
  linarith
noncomputable abbrev MonotoneFourierBound := @exercise_8_17_bound

theorem exercise_8_17_midpoint (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π))
    {x : ℝ} {a b : ℂ}
    (L : Tendsto (fun t => (f (x-t):ℂ)) (𝓝[>] 0) (𝓝 a))
    (R : Tendsto (fun t => (f (x+t):ℂ)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun n => FourierPartialSum (fun y => (f y:ℂ)) n x) atTop (𝓝 ((a+b)/2)) := by
  let g := fun y => (f y:ℂ)
  let s := fun n => FourierPartialSum g n x
  have T := exercise_8_16 (f := g) (fun t => by unfold g; rw [P t])
    (Complex.continuous_ofReal.measurable.comp C).aemeasurable
    (B := B) (fun t => by simpa [g] using D t) L R
  apply (Chapter03.helper_limit_iff s _).mp
  apply Chapter03.exercise_3_14e s _ (2*B) _ ((Chapter03.helper_limit_iff _ _).mpr T)
  intro n
  unfold Chapter03.exercise_3_14_weighted_difference
  cases n with
  | zero => simpa using mul_nonneg two_pos.le ((abs_nonneg _).trans (D x))
  | succ n =>
    let c := fun m => FourierCoefficient g m * Mode m x
    have E : s (n+1) - s n = c (n+1:ℕ) + c (-((n+1:ℕ):ℤ)) := by
      have S : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
          insert ((n+1:ℕ):ℤ) (insert (-((n+1:ℕ):ℤ)) (Finset.Icc (-(n:ℤ)) n)) := by
        ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
      unfold s FourierPartialSum definition_8_9_fourier TrigPartial definition_8_9_partial
      rw [S,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc];omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc];omega),← add_assoc,add_sub_cancel_right]
    simp only [Nat.succ_sub_one,E,norm_mul,Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) ?_
    unfold c
    rw [norm_mul,norm_mul,helper_mode_unit,helper_mode_unit,mul_one,mul_one,mul_add,two_mul]
    exact add_le_add (exercise_8_17_bound P C D M (Nat.succ_pos n) (Or.inl rfl))
      (exercise_8_17_bound P C D M (Nat.succ_pos n) (Or.inr rfl))
noncomputable abbrev MonotoneMidpointConvergence := @exercise_8_17_midpoint

theorem helper_negative_coeff (f : ℝ → ℝ) (m : ℤ) :
    FourierCoefficient (fun x => (↑((-f) x):ℂ)) m =
      -FourierCoefficient (fun x => (f x:ℂ)) m := by
  simp [FourierCoefficient,definition_8_9_coeff,neg_div]
noncomputable abbrev NegativeFourierCoefficient := @helper_negative_coeff

theorem helper_monotone_pair (P : Function.Periodic f (2*π)) (C : Measurable f)
    (D : ∀ x, |f x| ≤ B) (M : MonotoneOn f (Ico (-π) π) ∨ AntitoneOn f (Ico (-π) π))
    {x : ℝ} {a b : ℂ}
    (L : Tendsto (fun t => (f (x-t):ℂ)) (𝓝[>] 0) (𝓝 a))
    (R : Tendsto (fun t => (f (x+t):ℂ)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun n => FourierPartialSum (fun y => (f y:ℂ)) n x) atTop (𝓝 ((a+b)/2)) := by
  rcases M with H|H
  · exact exercise_8_17_midpoint P C D H L R
  have T := exercise_8_17_midpoint (f := -f) (B := B) (x := x) (a := -a) (b := -b)
    (fun x => by simp [P x]) C.neg (fun x => by simpa using D x)
    (fun _ hu _ hv e => neg_le_neg (H hu hv e))
    (by simpa using L.neg) (by simpa using R.neg)
  have E (n : ℕ) : FourierPartialSum (fun y => (↑((-f) y):ℂ)) n x =
      -FourierPartialSum (fun y => (f y:ℂ)) n x := by
    unfold FourierPartialSum definition_8_9_fourier TrigPartial definition_8_9_partial
    simp only [helper_negative_coeff,neg_mul,Finset.sum_neg_distrib]
  simp_rw [E] at T
  have U := T.neg
  rw [← neg_add,neg_div,neg_neg] at U
  simpa only [neg_neg] using U
noncomputable abbrev BothMonotonicityDirections := @helper_monotone_pair

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08

import Bridger.RealAnalysisConstructive.Chapter08.Coefficients
import Bridger.RealAnalysisConstructive.Chapter06.Inequalities

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set MeasureTheory intervalIntegral Filter
open scoped ComplexConjugate

variable {f g h : CF}
def energy (f : CF) := (∫ t in -π..π, ‖f t‖^2)/(2*π)
def definition_8_2_14 (f : CF) := √(energy f)
theorem p297_l79 (f : CF) : bracket f f = ↑(energy f) ∧ 0 ≤ energy f := by
  constructor
  · simp [bracket,definition_8_2_12,energy,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow,intervalIntegral.integral_ofReal]
  exact div_nonneg (integral_nonneg_of_forall orderPi (fun _ => sq_nonneg _)) (by positivity)

def spike (t : ℝ) : ℂ := if sin t = 0 then 1 else 0
theorem proposition_8_2_13_1_counterexample : Function.Periodic spike (2*π) ∧
    bracket spike spike = 0 ∧ spike 0 = 1 := by
  refine ⟨fun x => by simp [spike,sin_add_two_pi],?_,by simp [spike]⟩
  have n : volume (Set.range fun k : ℤ => (k:ℝ)*π) = 0 := (countable_range _).measure_zero _
  rw [(p297_l79 spike).1,energy,integral_of_le orderPi]
  have t : (fun x => ‖spike x‖^2) =ᵐ[volume.restrict (Ioc (-π) π)] 0 := by
    apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ Set.range (fun k : ℤ => (k:ℝ)*π) from
      ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using n)] with x i
    have h : sin x ≠ 0 := fun h => i (sin_eq_zero_iff.mp h)
    simp [spike,h]
  rw [MeasureTheory.integral_congr_ae t]; simp

theorem proposition_8_2_13_1_corrected
    (h : IntervalIntegrable (fun x => ‖f x‖^2) volume (-π) π) :
    bracket f f = 0 ↔ f =ᵐ[volume.restrict (Ioc (-π) π)] 0 := by
  rw [(p297_l79 f).1,Complex.ofReal_eq_zero,energy,div_eq_zero_iff,
    or_iff_left (by positivity : 2*π ≠ 0),
    integral_eq_zero_iff_of_le_of_nonneg_ae orderPi (Eventually.of_forall fun _ => sq_nonneg _) h]
  simp [Filter.EventuallyEq]

theorem proposition_8_2_13_2 (f g : CF) : bracket g f = conj (bracket f g) := by
  simp [bracket,definition_8_2_12,map_div₀,← intervalIntegral_conj,mul_comm,map_ofNat]

theorem proposition_8_2_13_3 (a b : ℂ) (u : Pairable f h) (v : Pairable g h) :
    bracket (fun t => a*f t+b*g t) h = a*bracket f h+b*bracket g h := by
  unfold bracket definition_8_2_12
  simp_rw [add_mul,mul_assoc]
  rw [integral_add (u.const_mul a) (v.const_mul b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]; ring
theorem proposition_8_2_13_4 (a b : ℂ) (u : Pairable f h) (v : Pairable g h) :
    bracket h (fun t => a*f t+b*g t) = conj a*bracket h f+conj b*bracket h g := by
  rw [proposition_8_2_13_2,proposition_8_2_13_3 a b u v,map_add,map_mul,map_mul,
    ← proposition_8_2_13_2,← proposition_8_2_13_2]

lemma pairs (u : ContinuousOn f D) (v : ContinuousOn g D) : Pairable f g :=
  (u.mul (continuous_star.comp_continuousOn v)).intervalIntegrable_of_Icc orderPi
def residual (f g : CF) : CF := fun t => f t-bracket f g*g t
lemma subtractProj (u : Pairable f h) (v : Pairable g h) :
    bracket (residual f g) h = bracket f h-bracket f g*bracket g h := by
  change bracket (fun t => f t-bracket f g*g t) h = _
  simpa [sub_eq_add_neg] using proposition_8_2_13_3 1 (-bracket f g) u v

theorem p298_l62_corrected (ff : Pairable f f) (fg : Pairable f g) (gf : Pairable g f)
    (gg : Pairable g g) (w : bracket g g = 1) :
    energy (residual f g) = energy f-‖bracket f g‖^2 := by
  have r : Pairable (residual f g) f := by
    simpa [Pairable,residual,sub_mul,mul_assoc] using ff.sub (gf.const_mul (bracket f g))
  have s : Pairable (residual f g) g := by
    simpa [Pairable,residual,sub_mul,mul_assoc] using fg.sub (gg.const_mul (bracket f g))
  have e := subtractProj (g := g) fg gg
  rw [w,mul_one,sub_self] at e
  apply Complex.ofReal_injective
  rw [← (p297_l79 _).1,subtractProj (f := f) (g := g) (h := residual f g)
    (by simpa [Pairable,residual,map_sub,map_mul,mul_sub,mul_left_comm,mul_assoc] using
      ff.sub (fg.const_mul (conj (bracket f g))))
    (by simpa [Pairable,residual,map_sub,map_mul,mul_sub,mul_left_comm,mul_assoc] using
      gf.sub (gg.const_mul (conj (bracket f g)))),
    proposition_8_2_13_2 (residual f g) g,e,proposition_8_2_13_2 (residual f g) f,
    subtractProj ff gf,proposition_8_2_13_2 f g,(p297_l79 f).1]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem p298_l62_counterexample : bracket (E 0) (E 0) = 1 ∧
    energy (fun t => (0:ℂ)-E 0 t) > energy (fun _ => 0) := by
  refine ⟨by simpa using proposition_8_2_15 0 0,?_⟩
  simp [energy]; field_simp; linarith [pi_pos]

theorem theorem_8_2_17_corrected {ι : Type} [DecidableEq ι] {v : ι → CF}
    (o : orthonormal v) (s : Finset ι) (ff : Pairable f f)
    (fg : ∀ i ∈ s, Pairable f (v i)) (gf : ∀ i ∈ s, Pairable (v i) f)
    (gg : ∀ i ∈ s, ∀ j ∈ s, Pairable (v i) (v j)) :
    ∑ i ∈ s, ‖bracket f (v i)‖^2 ≤ energy f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using (p297_l79 f).2
  | @insert i s hi ih =>
    have m := Finset.mem_insert_self i s
    have M {j} (p : j ∈ s) := Finset.mem_insert_of_mem p (b := i)
    have left {h} (u : Pairable f h) (w : Pairable (v i) h) : Pairable (residual f (v i)) h := by
      simpa [Pairable,residual,sub_mul,mul_assoc] using u.sub (w.const_mul (bracket f (v i)))
    have right {h} (u : Pairable h f) (w : Pairable h (v i)) : Pairable h (residual f (v i)) := by
      simpa [Pairable,residual,map_sub,map_mul,mul_sub,mul_left_comm,mul_assoc] using
        u.sub (w.const_mul (conj (bracket f (v i))))
    have t := ih (right (left ff (gf i m)) (left (fg i m) (gg i m i m)))
      (fun j p => left (fg j (M p)) (gg i m j (M p)))
      (fun j p => right (gf j (M p)) (gg j (M p) i m))
      (fun j p k q => gg j (M p) k (M q))
    rw [p298_l62_corrected ff (fg i m) (gf i m) (gg i m i m) (by simp [o i i])] at t
    rw [Finset.sum_insert hi,add_comm,← le_sub_iff_add_le]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j p => ?_)) t
    rw [subtractProj (fg j (M p)) (gg i m j (M p)),o,if_neg (by rintro rfl; contradiction)]
    simp

theorem theorem_8_2_17_counterexample :
    orthonormal (fun n : ℕ => E n) ∧
    (∀ n : ℕ, Function.Periodic (E n) (2*π)) ∧
    Function.Periodic (fun _ : ℝ => (1:ℂ)) (2*π) ∧
    (∫ _t in -π..π, ‖(1:ℂ)‖^2) ≠ definition_8_2_14 (fun _ => 1)^2 := by
  refine ⟨fun i j => by simpa using proposition_8_2_15 i j,?_,fun _ => rfl,?_⟩
  · intro n x
    simp [E,corollary_8_2_4,mul_add,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  rw [definition_8_2_14,sq_sqrt (p297_l79 _).2,energy]
  simp; field_simp; nlinarith [pi_gt_three]
theorem exercise_8_2_3 {v : ℕ → CF} (o : orthonormal v) (u : ContinuousOn f D)
    (w : ∀ n, ContinuousOn (v n) D) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), ‖bracket f (v k)‖^2 ≤ definition_8_2_14 f^2 := by
  rw [definition_8_2_14,sq_sqrt (p297_l79 _).2]
  exact theorem_8_2_17_corrected o _ (pairs u u) (fun i _ => pairs u (w i))
    (fun i _ => pairs (w i) u) (fun i _ j _ => pairs (w i) (w j))

abbrev FunctionRms := @definition_8_2_14
abbrev BracketPositivity := @p297_l79
abbrev PeriodicSpike := @proposition_8_2_13_1_counterexample
abbrev BracketDefiniteness := @proposition_8_2_13_1_corrected
abbrev HermitianBracket := @proposition_8_2_13_2
abbrev LinearBracket := @proposition_8_2_13_3
abbrev AntilinearBracket := @proposition_8_2_13_4
abbrev ProjectionDrop := @p298_l62_corrected
abbrev UnweightedProjectionFailure := @p298_l62_counterexample
abbrev FiniteBessel := @theorem_8_2_17_corrected
abbrev ConstantEnergyMismatch := @theorem_8_2_17_counterexample
abbrev BesselExercise := @exercise_8_2_3

end
end Bridger.RealAnalysisConstructive.Chapter08

import Bridger.RealAnalysisConstructive.Chapter08.Corners
import Bridger.RealAnalysisConstructive.Chapter08.Cells
import Bridger.RealAnalysisConstructive.Chapter07.Taylor
import Bridger.RealAnalysisConstructive.Chapter07.Abel
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Filter Set Topology MeasureTheory Chapter03 Chapter06 Chapter07 FourierTransform
open scoped Cardinal Convolution

theorem p288_l18 {R : ℝ} (p : 0 < R) : ¬∃ s, Rep s abs (Ioo (-R) R) := by
  rintro ⟨s,h⟩
  have d := (corollary_7_3_13 p h).2 (-(R/2)) (R/2) (by linarith) (by linarith)
  exact p288_l20 ((withinD d (x := 0) ⟨by linarith,by linarith⟩).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))).differentiableAt

local instance transformPeriod : Fact (0 < 2*π) := ⟨by positivity⟩
theorem p290_l33 : ∃ f : ℝ → ℝ, Function.Periodic f (2*π) ∧
    ¬∃ a b : ℕ → ℝ, ∀ x ∈ D, Tendsto (fun N => trigPrefix a b N x) atTop (𝓝 (f x)) := by
  classical
  let X := Ioo (-π) π
  let Pairs := (ℕ → ℝ) × (ℕ → ℝ)
  have c : Cardinal.mk (↥X) = Cardinal.mk Pairs := by
    unfold Pairs X
    rw [Cardinal.mk_Ioo_real (by linarith [pi_pos]),Cardinal.mk_prod,← Cardinal.power_def,
      Cardinal.mk_real,Cardinal.mk_nat,Cardinal.continuum_power_aleph0,
      Cardinal.lift_id,Cardinal.continuum_mul_self]
  obtain ⟨e⟩ := Cardinal.eq.mp c
  let g (x : ℝ) : ℝ := if i : x ∈ X then
      if Tendsto (fun N => trigPrefix (e ⟨x,i⟩).1 (e ⟨x,i⟩).2 N x) atTop (𝓝 1) then 0 else 1
    else 0
  refine ⟨wrap g,wrapPeriodic g,?_⟩
  rintro ⟨a,b,h⟩
  obtain ⟨⟨x,i⟩,w⟩ := e.surjective (a,b)
  have v := h x (Ioo_subset_Icc_self i)
  have r : wrap g x = g x := AddCircle.liftIco_coe_apply ⟨i.1.le,by linarith [i.2]⟩
  rw [r] at v
  unfold g at v
  rw [dif_pos i,w] at v
  dsimp only at v
  split at v
  · rename_i t; exact zero_ne_one (tendsto_nhds_unique v t)
  rename_i t; exact t v

theorem p301_l50 : ∃ f : ℝ → ℝ, Function.Periodic f (2*π) ∧ f 0 = 1 ∧
    Chapter05.RiemannValue f (-π) π 0 ∧
    ∀ n, definition_8_0_2 f n 0 = 0 := by
  let f (x : ℝ) := if sin x = 0 then (1:ℝ) else 0
  refine ⟨f,fun x => by simp [f],by simp [f],p297_l79_cells.2.1,?_⟩
  have z (g : ℝ → ℝ) : moment f g = 0 := by
    have m : volume (Set.range fun k : ℤ => (k:ℝ)*π) = 0 :=
      (countable_range _).measure_zero _
    have v : (fun x => f x*g x) =ᵐ[volume.restrict (Ioc (-π) π)] 0 := by
      apply ae_restrict_of_ae
      filter_upwards [show ∀ᵐ x ∂volume, x ∉ Set.range (fun k : ℤ => (k:ℝ)*π) from
        ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using m)] with x i
      simp [f,show sin x ≠ 0 from fun h => i (sin_eq_zero_iff.mp h)]
    rw [moment,intervalIntegral.integral_of_le orderPi,integral_congr_ae v]; simp
  intro n; simp [definition_8_0_2,Chapter08.term,A,B,z]

theorem p309_l36 {f g : ℝ → ℝ} {c : ℝ}
    (h : ∀ k, iteratedDeriv k f c = iteratedDeriv k g c) (n : ℕ) (x : ℝ) :
    Tpol f n c x = Tpol g n c x := by
  have t : jet f c = jet g c := funext fun k => by rw [jet,jet,h]
  rw [Tpol,definition_7_4_4,t]; rfl
theorem p309_l45 (f : CF) (k : ℤ) : (∀ t, ‖E (-k) t‖ = 1) ∧
    coeff f k = (∫ t in -π..π, f t*E (-k) t)/(2*π:ℂ) :=
  ⟨E_norm _,rfl⟩
theorem p310_l03 {f : ℝ → ℝ} :
    (¬Function.Periodic f (2*π) → ¬∃ a b, p288_l21 f a b) ∧
    (f (-π) ≠ f π → ¬∃ a b, ∀ x ∈ D, Tendsto (fun N => trigPrefix a b N x) atTop (𝓝 (f x))) := by
  constructor
  · rintro h ⟨_,_,u⟩; exact h (p288_l30 u)
  rintro h ⟨a,b,u⟩
  apply h; apply tendsto_nhds_unique (u _ ⟨le_rfl,orderPi⟩)
  apply (u _ ⟨orderPi,le_rfl⟩).congr'
  filter_upwards with N
  simp [trigPrefix,Chapter08.term,C,S,mul_neg,sin_nat_mul_pi]

def p310_l07 (f : CF) (s : ℝ) := ∫ t : ℝ, f t*cis (-(s*t))
theorem p310_l16 {f : CF} (h : Integrable f) (s : ℝ) :
    Integrable (fun t => f t*cis (-(s*t))) ∧ p310_l07 f s = 𝓕 f (s/(2*π)) := by
  refine ⟨h.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by unfold cis; fun_prop))
    (Eventually.of_forall fun t => (cis_norm _).le),?_⟩
  rw [p310_l07,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae; filter_upwards with t
  rw [show -2*π*t*(s/(2*π)) = -(s*t) by field_simp <;> ring,smul_eq_mul,mul_comm]; rfl

theorem p310_l17 {f : CF} {t : ℝ} (h : Integrable f) (v : Integrable (𝓕 f))
    (c : ContinuousAt f t) : f t = (1/(2*π:ℂ))*(∫ s : ℝ, p310_l07 f s*cis (s*t)) := by
  let g (s : ℝ) := p310_l07 f s*cis (s*t)
  calc
    f t = 𝓕⁻ (𝓕 f) t := (h.fourierInv_fourier_eq v c).symm
    _ = ∫ w : ℝ, g (2*π*w) := by
      rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae; filter_upwards with w
      unfold g; rw [(p310_l16 h _).2,mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0),
        show -2*π*w*(-t) = 2*π*w*t by ring,smul_eq_mul,mul_comm]; rfl
    _ = _ := by
      rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity : 0 < (2*π)⁻¹),Complex.real_smul]
      push_cast; simp [g,one_div]
theorem p310_l24 {f g : CF} (u : Continuous f) (v : Continuous g) (h : Integrable f)
    (k : Integrable g) (i : Integrable (𝓕 f)) (j : Integrable (𝓕 g)) (e : p310_l07 f = p310_l07 g) :
    f = g := by
  funext t; rw [p310_l17 h i u.continuousAt,p310_l17 k j v.continuousAt,e]
theorem p310_l26 {f g : CF} (h : Integrable f) (k : Integrable g) (s : ℝ) :
    p310_l07 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) s = p310_l07 f s*p310_l07 g s := by
  rw [(p310_l16 h _).2,(p310_l16 k _).2,← Real.fourier_mul_convolution_eq h k,
    Real.fourier_real_eq_integral_exp_smul,p310_l07]
  apply integral_congr_ae; filter_upwards with t
  rw [show -2*π*t*(s/(2*π)) = -(s*t) by field_simp <;> ring,smul_eq_mul,mul_comm]; rfl

theorem exercise_8_3_2 (u v : SeqR) :
    let w := fun n => ∑ k ∈ Finset.range (n+1), u (n-k)*v k
    w = cauchyProduct u v ∧
    (∀ x, terms w x = cauchyProduct (terms u x) (terms v x)) ∧
    (∀ L M, SumTo u L → SumTo v M → Conv w → SumTo w (L*M)) := by
  dsimp only
  have e : (fun n => ∑ k ∈ Finset.range (n+1), u (n-k)*v k) = cauchyProduct u v := by
    funext n
    rw [cauchyProduct,← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k i => ?_
    have j := Finset.mem_range.mp i
    rw [show n+1-1-k = n-k by omega,show n-(n-k) = k by omega]
  rw [e]
  exact ⟨rfl,p263_l23 u v,fun _ _ a b c => exercise_7_3_10 a b c⟩

abbrev PowerCorner := @p288_l18
abbrev PeriodicDiagonal := @p290_l33
abbrev WrongPointValue := @p301_l50
abbrev LocalJet := @p309_l36
abbrev GlobalAverages := @p309_l45
abbrev PeriodMismatch := @p310_l03
abbrev AngularTransform := @p310_l07
abbrev TransformExists := @p310_l16
abbrev AngularInversion := @p310_l17
abbrev SameData := @p310_l24
abbrev TransformOfConvolution := @p310_l26
abbrev DiscreteConvolution := @exercise_8_3_2

end
end Bridger.RealAnalysisConstructive.Chapter08

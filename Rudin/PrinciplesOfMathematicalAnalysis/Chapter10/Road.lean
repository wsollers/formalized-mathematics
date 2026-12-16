import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SegmentPotential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "F" => definition_10_11_integral
variable {n : ℕ} {E : Set (R n)}
variable {ω : (Fin 1 → Fin n) → (R n) → ℝ}
local notation "L" => helper_covector
local notation "P" => helper_segment_period

def helper_path_density (ω : (Fin 1 → Fin n) → (R n) → ℝ) (γ : ℝ → R n) (t : ℝ) :=
  L ω (γ t) (deriv γ t)
noncomputable abbrev OneFormVelocity := @helper_path_density
local notation "D" => helper_path_density

def helper_road (E : Set (R n)) (ω : (Fin 1 → Fin n) → (R n) → ℝ) (x y : R n) (u : ℝ) :=
  ∃ (a : ℝ) (γ : ℝ → R n), 0 ≤ a ∧ ContDiff ℝ 1 γ ∧ (∀ t, γ t ∈ E) ∧
    (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ a, γ t = y) ∧ (∫ t in (0:ℝ)..a, D ω γ t) = u
noncomputable abbrev StoppedCurvePeriod := @helper_road
local notation "H" => helper_road
variable {x y z : R n} {u v : ℝ}

theorem helper_road_reverse (p : H E ω x y u) : H E ω y x (-u) := by
  obtain ⟨a,g,b,c,m,h,j,rfl⟩ := p
  refine ⟨a,fun t => g (a-t),b,c.comp (by fun_prop),fun _ => m _,
    fun t ht => j _ (by linarith),fun t ht => h _ (by linarith),?_⟩
  have q (t : ℝ) : D ω (fun s => g (a-s)) t = -D ω g (a-t) := by
    have d := ((c.differentiable one_ne_zero _).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_sub a)).deriv
    unfold helper_path_density
    simp [Function.comp_def] at d
    rw [d]; simp
  simp_rw [q]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
  simp
noncomputable abbrev ReverseStoppedCurve := @helper_road_reverse

theorem helper_road_join (l : ∀ I, ContinuousOn (ω I) E) (p : H E ω x y u) (q : H E ω y z v) :
    H E ω x z (u+v) := by
  obtain ⟨a,g,b,c,m,h,j,rfl⟩ := p
  obtain ⟨A,G,B,C,M,H₀,J,rfl⟩ := q
  let f := fun t => g t + G (t-a) - y
  have left (t : ℝ) (ht : t ≤ a) : f t = g t := by simp [f,H₀ _ (sub_nonpos.mpr ht)]
  have right (t : ℝ) (ht : a ≤ t) : f t = G (t-a) := by simp [f,j _ ht]
  have cf : ContDiff ℝ 1 f := (c.add (C.comp (by fun_prop))).sub contDiff_const
  have mf (t) : f t ∈ E := by
    rcases le_total t a with h'|h'
    · rw [left t h']; exact m _
    rw [right t h']; exact M _
  refine ⟨a+A,f,add_nonneg b B,cf,mf,fun t ht => (left t (ht.trans b)).trans (h _ ht),
    fun t ht => (right t (by linarith)).trans (J _ (by linarith)),?_⟩
  have e : Continuous (D ω f) := by
    exact ((helper_covector_cont l).comp_continuous cf.continuous mf).clm_apply
      (cf.continuous_deriv le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (e.intervalIntegrable 0 a)
    (e.intervalIntegrable a (a+A))]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le b
    intro t ht
    have w : f =ᶠ[𝓝 t] g := eventually_of_mem (gt_mem_nhds ht.2) fun s hs => left s (le_of_lt hs)
    unfold helper_path_density
    rw [w.eq_of_nhds,w.deriv_eq]
  trans ∫ t in a..a+A, D ω G (t-a)
  · apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro t ht
    have w : f =ᶠ[𝓝 t] fun s => G (s-a) :=
      eventually_of_mem (lt_mem_nhds ht.1) fun s hs => right s (le_of_lt hs)
    have d := ((C.differentiable one_ne_zero _).hasDerivAt.scomp t
      ((hasDerivAt_id' t).sub_const a)).deriv
    simp [Function.comp_def] at d
    unfold helper_path_density
    rw [w.eq_of_nhds,w.deriv_eq,d]
  rw [intervalIntegral.integral_comp_sub_right];simp
noncomputable abbrev JoinStoppedCurves := @helper_road_join

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

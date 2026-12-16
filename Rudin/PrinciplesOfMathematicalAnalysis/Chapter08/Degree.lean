import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Stability

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Complex Real
variable {f : ℂ → ℂ} {c : ℂ}

def helper_orbit (r t : ℝ) := (r : ℂ) * cexp (t * I)
noncomputable abbrev RadiusOrbit := @helper_orbit

theorem helper_orbit_norm (r t : ℝ) : ‖helper_orbit r t‖ = |r| := by
  simp [helper_orbit]
noncomputable abbrev RadiusOrbitNorm := @helper_orbit_norm

theorem helper_orbit_end (r : ℝ) : helper_orbit r 0 = helper_orbit r (2 * π) := by
  simp [helper_orbit, Complex.exp_two_pi_mul_I]
noncomputable abbrev RadiusOrbitEndpoints := @helper_orbit_end

theorem exercise_8_27_constant (hf : Continuous f) (hn : ∀ z, f z ≠ 0) (r : ℝ) :
    helper_index 0 (2 * π) (fun t => f (helper_orbit r t)) = 0 := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(ℂ, ℂ)) (a₀ := 0) (Complex.exp_log (hn 0)) hn
  have H : helper_lift 0 (2 * π) (fun t => f (helper_orbit r t))
      (fun t => G (helper_orbit r t)) :=
    ⟨G.continuous.comp (by unfold helper_orbit; fun_prop : Continuous (helper_orbit r))
      |>.continuousOn, fun t _ => congrFun hG _⟩
  rw [helper_index_eq two_pi_pos.le H, helper_orbit_end, sub_self, zero_div]
noncomputable abbrev NonvanishingCircleIndex := @exercise_8_27_constant

theorem exercise_8_27_large (hf : Continuous f) (hc : c ≠ 0) (n : ℕ)
    (H : Tendsto (fun z : ℂ => f z / z ^ n) (comap norm atTop) (𝓝 c)) :
    ∀ᶠ r : ℝ in atTop, helper_index 0 (2 * π) (fun t => f (helper_orbit r t)) = n := by
  have A := H.div_const c
  rw [div_self hc] at A
  have S := eventually_comap.mp (A.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  filter_upwards [S, eventually_gt_atTop 0] with r hr p
  let g := fun t => c * helper_orbit r t ^ n
  have C : Continuous g := by unfold g helper_orbit; fun_prop
  have N (t : ℝ) : g t ≠ 0 := by
    unfold g helper_orbit
    exact mul_ne_zero hc (pow_ne_zero _ (mul_ne_zero (by exact_mod_cast p.ne') (exp_ne_zero _)))
  rw [helper_index_ratio (f := g) (g := fun t => f (helper_orbit r t)) two_pi_pos.le C.continuousOn
    (by unfold g; rw [helper_orbit_end]) (fun t _ => N t)
    (hf.comp (by unfold helper_orbit; fun_prop : Continuous (helper_orbit r))).continuousOn
    (by simp only [Function.comp_apply, helper_orbit_end]) (by
      intro t _
      have e := hr (helper_orbit r t) (by rw [helper_orbit_norm, abs_of_pos p])
      unfold g
      rw [mul_comm c, ← div_div]; exact e )]
  let L : ℝ → ℂ := fun t => Complex.log (c * (r : ℂ) ^ n) + n * (t * I)
  have J : helper_lift 0 (2 * π) g L := by
    refine ⟨by unfold L; fun_prop, fun t _ => ?_⟩
    unfold L g helper_orbit
    rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast p.ne'))),
      Complex.exp_nat_mul, mul_pow, mul_assoc]
  rw [helper_index_eq two_pi_pos.le J]
  unfold L
  push_cast
  field_simp [Real.pi_ne_zero]
  ring
noncomputable abbrev LargeCircleIndex := @exercise_8_27_large

theorem exercise_8_27 (hf : Continuous f) (hc : c ≠ 0) {n : ℕ} (p : 0 < n)
    (H : Tendsto (fun z : ℂ => f z / z ^ n) (comap norm atTop) (𝓝 c)) :
    ∃ z, f z = 0 := by
  by_contra! hn
  obtain ⟨r, hr⟩ := (exercise_8_27_large hf hc n H).exists
  rw [exercise_8_27_constant hf hn] at hr
  exact p.ne (by exact_mod_cast hr)
noncomputable abbrev AsymptoticRoot := @exercise_8_27

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08

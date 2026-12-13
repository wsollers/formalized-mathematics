import Abbott.UnderstandingAnalysis.Chapter05.Derivative

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
open Real Chapter04
noncomputable def S (x : ℝ) := sin (1/x)
noncomputable def C (x : ℝ) := cos (1/x)
noncomputable def powerSin (n : ℕ) (x : ℝ) := x^n*S x
theorem phaseCos (a : ℝ) (n : ℕ) : C (phase a (2*π) n) = cos a := by
  simp [C,phase,cos_add_nat_mul_two_pi]
theorem phaseRight (a : ℝ) : Tendsto (phase a (2*π)) atTop (𝓝[>] 0) := phaseLimit _ (by positivity)
theorem noCosLimit : ¬ ∃ l, Tendsto C (𝓝[>] 0) (𝓝 l) := by
  refine corollary_4_2_5 (phaseRight 0) (phaseRight π) (L := 1) (M := -1) ?_ ?_ (by norm_num)
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseCos,cos_zero]
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseCos,cos_pi]
theorem sinAway (hx : a ≠ 0) : HasDerivAt S (C a*(-1/a^2)) a :=
  (Real.hasDerivAt_sin _).comp a (exercise_5_2_3_a hx)
theorem cosAway (hx : a ≠ 0) : HasDerivAt C (-S a*(-1/a^2)) a :=
  (Real.hasDerivAt_cos _).comp a (exercise_5_2_3_a hx)
theorem damped {F : Filter ℝ} (h : Tendsto f F (𝓝 0)) (g : ℝ → ℝ)
    (hg : ∀ x, |g x| ≤ 1) : Tendsto (fun x => f x*g x) F (𝓝 0) :=
  exercise_4_2_7 h (Eventually.of_forall hg)
theorem dampSin (n : ℕ) (hn : n ≠ 0) : Tendsto (powerSin n) (𝓝 0) (𝓝 0) :=
  damped (by simpa [hn] using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow n)
    _ (fun _ => abs_sin_le_one _)
theorem dampCos : Tendsto (fun x => x*C x) (𝓝 0) (𝓝 0) :=
  damped tendsto_id _ fun _ => abs_cos_le_one _
theorem powOrigin (n : ℕ) (hn : n ≠ 0) : HasDerivAt (powerSin (n+1)) 0 0 := by
  rw [theorem_P156L012]
  refine ((dampSin n hn).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : x ≠ 0 := hx
  simp only [powerSin,pow_succ,mul_zero,zero_mul,sub_zero]
  field_simp
theorem powSmooth (n : ℕ) (hn : n ≠ 0) : Differentiable ℝ (powerSin (n+1)) := by
  intro x
  by_cases h : x = 0
  · subst x; exact (powOrigin n hn).differentiableAt
  exact ((hasDerivAt_pow _ x).mul (sinAway h)).differentiableAt

theorem theorem_P157L041 : ¬ ContinuousAt S 0 := fun h => example_4_2_6 ⟨_,h.tendsto.mono_left nhdsWithin_le_nhds⟩
abbrev UndampedDiscontinuity := @theorem_P157L041

theorem theorem_P157L044 : Continuous (powerSin 1) ∧ ¬ DifferentiableAt ℝ (powerSin 1) 0 := by
  refine ⟨by unfold powerSin; simpa [S] using example_4_3_6,fun h => ?_⟩
  apply example_4_2_6
  refine ⟨_,(theorem_P156L012.mp h.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [powerSin,S,show x ≠ 0 from hx]
abbrev FirstPowerCorner := @theorem_P157L044

theorem theorem_P157L052 : HasDerivAt (powerSin 2) 0 0 := powOrigin 1 one_ne_zero
abbrev SecondPowerOrigin := @theorem_P157L052

theorem theorem_P157L059 (x : ℝ) (hx : x ≠ 0) : HasDerivAt (powerSin 2) (-C x+2*x*S x) x := by
  convert! (hasDerivAt_pow 2 x).mul (sinAway hx) using 1
  norm_num; field_simp; ring
abbrev SecondPowerDerivative := @theorem_P157L059

theorem theorem_P158L013 : Differentiable ℝ (powerSin 2) ∧ ¬ ∃ l, Tendsto (deriv (powerSin 2)) (𝓝[>] 0) (𝓝 l) := by
  refine ⟨powSmooth 1 one_ne_zero,?_⟩
  rintro ⟨l,h⟩
  apply noCosLimit
  refine ⟨_,(((dampSin 1 one_ne_zero).const_mul 2).mono_left nhdsWithin_le_nhds |>.sub h).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(theorem_P157L059 x (show 0 < x from hx).ne').deriv,powerSin,pow_one]; ring
abbrev EssentialDerivativeOscillation := @theorem_P158L013

theorem badDerivative : ¬ ContinuousAt (deriv (powerSin 2)) 0 :=
  fun h => theorem_P158L013.2 ⟨_,h.tendsto.mono_left nhdsWithin_le_nhds⟩
noncomputable def tipped (x : ℝ) := x/2 + powerSin 2 x
theorem tippedSmooth : Differentiable ℝ tipped := (differentiable_id.div_const 2).add theorem_P158L013.1
theorem tippedOrigin : deriv tipped 0 = 1/2 := by
  exact (((hasDerivAt_id' (0:ℝ)).div_const 2).add theorem_P157L052).deriv.trans (add_zero _)
theorem tippedNegative : ∀ᶠ n in atTop, deriv tipped (phase 0 (2*π) n) < 0 := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp (phaseRight 0)).2] with n hn
  let x := phase 0 (2*π) n
  have e := (((hasDerivAt_id' x).div_const 2).add (theorem_P157L059 x (show 0 < x from hn).ne')).deriv
  change deriv tipped x = _ at e
  change deriv tipped x < 0
  rw [e]
  have he : S x = 0 := (phaseSine 0 n).trans sin_zero
  rw [he,phaseCos,cos_zero]; norm_num

theorem exercise_5_2_9_b : Differentiable ℝ tipped ∧ 0 < deriv tipped 0 ∧ ∀ U ∈ 𝓝 (0:ℝ), ∃ y ∈ U, deriv tipped y < 0 := by
  refine ⟨tippedSmooth,by rw [tippedOrigin]; norm_num,fun U hU => ?_⟩
  obtain ⟨n,hn,ht⟩ := (((phaseRight 0).mono_right nhdsWithin_le_nhds |>.eventually hU).and tippedNegative).exists
  exact ⟨_,hn,ht⟩
abbrev PositiveDerivativeNotPersistent := @exercise_5_2_9_b

theorem exercise_5_2_10 (U : Set ℝ) (ho : IsOpen U) (hu : 0 ∈ U) : ¬ MonotoneOn tipped U := by
  obtain ⟨y,hy,h⟩ := exercise_5_2_9_b.2.2 U (ho.mem_nhds hu)
  intro m
  have k := m.derivWithin_nonneg (x := y)
  rw [derivWithin_of_isOpen ho hy] at k
  exact h.not_ge k
abbrev NoMonotoneNeighborhood := @exercise_5_2_10

theorem thirdFormula : deriv (powerSin 3) = fun x => 3*powerSin 2 x - x*C x := by
  funext x
  by_cases h : x = 0
  · subst x; rw [(powOrigin 2 (by decide)).deriv]; simp [powerSin]
  apply HasDerivAt.deriv
  convert! (hasDerivAt_pow 3 x).mul (sinAway h) using 1
  norm_num [powerSin]; field_simp; ring

theorem exercise_5_2_7_b : Differentiable ℝ (powerSin 3) ∧ Continuous (deriv (powerSin 3)) ∧
    ¬ DifferentiableAt ℝ (deriv (powerSin 3)) 0 := by
  rw [thirdFormula]
  refine ⟨powSmooth 2 (by decide),?_,fun h => ?_⟩
  · refine (continuous_const.mul theorem_P158L013.1.continuous).sub ?_
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x = 0
    · subst x; rw [ContinuousAt,zero_mul]; exact dampCos
    exact continuousAt_id.mul (cosAway hx).continuousAt
  · have h' : DifferentiableAt ℝ (fun x => x*C x) 0 := by
      simpa [Pi.sub_def] using (((theorem_P158L013.1 0).const_mul 3).sub h)
    apply noCosLimit
    refine ⟨_,((theorem_P156L012.mp h'.hasDerivAt).mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun y hy => (show 0 < y from hy).ne'))).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [(show 0 < x from hx).ne']
abbrev ContinuousFirstOnly := @exercise_5_2_7_b

theorem fourthFormula : deriv (powerSin 4) = fun x => 4*powerSin 3 x - x^2*C x := by
  funext x
  by_cases h : x = 0
  · subst x; rw [(powOrigin 3 (by decide)).deriv]; simp [powerSin]
  apply HasDerivAt.deriv
  convert! (hasDerivAt_pow 4 x).mul (sinAway h) using 1
  norm_num [powerSin]; field_simp; ring
theorem secondFormula (x : ℝ) :
    HasDerivAt (deriv (powerSin 4)) (12*powerSin 2 x-6*(x*C x)-S x) x := by
  rw [fourthFormula]
  by_cases h : x = 0
  · subst x
    have t : HasDerivAt (fun x => x^2*C x) 0 0 := by
      rw [theorem_P156L012]
      refine (dampCos.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : x ≠ 0 := hx
      simp; field_simp
    simpa [powerSin,S,Pi.sub_def] using (((powOrigin 2 (by decide)).const_mul 4).sub t)
  convert! ((((hasDerivAt_pow 3 x).mul (sinAway h)).const_mul 4).sub
    ((hasDerivAt_pow 2 x).mul (cosAway h))) using 1
  norm_num [powerSin]; field_simp; ring

theorem exercise_5_2_7_c : Differentiable ℝ (powerSin 4) ∧ Differentiable ℝ (deriv (powerSin 4)) ∧
    ¬ ContinuousAt (deriv (deriv (powerSin 4))) 0 := by
  refine ⟨powSmooth 3 (by decide),fun x => (secondFormula x).differentiableAt,fun h => ?_⟩
  apply theorem_P157L041
  have ht : ContinuousAt (fun x => x*C x) 0 := by rw [ContinuousAt,zero_mul]; exact dampCos
  have k := (((theorem_P158L013.1 0).continuousAt.const_mul 12).sub (ht.const_mul 6)).sub h
  rw [show deriv (deriv (powerSin 4)) = _ from funext fun x => (secondFormula x).deriv] at k
  simpa [Pi.sub_def] using k
abbrev DiscontinuousSecond := @exercise_5_2_7_c

end Abbott.UnderstandingAnalysis.Chapter05

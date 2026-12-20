import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Extrema

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Complex Filter Metric InnerProductSpace Chapter02 Chapter03 Chapter04
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {u : ℂ → ℝ} {F : ℂ → ℂ} {p : ℂ}

theorem exercise_7_1_2_a : HarmonicConjugate im (fun z => -z.re) univ := by
  apply ofPair isOpen_univ
  rw [show pair im (fun z => -z.re) = fun z => -I*z by funext z; apply Complex.ext <;> simp [pair]]
  exact fun z _ => differentiableAt_id.const_mul _
abbrev ConjugateOfHeight := exercise_7_1_2_a

theorem exercise_7_1_2_b : HarmonicConjugate (fun z => z.re*z.im)
    (fun z => (z.im^2-z.re^2)/2) univ := by
  apply ofPair isOpen_univ
  rw [show pair (fun z => z.re*z.im) (fun z => (z.im^2-z.re^2)/2) =
    fun z => -I*z^2/2 by funext z; apply Complex.ext <;> simp [pair,sq,div_re,div_im] <;> ring]
  intro z _; fun_prop
abbrev ConjugateOfProduct := exercise_7_1_2_b

lemma angleRight (z : ℂ) (hz : 0 < z.re) :
    Real.arctan (z.im/z.re) = z.arg := by
  obtain ⟨l,r⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← tan_arg,Real.arctan_tan l r]

theorem exercise_7_1_2_c : HarmonicConjugate (fun z => Real.arctan (z.im/z.re))
    (fun z => -Real.log ‖z‖) {z | z.re ≠ 0} := by
  apply ofPair (isOpen_ne_fun continuous_re continuous_const)
  intro z hz
  rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with n | n
  · have d : DifferentiableAt ℂ (fun w => -I*log (-w)) z :=
      (differentiableAt_id.neg.clog (mem_slitPlane_iff.mpr (Or.inl (by simpa)))).const_mul _
    apply d.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds n)] with w hw
    have e := angleRight (-w) (by simpa)
    simp only [neg_im,neg_re,neg_div_neg_eq] at e
    apply Complex.ext <;> simp [pair,e,log_re,log_im]
  · have d : DifferentiableAt ℂ (fun w => -I*log w) z :=
      (differentiableAt_id.clog (mem_slitPlane_iff.mpr (Or.inl n))).const_mul _
    apply d.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds n)] with w hw
    apply Complex.ext <;> simp [pair,angleRight w hw,log_re,log_im]
abbrev ConjugateOfArctangent := exercise_7_1_2_c

theorem exercise_7_1_2_d : HarmonicConjugate (fun z => z.re/(z.re^2+z.im^2))
    (fun z => -z.im/(z.re^2+z.im^2)) {0}ᶜ := by
  apply ofPair isOpen_compl_singleton
  rw [show pair (fun z => z.re/(z.re^2+z.im^2)) (fun z => -z.im/(z.re^2+z.im^2)) =
    fun z => z⁻¹ by funext z; apply Complex.ext <;> simp only [pair,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,inv_re,inv_im,normSq_apply,sq,neg_div]; all_goals ring]
  exact fun z hz => (differentiableAt_fun_id (𝕜 := ℂ) (x := z)).inv (show z ≠ 0 from hz)
abbrev ConjugateOfReciprocalPart := exercise_7_1_2_d

theorem exercise_7_1_3 (s : Simply U) (h : Harmonic u U) :
    ∃ F, Holomorphic F U ∧ (∀ z ∈ U, F z ≠ 0) ∧ ∀ z ∈ U, u z = Real.log ‖F z‖ := by
  obtain ⟨G,d,e⟩ := proposition_7_1_2 s h
  exact ⟨exp ∘ G,fun z hz => (d z hz).cexp,fun z _ => exp_ne_zero _,
    fun z hz => by simpa [norm_exp] using (e hz).symm⟩
abbrev ExponentialLift := @exercise_7_1_3

lemma pullAt (h : HarmonicAt u (F p)) (d : AnalyticAt ℂ F p) : HarmonicAt (u ∘ F) p := by
  obtain ⟨G,g,e⟩ := localLift h
  exact (harmonicAt_congr_nhds (e.comp_tendsto d.continuousAt)).mp (g.comp d).harmonicAt_re

theorem exercise_7_1_4_a (o : IsOpen U) (d : Holomorphic F U) (m : MapsTo F U V)
    (h : Harmonic u V) : Harmonic (u ∘ F) U :=
  fun z hz => pullAt (h _ (m hz)) (((p027_l15 o).mp d).analyticAt (o.mem_nhds hz))
abbrev PullbackHarmonic := @exercise_7_1_4_a

theorem exercise_7_1_4_b (o : IsOpen U) (v : IsOpen V) (b : Biholomorphism F U V) :
    Harmonic u V ↔ Harmonic (u ∘ F) U := by
  refine ⟨exercise_7_1_4_a o b.2.1 b.1.mapsTo,fun h => ?_⟩
  obtain ⟨G,i,d⟩ := b.2.2
  have m : MapsTo G V U := by
    intro z hz; obtain ⟨w,hw,rfl⟩ := b.1.surjOn hz; rwa [i.1 hw]
  exact harmCongr v (exercise_7_1_4_a v d m h) (fun z hz => congrArg u (i.2 hz))
abbrev BiholomorphicInvariance := @exercise_7_1_4_b

lemma mirrorAt (h : HarmonicAt u (conj p)) : HarmonicAt (u ∘ conj) p := by
  obtain ⟨G,d,e⟩ := localLift h
  have a : AnalyticAt ℂ (conj ∘ G ∘ conj) p := by
    apply DifferentiableOn.analyticAt (s := {z | AnalyticAt ℂ G (conj z)})
    · exact fun z hz => (show DifferentiableAt ℂ (conj ∘ G ∘ conj) z by
        simpa only [conj_conj] using (show AnalyticAt ℂ G (conj z) from hz).differentiableAt.conj_conj).differentiableWithinAt
    · exact continuous_conj.continuousAt.preimage_mem_nhds d.eventually_analyticAt
  apply (harmonicAt_congr_nhds _).mp a.harmonicAt_re
  filter_upwards [e.comp_tendsto (continuous_conj.tendsto p)] with w hw
  simpa using hw

theorem exercise_7_1_5 (h : Harmonic u (ball 0 1)) :
    Harmonic (fun z => u (z / (‖z‖:ℂ)^2)) (closedBall 0 1)ᶜ := by
  have d : Harmonic ((u ∘ conj) ∘ fun z => z⁻¹) (closedBall 0 1)ᶜ := by
    intro z hz
    have a : 1 < ‖z‖ := by simpa [mem_closedBall] using hz
    exact pullAt (mirrorAt (h _ (by simpa [mem_ball,norm_inv] using inv_lt_one_of_one_lt₀ a)))
      (analyticAt_id.inv (norm_pos_iff.mp (one_pos.trans a)))
  apply harmCongr isClosed_closedBall.isOpen_compl d
  intro z hz
  have n : z ≠ 0 := by rintro rfl; simp at hz
  simp only [Function.comp_apply,map_inv₀,← Complex.mul_conj']
  congr 1; field_simp
abbrev InversionInUnitCircle := @exercise_7_1_5

theorem exercise_7_1_7_a (h : Harmonic u univ) :
    ∃ F, Holomorphic F {0}ᶜ ∧ ∀ z ∈ sphere (0:ℂ) 1, F z = (u z : ℂ) := by
  obtain ⟨G,d,e⟩ := h.exists_analyticOnNhd_univ_re_eq
  let L : ℂ → ℂ := conj ∘ G ∘ conj
  have l (z : ℂ) : DifferentiableAt ℂ L z := by
    simpa only [conj_conj] using (d (conj z) trivial).differentiableAt.conj_conj
  refine ⟨fun z => (G z + L z⁻¹)/2,fun z hz =>
    ((d z trivial).differentiableAt.add ((l _).comp z ((differentiableAt_fun_id (𝕜 := ℂ) (x := z)).inv (show z ≠ 0 from hz)))).div_const _,?_⟩
  intro z hz
  have n : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have i : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj',n]; norm_num)
  rw [← e]; dsimp only; rw [i]
  apply Complex.ext <;> simp [L,div_re,div_im] <;> ring
abbrev ReflectedEntireTrace := @exercise_7_1_7_a

theorem exercise_7_1_9 (h : Harmonic u univ) (n : ∀ z, 0 ≤ u z) :
    ∀ z, u z = u 0 := by
  obtain ⟨F,d,e⟩ := h.exists_analyticOnNhd_univ_re_eq
  obtain ⟨a,l⟩ := boundedConstant (f := fun z => exp (-F z))
    (fun z => (d z trivial).differentiableAt.neg.cexp) (M := 1)
    (fun z => by simpa [norm_exp,← e] using n z)
  intro z
  simpa [norm_exp,← e] using congrArg norm ((l z).trans (l 0).symm)
abbrev PositiveLiouville := @exercise_7_1_9

theorem remark_7_1_8 (z : ℂ) (M : ℝ) :
    (‖z‖ + 1 ≤ M → 0 ≤ Real.log ‖z + M‖ ∧ 0 ≤ z.re + M) ∧
    (0 ≤ Real.log ‖z‖ → ‖z⁻¹‖ ≤ 1) ∧
    (0 ≤ z.re → ‖(z-1)/(z+1)‖ ≤ 1) := by
  refine ⟨fun b => ⟨Real.log_nonneg ?_,by linarith [neg_le_abs z.re,abs_re_le_norm z]⟩,?_,?_⟩
  · have t := norm_sub_norm_le (z+(M:ℂ)) z
    have j := norm_sub_norm_le (M:ℂ) (-z)
    rw [sub_neg_eq_add,add_comm,norm_neg,norm_real,Real.norm_eq_abs] at j
    linarith [le_abs_self M]
  · intro a
    by_cases k : z = 0
    · simp [k]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ ((Real.log_nonneg_iff (norm_pos_iff.mpr k)).mp a)
  · intro a
    have b : z+1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    rw [norm_div,div_le_one (norm_pos_iff.mpr b),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp [normSq_apply]; nlinarith
abbrev PositiveBoundTransforms := remark_7_1_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

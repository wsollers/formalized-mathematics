import Bruckner.ElementaryRealAnalysis.Chapter05.DarbouxExercises
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Polynomial

/-! §7.6.1. Exercises 2–7 and Notes 183–186. The quadratic term in the
printed cubic permits multiple roots even when its coefficient is positive. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter

variable {a b x y z : ℝ} {f : ℝ → ℝ}

theorem exercise_7_6_2_counterexample :
    ∃ α β x y : ℝ, 0 < α ∧ x < y ∧ x ^ 3 + α * x ^ 2 + β = 0 ∧
      y ^ 3 + α * y ^ 2 + β = 0 ∧
      ∃ c ∈ Ioo x y, HasDerivAt (fun t => t ^ 3 + α * t ^ 2 + β) 0 c := by
  let p := fun t : ℝ => t ^ 3 + 1 * t ^ 2 + 0
  have hd : Differentiable ℝ p := by unfold p; fun_prop
  obtain ⟨c, hc, hz⟩ := theorem_7_19 (show (-1 : ℝ) < 0 by norm_num)
    hd.continuous.continuousOn hd.differentiableOn (by norm_num [p])
  exact ⟨1, 0, -1, 0, zero_lt_one, by norm_num, by norm_num, by norm_num,
    c, hc, (hd c).hasDerivAt.congr_deriv hz⟩

abbrev PositiveQuadraticCoefficientDoesNotEnsureCubicUniqueness := exercise_7_6_2_counterexample

theorem exercise_7_6_2_nonnegative {α : ℝ} (hα : 0 < α) (β : ℝ) :
    {t : ℝ | 0 ≤ t ∧ t ^ 3 + α * t ^ 2 + β = 0}.Subsingleton := by
  let p := fun t : ℝ => t ^ 3 + α * t ^ 2 + β
  have hd (t : ℝ) : HasDerivAt p (3 * t ^ 2 + α * (2 * t)) t := by
    simpa [p] using (((hasDerivAt_id' t).fun_pow 3).fun_add
      ((example_7_2 t).2.const_mul α)).add_const β
  have hdiff : Differentiable ℝ p := fun t => (hd t).differentiableAt
  by_contra h
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.not_subsingleton_iff.mp h).exists_lt
  have he : p u = p v := hu.2.trans hv.2.symm
  obtain ⟨c, hc, hz⟩ := theorem_7_19 huv hdiff.continuous.continuousOn hdiff.differentiableOn he
  have hp : 0 < c := hu.1.trans_lt hc.1
  exact (show 0 < 3 * c ^ 2 + α * (2 * c) by positivity).ne' ((hd c).deriv.symm.trans hz)

abbrev PrintedCubicHasAtMostOneNonnegativeRoot := @exercise_7_6_2_nonnegative

theorem note_183 (p : Polynomial ℝ) (hxy : x < y)
    (hx : p.eval x = 0) (hy : p.eval y = 0) :
    ∃ z ∈ Ioo x y, p.derivative.eval z = 0 := by
  obtain ⟨c, hc, hz⟩ := theorem_7_19 hxy p.continuousOn p.differentiableOn (hx.trans hy.symm)
  exact ⟨c, hc, (p.hasDerivAt c).deriv.symm.trans hz⟩

abbrev PolynomialDerivativeRootBetweenDistinctRoots := @note_183

theorem exercise_7_6_3 (p : Polynomial ℝ) {n : ℕ} (hn : 0 < n)
    (hp : p.natDegree = n) (hr : p.roots.toFinset.card = n) :
    p.derivative ≠ 0 ∧ p.derivative.natDegree = n - 1 ∧
      p.derivative.roots.toFinset.card = n - 1 := by
  have hd : p.derivative.natDegree = n - 1 := by rw [Polynomial.natDegree_derivative, hp]
  have hne : p.derivative ≠ 0 := fun h => hn.ne' (hp.symm.trans (Polynomial.derivative_eq_zero.mp h))
  have hle := (Multiset.toFinset_card_le p.derivative.roots).trans p.derivative.card_roots'
  have hge : p.roots.toFinset.card ≤ p.derivative.roots.toFinset.card + 1 := by
    have hp' : p ≠ 0 := by
      intro h
      exact hne (by rw [h, Polynomial.derivative_zero])
    apply Finset.card_le_of_interleaved
    intro u hu v hv huv _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp'] at hu hv
    obtain ⟨w, hw, hw'⟩ := note_183 p huv hu hv
    refine ⟨w, ?_, hw⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hw'
  exact ⟨hne, hd, by omega⟩

abbrev FullDistinctRealRootCountPassesToDerivative := @exercise_7_6_3

theorem exercise_7_6_4 {c : ℝ} (hc : 0 < c) (hf : DifferentiableOn ℝ f (Ici 0))
    (h : ∀ x ∈ Ici (0 : ℝ), c < derivWithin f (Ici 0) x) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((M - f 0) / c)] with t ht hb
  obtain ⟨u, hu, he⟩ := theorem_7_20 ht
    (hf.continuousOn.mono (fun _ hx => hx.1)) (hf.mono (fun _ hx => hx.1.le))
  have hcu := h u hu.1.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hu.1), he, sub_zero] at hcu
  linarith [(lt_div_iff₀ ht).mp hcu, (div_le_iff₀ hc).mp hb]

abbrev PositiveUniformDerivativeLowerBoundForcesDivergence := @exercise_7_6_4

theorem note_184 (hf : ContinuousOn f (Icc x z)) (hd : DifferentiableOn ℝ f (Ioo x z))
    (hd₂ : DifferentiableOn ℝ (deriv f) (Ioo x z)) (hxy : x < y) (hyz : y < z)
    (h₁ : f x = f y) (h₂ : f y = f z) :
    ∃ u ∈ Ioo x y, ∃ v ∈ Ioo y z, deriv f u = 0 ∧ deriv f v = 0 ∧
      ∃ ξ ∈ Ioo u v, deriv (deriv f) ξ = 0 := by
  obtain ⟨u, hu, hu'⟩ := theorem_7_19 hxy (hf.mono (Icc_subset_Icc le_rfl hyz.le))
    (hd.mono (Ioo_subset_Ioo le_rfl hyz.le)) h₁
  obtain ⟨v, hv, hv'⟩ := theorem_7_19 hyz (hf.mono (Icc_subset_Icc hxy.le le_rfl))
    (hd.mono (Ioo_subset_Ioo hxy.le le_rfl)) h₂
  exact ⟨u, hu, v, hv, hu', hv', theorem_7_19 (hu.2.trans hv.1)
    (hd₂.continuousOn.mono (Icc_subset_Ioo hu.1 hv.2))
    (hd₂.mono (Ioo_subset_Ioo hu.1.le hv.2.le)) (hu'.trans hv'.symm)⟩

abbrev RolleOnTwoAdjacentIntervalsThenOnTheirCriticalPoints := @note_184

theorem exercise_7_6_5 (hd : Differentiable ℝ f) (hd₂ : Differentiable ℝ (deriv f))
    (hxy : x < y) (hyz : y < z) (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) :
    ∃ ξ ∈ Ioo x z, deriv (deriv f) ξ = 0 := by
  obtain ⟨u, hu, v, hv, _, _, ξ, hξ, hξ'⟩ := note_184 hd.continuous.continuousOn
    hd.differentiableOn hd₂.differentiableOn hxy hyz (hx.trans hy.symm) (hy.trans hz.symm)
  exact ⟨ξ, ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩, hξ'⟩

abbrev ThreeZerosForceSecondDerivativeZero := @exercise_7_6_5

theorem note_185 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    (∃ c d : ℝ, c ≤ d ∧ f '' Icc a b = Icc c d) ∧
      (¬ InjOn f (Icc a b) → ∃ u ∈ Ioo a b, deriv f u = 0) := by
  obtain ⟨c, d, hc, hd', him⟩ := Chapter05.note_5_8_2 hab hf
  refine ⟨⟨c, d, hc.2 hd'.1, him⟩, ?_⟩
  have ordered {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hlt : x < y)
      (he : f x = f y) : ∃ u ∈ Ioo a b, deriv f u = 0 := by
    have hs := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨u, hu, hz⟩ := theorem_7_19 hlt (hf.mono (Icc_subset_Icc hx.1 hy.2)) (hd.mono hs) he
    exact ⟨u, hs hu, hz⟩
  intro h
  by_contra hn
  apply h
  intro x hx y hy he
  rcases lt_trichotomy x y with hl | heq | hl
  · exact (hn (ordered hx hy hl he)).elim
  · exact heq
  · exact (hn (ordered hy hx hl he.symm)).elim

abbrev CompactIntervalImageAndObstructionToNoninjectivity := @note_185

theorem exercise_7_6_6 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hne : ∀ u ∈ Ioo a b, deriv f u ≠ 0) :
    ∃ c d : ℝ, c ≤ d ∧ BijOn f (Icc a b) (Icc c d) := by
  obtain ⟨⟨c, d, hcd, him⟩, h⟩ := note_185 hab hf hd
  have hi : InjOn f (Icc a b) := by
    by_contra hn
    obtain ⟨u, hu, hz⟩ := h hn
    exact hne u hu hz
  exact ⟨c, d, hcd, him ▸ hi.bijOn_image⟩

abbrev NonzeroDerivativeGivesBijectionOntoClosedInterval := @exercise_7_6_6

theorem note_186 (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hd₂ : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hne : ∀ u ∈ Ioo a b, deriv (deriv f) u ≠ 0)
    (hax : a ≤ x) (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) (h : f x = f y) :
    f y ≠ f z := by
  intro he
  have hs := Ioo_subset_Ioo hax hzb
  obtain ⟨u, hu, v, hv, _, _, ξ, hξ, hz⟩ := note_184
    (hf.mono (Icc_subset_Icc hax hzb)) (hd.mono hs) (hd₂.mono hs) hxy hyz h he
  exact hne ξ (hs ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩) hz

abbrev NonvanishingSecondDerivativeExcludesThreeEqualValues := @note_186

theorem exercise_7_6_7 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hd₂ : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hne : ∀ u ∈ Ioo a b, deriv (deriv f) u ≠ 0) :
    ∃ c d : ℝ, c ≤ d ∧ f '' Icc a b = Icc c d ∧
      ∀ t : ℝ, {x ∈ Icc a b | f x = t}.encard ≤ 2 := by
  obtain ⟨⟨c, d, hcd, him⟩, _⟩ := note_185 hab hf hd
  refine ⟨c, d, hcd, him, fun t => ?_⟩
  let S := {x ∈ Icc a b | f x = t}
  have noThree {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x < y) (hyz : y < z) : False :=
    note_186 hf hd hd₂ hne hx.1.1 hxy hyz hz.1.2
      (hx.2.trans hy.2.symm) (hy.2.trans hz.2.symm)
  rcases S.subsingleton_or_nontrivial with h | h
  · exact (Set.encard_le_one_iff_subsingleton.mpr h).trans (by norm_num)
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_lt
  have hsub : S ⊆ {x, y} := by
    intro z hz
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · exact (noThree hz hx hy hzx hxy).elim
    · simp
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · exact (noThree hx hz hy hxz hzy).elim
    · simp
    · exact (noThree hx hy hz hxy hyz).elim
  exact (Set.encard_mono hsub).trans_eq (Set.encard_eq_two.mpr ⟨x, y, hxy.ne, rfl⟩)

abbrev NonzeroSecondDerivativeGivesAtMostTwoPointsPerFiber := @exercise_7_6_7

end Bruckner.ElementaryRealAnalysis.Chapter07

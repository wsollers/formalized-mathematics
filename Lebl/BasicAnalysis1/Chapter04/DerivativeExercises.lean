import Lebl.BasicAnalysis1.Chapter04.DerivativeRules

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

variable {I : Set ℝ} {f g h : ℝ → ℝ} {c d a b M : ℝ}

theorem exercise_4_1_11 (hf : ∀ x ∈ I, |f x| ≤ M) (hg : HasDerivWithinAt g 0 I c)
    (hz : g c = 0) : HasDerivWithinAt (fun x => f x*g x) 0 I c := by
  rw [definition_4_1_1] at hg ⊢
  simp only [hz, mul_zero, sub_zero] at hg ⊢
  have t : Limit I (fun x => M*|g x/(x-c)|) c 0 := by
    simpa using (tendsto_const_nhds (x := M)).mul hg.abs
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp t ε e] with x hx h
  simp only [Real.dist_eq, sub_zero, mul_div_assoc, abs_mul] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hf x hx.1).trans (le_abs_self M))
    (abs_nonneg _)) (by simpa [abs_abs] using h)
abbrev BoundedTimesFlat := @exercise_4_1_11

theorem p160_l42 : (∀ x : ℝ, |dirichlet x| ≤ 1) ∧ ¬ DifferentiableAt ℝ dirichlet 0 := by
  refine ⟨fun x => ?_,fun h => example_3_2_11 0 h.continuousAt⟩
  unfold dirichlet
  split <;> simp
abbrev BoundedFactorNeedNotDifferentiate := p160_l42

def rationalSquare (x : ℝ) := dirichlet x * x^2

theorem exercise_4_1_5 : HasDerivAt rationalSquare 0 0 ∧
    ∀ x ≠ 0, ¬ ContinuousAt rationalSquare x := by
  have bound (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : |dirichlet x| ≤ 1 := by
    unfold dirichlet
    split <;> simp
  refine ⟨hasDerivWithinAt_univ.mp (exercise_4_1_11 (g := fun x => x^2) bound
    (by simpa using (example_4_1_2 0).2.hasDerivWithinAt (s := univ)) (by norm_num)), ?_⟩
  intro c hc h
  apply example_3_2_11 c
  have ht := h.div (continuousAt_id.pow 2) (pow_ne_zero 2 hc)
  apply ht.congr
  filter_upwards [eventually_ne_nhds hc] with x hx
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
abbrev RationalSquareContinuityLocus := exercise_4_1_5

theorem exercise_4_1_12 (hc : c ∈ I) (hfg : f c = g c) (hfh : f c = h c)
    (hg : HasDerivWithinAt g d I c) (hh : HasDerivWithinAt h d I c)
    (ord : ∀ x ∈ I, h x ≤ f x ∧ f x ≤ g x) : HasDerivWithinAt f d I c := by
  rw [definition_4_1_1] at hg hh ⊢
  have lo := hg.min hh
  have hi := hg.max hh
  rw [min_self] at lo
  rw [max_self] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨l,r⟩ := ord x hx.1
    dsimp only
    rcases le_total c x with he|he
    · exact min_le_of_right_le (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr he))
    · exact min_le_of_left_le (div_le_div_of_nonpos_of_le (sub_nonpos.mpr he) (by linarith))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨l,r⟩ := ord x hx.1
    dsimp only
    rcases le_total c x with he|he
    · exact le_max_of_le_left (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr he))
    · exact le_max_of_le_right (div_le_div_of_nonpos_of_le (sub_nonpos.mpr he) (by linarith))
abbrev PinchedAtSharedTangent := @exercise_4_1_12

theorem exercise_4_1_13_a (hf : ∀ x ∈ Ioo (-1:ℝ) 1, f x = x*h x)
    (hh : ∀ x ∈ Ioo (-1:ℝ) 1, |h x| ≤ M) :
    HasDerivWithinAt (fun x => f x^2) 0 (Ioo (-1) 1) 0 := by
  have hm (x) (hx : x ∈ Ioo (-1:ℝ) 1) : |h x ^ 2| ≤ M^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh x hx) _
  have t := exercise_4_1_11 (g := fun x => x^2) hm (c := 0)
    (by simpa using (example_4_1_2 0).2.hasDerivWithinAt (s := Ioo (-1) 1)) (by norm_num)
  exact t.congr_of_mem (fun x hx => by rw [hf x hx]; ring) (by constructor <;> norm_num)
abbrev BoundedLinearFactorSquared := @exercise_4_1_13_a

theorem exercise_4_1_13_b : ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (-1) 1) ∧ f 0 = 0 ∧
    ¬ DifferentiableWithinAt ℝ (fun x => f x^2) (Ioo (-1) 1) 0 := by
  refine ⟨fun x => √|x|, continuous_abs.sqrt.continuousOn, by simp, fun hd => ?_⟩
  simp only [sq_sqrt (abs_nonneg _)] at hd
  exact example_4_1_5.2.2 (hd.differentiableAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
abbrev SquareRootCornerWitness := exercise_4_1_13_b

abbrev DerivativesOn (f F : ℝ → ℝ) (I : Set ℝ) :=
  ∀ x ∈ I, HasDerivWithinAt f (F x) I x

theorem exercise_4_1_15 {F G : ℝ → ℝ} (hc : c ∈ Ioo a b)
    (df : DerivativesOn f F (Ioo a b)) (dg : DerivativesOn g G (Ioo a b))
    (cf : ContinuousOn F (Ioo a b)) (cg : ContinuousOn G (Ioo a b))
    (zf : f c = 0) (zg : g c = 0) (ng : ∀ x ∈ Ioo a b, G x ≠ 0)
    (nz : ∀ x ∈ Ioo a b, x ≠ c → g x ≠ 0) :
    Limit (Ioo a b) (fun x => F x / G x) c (F c/G c) ∧
    Limit (Ioo a b) (fun x => f x / g x) c (F c/G c) := by
  refine ⟨punctContinuous.mp ((cf c hc).div (cg c hc) (ng c hc)), ?_⟩
  have h := (definition_4_1_1.mp (df c hc)).div (definition_4_1_1.mp (dg c hc)) (ng c hc)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ c := hx.2
  have hn' := nz x hx.1 hn
  simp only [zf,zg,sub_zero]
  field_simp [sub_ne_zero.mpr hn]
abbrev ContinuousDerivativeRatioLimit := @exercise_4_1_15

theorem exercise_4_1_16 (hc : c ∈ Ioo a b) (df : HasDerivWithinAt f d (Ioo a b) c)
    (hf : f c = 0) (hd : 0 < d) :
    ∃ δ > 0, Ioo (c-δ) (c+δ) ⊆ Ioo a b ∧ (∀ x ∈ Ioo (c-δ) c, f x < 0) ∧
      (∀ x ∈ Ioo c (c+δ), 0 < f x) := by
  obtain ⟨h,e⟩ := p159_l23 df
  have t := h.continuousAt (isOpen_Ioo.mem_nhds hc)
  have p := t.eventually (lt_mem_nhds (show 0 < filledSlope f c d c by simpa [filledSlope]))
  obtain ⟨δ,hδ,m⟩ := Metric.eventually_nhds_iff.mp (p.and (isOpen_Ioo.eventually_mem hc))
  have s (x) (l : c-δ < x) (r : x < c+δ) := m (y := x)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  refine ⟨δ,hδ,fun x hx => (s x hx.1 hx.2).2,fun x hx => ?_,fun x hx => ?_⟩
  · have h₁ := (s x hx.1 (hx.2.trans (lt_add_of_pos_right _ hδ))).1
    linarith [e x, mul_neg_of_pos_of_neg h₁ (sub_neg.mpr hx.2)]
  · have h₁ := (s x ((sub_lt_self _ hδ).trans hx.1) hx.2).1
    linarith [e x, mul_pos h₁ (sub_pos.mpr hx.1)]
abbrev PositiveDerivativeCrossing := @exercise_4_1_16

end Lebl.BasicAnalysis1.Chapter04

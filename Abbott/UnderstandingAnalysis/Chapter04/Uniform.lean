import Abbott.UnderstandingAnalysis.Chapter04.Continuity
import Mathlib.Topology.ExtendFrom

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
variable {A K : Set ℝ} {f : ℝ → ℝ}

theorem theorem_4_4_1 (hf : ContinuousOn f A) (hs : K ⊆ A) (hk : IsCompact K) :
    IsCompact (f '' K) := hk.image_of_continuousOn (hf.mono hs)
abbrev CompactImage := @theorem_4_4_1

theorem theorem_4_4_2 (hk : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) :
    (∃ x ∈ K, IsMinOn f K x) ∧ ∃ y ∈ K, IsMaxOn f K y :=
  ⟨hk.exists_isMinOn hne hf,hk.exists_isMaxOn hne hf⟩
abbrev ExtremeValues := @theorem_4_4_2

theorem example_4_4_3_i : UniformContinuous (fun x : ℝ => 3*x+1) := by
  refine Metric.uniformContinuous_iff.mpr fun ε he => ⟨ε/3,by positivity,fun x y h => ?_⟩
  rw [Real.dist_eq,abs_lt] at *; constructor <;> linarith
abbrev UniformAffine := @example_4_4_3_i

theorem example_4_4_3_ii {ε x c : ℝ} (hx : |x-c| < min 1 (ε/(2*|c|+1))) : |x^2-c^2| < ε := by
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  have h : |x+c| ≤ 2*|c|+1 := by
    rw [show x+c = x-c+(c+c) by ring]
    linarith [abs_add_le (x-c) (c+c),abs_add_le c c]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp b)
abbrev SquareLocalRadius := @example_4_4_3_ii

theorem definition_4_4_4 : UniformContinuousOn f A ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A,
    |x-y| < δ → |f x-f y| < ε := by simp only [← Real.dist_eq]; exact Metric.uniformContinuousOn_iff
abbrev UniformCriterion := @definition_4_4_4

theorem theorem_4_4_5 : ¬ UniformContinuousOn f A ↔ ∃ ε > 0, ∃ u v : ℕ → ℝ,
    (∀ n, u n ∈ A ∧ v n ∈ A ∧ ε ≤ dist (f (u n)) (f (v n))) ∧
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨ε,he,h⟩ := h
    choose u hu v hv hd hf using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
    exact ⟨ε,he,u,v,fun n => ⟨hu n,hv n,hf n⟩,squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · rintro ⟨ε,he,u,v,h,t⟩ k
    obtain ⟨δ,hδ,w⟩ := k ε he
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hδ)).exists
    exact (h n).2.2.not_gt (w _ (h n).1 _ (h n).2.1 hn)
abbrev UniformFailureSequences := @theorem_4_4_5

theorem phaseInside {a : ℝ} (ha : 1 < a) (n : ℕ) : phase a (2*π) n ∈ Ioo 0 1 := by
  have h : 1 < a + n*(2*π) := by linarith [show 0 ≤ (n:ℝ)*(2*π) by positivity]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

theorem example_4_4_6 : ContinuousOn (fun x : ℝ => sin (1/x)) (Ioo 0 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => sin (1/x)) (Ioo 0 1) := by
  refine ⟨fun x hx => (continuous_sin.continuousAt.comp
    (continuousAt_const.div continuousAt_id hx.1.ne')).continuousWithinAt,?_⟩
  have h : 0 < 2*π := by positivity
  refine theorem_4_4_5.mpr ⟨2,by norm_num,phase (π/2) (2*π),phase (π/2+π) (2*π),
    fun n => ⟨phaseInside (by linarith [pi_gt_three]) n,phaseInside (by linarith [pi_gt_three]) n,?_⟩,?_⟩
  · rw [phaseSine,phaseSine,sin_add_pi,sin_pi_div_two,Real.dist_eq]; norm_num
  · simpa using ((phaseLimit (π/2) h).mono_right nhdsWithin_le_nhds).dist
      ((phaseLimit (π/2+π) h).mono_right nhdsWithin_le_nhds)
abbrev SineNotUniform := @example_4_4_6

theorem theorem_4_4_7 (hk : IsCompact K) (hf : ContinuousOn f K) : UniformContinuousOn f K :=
  hk.uniformContinuousOn_of_continuous hf
abbrev CompactUniformity := @theorem_4_4_7

theorem uniformBoundedDomain (ha : Bornology.IsBounded A) (hf : Continuous f) :
    UniformContinuousOn f A :=
  (theorem_4_4_7 ha.isCompact_closure hf.continuousOn).mono subset_closure
theorem growthObstruction (h : ∀ x d : ℝ, 1 ≤ x → 0 < d → x*d ≤ f (x+d)-f x) :
    ¬ UniformContinuous f := by
  intro hu
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp hu 1 one_pos
  let d := δ/2
  have hp : 0 < d := by unfold d; positivity
  let x := max 1 (1/d)
  have hx : 1 ≤ x*d := (div_le_iff₀ hp).mp (le_max_right _ _)
  have ht := hδ (a := x+d) (b := x) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hp]; unfold d; linarith)
  rw [Real.dist_eq,abs_lt] at ht
  linarith [h x d (le_max_left _ _) hp]

theorem theorem_P144L005 : ¬ UniformContinuous (fun x : ℝ => x^2) := by
  apply growthObstruction
  intro x d hx hd; nlinarith
abbrev SquareNotUniform := @theorem_P144L005

theorem theorem_P144L018 (ha : Bornology.IsBounded A) : UniformContinuousOn (fun x => x^2) A :=
  uniformBoundedDomain ha (continuous_id.pow 2)
abbrev BoundedSquare := @theorem_P144L018

theorem exercise_4_4_1_a : Continuous (fun x : ℝ => x^3) := continuous_id.pow 3
abbrev CubeContinuous := @exercise_4_4_1_a

theorem exercise_4_4_1_b : ¬ UniformContinuous (fun x : ℝ => x^3) := by
  apply growthObstruction
  intro x d hx hd
  have : 0 ≤ x := by linarith
  nlinarith [mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) hd.le,
    show 0 ≤ x*d^2 by positivity,show 0 ≤ d^3 by positivity,show 0 ≤ x*d by positivity]
abbrev CubeNotUniform := @exercise_4_4_1_b

theorem exercise_4_4_1_c (h : Bornology.IsBounded A) : UniformContinuousOn (fun x => x^3) A :=
  uniformBoundedDomain h exercise_4_4_1_a
abbrev CubeBoundedDomain := @exercise_4_4_1_c

theorem exercise_4_4_2_b : UniformContinuousOn (fun x : ℝ => √(x^2+1)) (Ioo 0 1) :=
  uniformBoundedDomain (isBounded_Ioo _ _) (((continuous_id.pow 2).add continuous_const).sqrt)
abbrev UniformRootQuadratic := @exercise_4_4_2_b

theorem exercise_4_4_2_c : UniformContinuousOn (fun x : ℝ => x*sin (1/x)) (Ioo 0 1) :=
  uniformBoundedDomain (isBounded_Ioo _ _) example_4_3_6
abbrev UniformDampedSine := @exercise_4_4_2_c

theorem exercise_4_4_4_a (a b : ℝ) (hf : ContinuousOn f (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < f x) :
    Bornology.IsBounded ((fun x => 1/f x) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_const.div hf fun x hx => (hp x hx).ne')).isBounded
abbrev PositiveReciprocalBounded := @exercise_4_4_4_a

theorem exercise_4_4_13_a (h : UniformContinuousOn f A) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ A) (hc : CauchySeq u) :
    CauchySeq (f ∘ u) := by
  rw [CauchySeq,← Filter.map_map]
  exact Cauchy.map_of_le hc h (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hu)))
abbrev UniformPreservesCauchy := @exercise_4_4_13_a

theorem extendClosure (h : UniformContinuousOn f A) :
    ContinuousOn (extendFrom A f) (closure A) ∧ EqOn (extendFrom A f) f A := by
  refine ⟨continuousOn_extendFrom Subset.rfl fun x hx => ?_,
    fun x hx => extendFrom_eq (subset_closure hx) (h.continuousOn x hx)⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact cauchy_iff_exists_le_nhds.mp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le h inf_le_right)

theorem exercise_4_4_13_b {a b : ℝ} (hab : a < b) : UniformContinuousOn f (Ioo a b) ↔
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f (Ioo a b) := by
  constructor
  · intro h
    exact ⟨_,by rw [← closure_Ioo hab.ne]; exact (extendClosure h).1,(extendClosure h).2⟩
  · rintro ⟨g,hg,e⟩
    exact ((theorem_4_4_7 isCompact_Icc hg).mono Ioo_subset_Icc_self).congr e
abbrev EndpointExtension := @exercise_4_4_13_b

theorem exercise_4_4_4_b (ha : Bornology.IsBounded A) (h : UniformContinuousOn f A) : Bornology.IsBounded (f '' A) := by
  rw [← (extendClosure h).2.image_eq]
  exact (ha.isCompact_closure.image_of_continuousOn (extendClosure h).1).isBounded.subset
    (image_mono subset_closure)
abbrev UniformBoundedImage := @exercise_4_4_4_b

theorem exercise_4_4_14 (hk : IsCompact K) (hf : ContinuousOn f K) : UniformContinuousOn f K := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε he => ?_
  choose d hd ht using fun x : K => theorem_4_3_2_i.mp (hf x x.property) (ε/2) (by positivity)
  have hc : K ⊆ ⋃ x : K, ball (x:ℝ) (d x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hd _)⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hk (fun _ => isOpen_ball) hc
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  obtain ⟨z,hz⟩ := h x hx
  have a := ht z hx (hz (mem_ball_self hδ))
  have b := ht z hy (hz (mem_ball.mpr (dist_comm x y ▸ hxy)))
  linarith [dist_triangle_right (f x) (f y) (f z)]
abbrev CoverProof := @exercise_4_4_14

end Abbott.UnderstandingAnalysis.Chapter04

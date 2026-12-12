import Abbott.UnderstandingAnalysis.Chapter04.UniformExercises

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real

theorem theorem_P140L033 : (fun x : ℝ => x^2) '' Ioo (-1) 1 = Ico 0 1 ∧ ¬ IsOpen (Ico (0:ℝ) 1) := by
  constructor
  · ext y
    constructor
    · rintro ⟨x,⟨a,b⟩,rfl⟩; exact ⟨sq_nonneg _,by nlinarith⟩
    · rintro ⟨a,b⟩
      exact ⟨√y,⟨by linarith [sqrt_nonneg y],by nlinarith [sq_sqrt a]⟩,sq_sqrt a⟩
  · intro h
    obtain ⟨ε,he,ht⟩ := Metric.isOpen_iff.mp h 0 ⟨le_rfl,one_pos⟩
    have := (ht (show -ε/2 ∈ ball (0:ℝ) ε by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)).1
    linarith
abbrev SquareImage := @theorem_P140L033

theorem theorem_P140L040 : Continuous (fun x : ℝ => 1/(1+x^2)) ∧
    (fun x : ℝ => 1/(1+x^2)) '' Ici 0 = Ioc 0 1 ∧ ¬ IsClosed (Ioc (0:ℝ) 1) := by
  refine ⟨continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => show (1:ℝ)+x^2 ≠ 0 by positivity),?_,by rw [isClosed_Ioc_iff]; norm_num⟩
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  · rintro ⟨a,b⟩
    have h : 0 ≤ 1/y-1 := sub_nonneg.mpr ((le_div_iff₀ a).mpr (by linarith))
    exact ⟨√(1/y-1),sqrt_nonneg _,by dsimp; rw [sq_sqrt h]; ring_nf; simp⟩
abbrev ClosedRayImage := @theorem_P140L040

theorem exercise_4_4_8_a {a b c d : ℝ} (h : c < d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    f '' Icc a b ≠ Ioo c d := by
  intro e
  have k := isCompact_Icc.image_of_continuousOn hf
  rw [e,isCompact_Ioo_iff] at k; exact h.not_ge k
abbrev NoOpenRange := @exercise_4_4_8_a

theorem exercise_4_4_8_b : ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧ f '' Ioo 0 1 = Icc 0 1 := by
  let f := fun x : ℝ => max 0 (min 1 (3*x-1))
  refine ⟨f,(continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn,?_⟩
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · rintro ⟨a,b⟩
    refine ⟨(y+1)/3,⟨by linarith,by linarith⟩,?_⟩
    unfold f
    rw [show 3*((y+1)/3)-1 = y by ring,min_eq_right b,max_eq_right a]
abbrev ClosedRange := @exercise_4_4_8_b

noncomputable def attenuated (x : ℝ) := ((1-x)*sin (1/x)+1)/2

theorem exercise_4_4_8_c : ContinuousOn attenuated (Ioc 0 1) ∧ attenuated '' Ioc 0 1 = Ioo 0 1 := by
  have hc : ContinuousOn attenuated (Ioc 0 1) :=
    (((continuousOn_const.sub continuousOn_id).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id
        fun _ hx => hx.1.ne'))).add continuousOn_const).div_const _
  refine ⟨hc,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,⟨a,b⟩,rfl⟩
    unfold attenuated
    constructor <;> nlinarith [neg_one_le_sin (1/x),sin_le_one (1/x)]
  · rintro y ⟨a,b⟩
    have h : 0 < 2*π := by positivity
    obtain ⟨i,hi⟩ := (((phaseLimit (π/2) h).mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show 0 < 2-2*y by linarith))).exists
    obtain ⟨j,hj⟩ := (((phaseLimit (π/2+π) h).mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show 0 < 2*y by linarith))).exists
    apply isPreconnected_Ioc.intermediate_value
      (Ioo_subset_Ioc_self (phaseInside (show 1 < π/2+π by linarith [pi_gt_three]) j))
      (Ioo_subset_Ioc_self (phaseInside (show 1 < π/2 by linarith [pi_gt_three]) i)) hc
    unfold attenuated
    rw [phaseSine,phaseSine,sin_add_pi,sin_pi_div_two]
    constructor <;> linarith
abbrev OpenRange := @exercise_4_4_8_c

theorem theorem_4_5_1 {a b L : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : L ∈ Ioo (f a) (f b) ∪ Ioo (f b) (f a)) : ∃ c ∈ Ioo a b, f c = L :=
  h.elim (fun t => intermediate_value_Ioo hab hf t) (fun t => intermediate_value_Ioo' hab hf t)
abbrev IntermediateValue := @theorem_4_5_1

theorem theorem_4_5_2 {A E : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f A) (h : E ⊆ A)
    (he : IsPreconnected E) : IsPreconnected (f '' E) := he.image f (hf.mono h)
abbrev ConnectedImage := @theorem_4_5_2

theorem theorem_P149L005 : ∃ x ∈ Ioo (1:ℝ) 2, x^2-2 = 0 :=
  theorem_4_5_1 (f := fun x => x^2-2) (by norm_num)
    (((continuous_id.pow 2).sub continuous_const).continuousOn) (Or.inl (by norm_num))
abbrev SquareRootTwo := @theorem_P149L005

theorem exercise_4_5_1 {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Icc (f a) (f b) ⊆ f '' Icc a b :=
  (theorem_4_5_2 hf Subset.rfl isPreconnected_Icc).Icc_subset
    (mem_image_of_mem _ (left_mem_Icc.mpr h)) (mem_image_of_mem _ (right_mem_Icc.mpr h))
abbrev ConnectednessProof := @exercise_4_5_1

theorem exercise_4_5_2_a : ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧ f '' Ioo 0 1 = Icc 0 1 := exercise_4_4_8_b
abbrev OpenIntervalClosedImage := @exercise_4_5_2_a

theorem exercise_4_5_2_b {a b c d : ℝ} (h : c < d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    f '' Icc a b ≠ Ioo c d := exercise_4_4_8_a h hf
abbrev ClosedIntervalOpenImage := @exercise_4_5_2_b

theorem exercise_4_5_2_c : ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧ f '' Ioo 0 1 = Ici 0 := by
  let f := fun x : ℝ => max 0 (1/x - 2)
  refine ⟨f,fun x hx => continuousWithinAt_const.max ((exercise_4_4_6_a.1 x hx).sub continuousWithinAt_const),?_⟩
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩; exact le_max_left 0 (1/x-2)
  · intro h
    change 0 ≤ y at h
    refine ⟨1/(y+2),⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
    unfold f; rw [one_div_one_div,add_sub_cancel_right,max_eq_right h]
abbrev UnboundedClosedImage := @exercise_4_5_2_c

theorem exercise_4_5_2_d {f : ℝ → ℝ} (hf : Continuous f) : range f ≠ Chapter03.RationalPoints := by
  intro h
  have k := isPreconnected_univ.image f hf.continuousOn
  rw [image_univ,h] at k
  exact irrational_sqrt_two (k.Icc_subset (a := 0) (b := 2)
    ⟨0,by norm_num⟩ ⟨2,by norm_num⟩
    ⟨sqrt_nonneg _,by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]⟩)
abbrev NoRationalRange := @exercise_4_5_2_d

end Abbott.UnderstandingAnalysis.Chapter04

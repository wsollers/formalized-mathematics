import Lebl.BasicAnalysis1.Chapter04.MeanValueExercises
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology
variable {f F : ℝ → ℝ} {a b L : ℝ}

theorem boundedExtension (ab : a < b) (df : InteriorD f F a b) (h : BoundedOn F (Ioo a b)) :
    ∃ g, EqOn g f (Ioo a b) ∧ ContinuousOn g (Icc a b) := by
  obtain ⟨K,k⟩ := h
  apply (p140_l19 ab).mp
  exact proposition_3_4_8 ⟨K,boundedSlopes ordConnected_Ioo
    (fun x hx => (df x hx).hasDerivWithinAt) k⟩

abbrev p170_l16 := @boundedExtension
abbrev LipschitzExtensionHint := @p170_l16

theorem exercise_4_2_14_a (df : InteriorD f F 0 1) (h : BoundedOn F (Ioo 0 1)) :
    ∃ g, EqOn g f (Ioo 0 1) ∧ ContinuousOn g (Ico 0 1) := by
  obtain ⟨g,e,t⟩ := boundedExtension zero_lt_one df h
  exact ⟨g,e,t.mono Ico_subset_Icc_self⟩
abbrev BoundedSlopeLeftExtension := @exercise_4_2_14_a

def logRipple (x : ℝ) := x*sin (log x)

theorem p170_l20 {x : ℝ} (hx : 0 < x) :
    HasDerivAt logRipple (sin (log x)+cos (log x)) x ∧
    |sin (log x)+cos (log x)| ≤ 2 := by
  constructor
  · have h := (hasDerivAt_id' x).fun_mul ((exercise_4_1_7 _).comp x (hasDerivAt_log hx.ne'))
    apply h.congr_deriv
    simp only [Function.comp_apply]
    field_simp <;> ring
  · linarith [abs_add_le (sin (log x)) (cos (log x)), abs_sin_le_one (log x),
      abs_cos_le_one (log x)]
abbrev BoundedLogRippleSlope := @p170_l20

private theorem logPhase {d : ℝ} (hd : HasDerivWithinAt logRipple d (Ico 0 1) 0)
    (a : ℝ) (ha : 0 < a) : sin (-a) = d := by
  let u := fun n : ℕ => exp (-(a+n*(2*π)))
  have t : Tendsto u atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (angleTop a))
  have k (n) : u n ∈ Ico 0 1 \ {0} := by
    have hp : 0 < u n := exp_pos _
    exact ⟨⟨hp.le,exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))⟩,hp.ne'⟩
  have l := withinSeq.mp (definition_4_1_1.mp hd) u k t
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)) l
  have hn : u n ≠ 0 := (k n).2
  simp only [Function.comp_apply, logRipple, zero_mul, sub_zero, mul_div_cancel_left₀ _ hn]
  simp only [u,log_exp,sin_neg,sin_add_nat_mul_two_pi]

theorem exercise_4_2_14_b :
    ContinuousOn logRipple (Ico 0 1) ∧ DifferentiableOn ℝ logRipple (Ioo 0 1) ∧
    BoundedOn (deriv logRipple) (Ioo 0 1) ∧ ¬ DifferentiableWithinAt ℝ logRipple (Ico 0 1) 0 := by
  refine ⟨fun x m => ?_,fun x m => (p170_l20 m.1).1.differentiableAt.differentiableWithinAt,
    ⟨2,fun x m => by rw [(p170_l20 m.1).1.deriv]; exact (p170_l20 m.1).2⟩,fun h => ?_⟩
  · rcases m.1.eq_or_lt with rfl|k
    · apply punctContinuous.mpr
      simpa [logRipple] using! (damp (S := Ico 0 1) (c := 0) (u := fun x => x)
        (v := fun x => sin (log x)) (tendsto_id.mono_left nhdsWithin_le_nhds)
        (fun x => abs_sin_le_one _))
    exact (p170_l20 k).1.continuousAt.continuousWithinAt
  · have e := (logPhase h.hasDerivWithinAt _ (half_pos pi_pos)).trans
      (logPhase h.hasDerivWithinAt _ pi_pos).symm
    norm_num [sin_neg] at e
abbrev BoundedDerivativeButNoEndpointDerivative := exercise_4_2_14_b

theorem p167_l08 (ab : a < b) (df : InteriorD f F a b) (t : Limit (Ioo a b) F a L) :
    ∃ g, EqOn g f (Ioo a b) ∧ ContinuousOn g (Ico a b) ∧ HasDerivWithinAt g L (Ico a b) a := by
  obtain ⟨δ,hδ,u⟩ := (definition_3_1_3 (clusterIoo ab ⟨le_rfl,ab.le⟩)).mp t 1 zero_lt_one
  let r := min b (a+δ)
  have ar : a < r := lt_min ab (lt_add_of_pos_right _ hδ)
  have rb : r ≤ b := min_le_left ..
  have sub : Ioo a r ⊆ Ioo a b := fun _ m => ⟨m.1,m.2.trans_le rb⟩
  have k : BoundedOn F (Ioo a r) := by
    refine ⟨1+|L|,fun x m => ?_⟩
    have e := u (show x ∈ Ioo a b \ {a} from ⟨sub m,m.1.ne'⟩)
      (by rw [abs_of_pos (sub_pos.mpr m.1)]; linarith [(lt_min_iff.mp m.2).2])
    linarith [abs_sub_abs_le_abs_sub (F x) L]
  obtain ⟨h,eq,ch⟩ := boundedExtension ar (fun x m => df x (sub m)) k
  let g := fun x => if x = a then h a else f x
  have ge : EqOn g f (Ioo a b) := fun x m => if_neg m.1.ne'
  have cg : ContinuousOn g (Ico a b) := by
    intro x m
    rcases m.1.eq_or_lt with e|e
    · subst x
      have s : Icc a r ∈ 𝓝[Ico a b] a := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ar)]
          with y hy yr using ⟨hy.1,le_of_lt yr⟩
      apply ContinuousWithinAt.congr_of_eventuallyEq
        ((ch a ⟨le_rfl,ar.le⟩).mono_of_mem_nhdsWithin s) _ (by simp [g])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ar)] with y hy yr
      rcases hy.1.eq_or_lt with w|w
      · simp [g,w]
      exact (ge ⟨w,hy.2⟩).trans (eq ⟨w,yr⟩).symm
    · have hi : x ∈ Ioo a b := ⟨e,m.2⟩
      exact ((df x hi).continuousAt.congr
        ((isOpen_Ioo.eventually_mem hi).mono fun _ m => (ge m).symm)).continuousWithinAt
  have dg : InteriorD g F a b := fun x m =>
    (df x m).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem m).mono fun _ u => ge u)
  exact ⟨g,ge,cg,(proposition_4_2_10 ab dg).1 cg t⟩
abbrev LocalBoundSufficesForExtension := @p167_l08

theorem p167_l10 (ab : a < b) (df : InteriorD f F a b) (t : Limit (Ioo a b) F b L) :
    ∃ g, EqOn g f (Ioo a b) ∧ ContinuousOn g (Ioc a b) ∧ HasDerivWithinAt g L (Ioc a b) b := by
  have m : MapsTo (fun x => -x) (Ioo (-b) (-a)) (Ioo a b) :=
    fun x h => ⟨by linarith [h.2],by linarith [h.1]⟩
  have d : InteriorD (fun x => f (-x)) (fun x => -F (-x)) (-b) (-a) := by
    intro x hx
    simpa using! (df _ (m hx)).comp x (hasDerivAt_id' x).neg
  have l : Tendsto (fun x => -x) (punct (Ioo (-b) (-a)) (-b)) (punct (Ioo a b) b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [punct] using (continuous_neg.tendsto (-b)).mono_left (nhdsWithin_le_nhds (s := Ioo (-b) (-a) \ {-b})),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x h using ⟨m h.1,(m h.1).2.ne⟩
  obtain ⟨u,e,c,w⟩ := p167_l08 (neg_lt_neg ab) d (t.comp l).neg
  have s : MapsTo (fun x => -x) (Ioc a b) (Ico (-b) (-a)) :=
    fun x hx => ⟨neg_le_neg hx.2,neg_lt_neg hx.1⟩
  refine ⟨fun x => u (-x),fun x hx => ?_,c.comp continuous_neg.continuousOn s,?_⟩
  · simpa using e (show -x ∈ Ioo (-b) (-a) from ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩)
  · simpa using! w.comp b (hasDerivAt_id' b).neg.hasDerivWithinAt s
abbrev RightEndpointExtensionByReflection := @p167_l10

theorem exercise_4_2_14_c (df : InteriorD f F 0 1) (t : Limit (Ioo 0 1) F 0 L) :
    ∃ g, EqOn g f (Ioo 0 1) ∧ ContinuousOn g (Ico 0 1) ∧ HasDerivWithinAt g L (Ico 0 1) 0 :=
  p167_l08 zero_lt_one df t
abbrev PrescribedDerivativeAtNewEndpoint := @exercise_4_2_14_c

end Lebl.BasicAnalysis1.Chapter04

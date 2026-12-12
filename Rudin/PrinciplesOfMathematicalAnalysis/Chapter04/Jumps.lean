import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Monotone
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open scoped Classical
variable {E : Set ℝ} {c : E → ℝ}

noncomputable def remark_4_31 (c : E → ℝ) (R : ℝ → ℝ → Prop) (x : ℝ) : ℝ :=
  ∑' i : E, if R i x then c i else 0
noncomputable abbrev SumOfSelectedJumpWeights := @remark_4_31

theorem helper_selected_sum (hp : ∀ i, 0 < c i) (hs : Summable c) (P : E → Prop) :
    Summable (fun i => if P i then c i else 0) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro i
    split <;> simp [(hp i).le]
  intro i
  split <;> simp [(hp i).le]
abbrev SelectedJumpWeightsSummable := @helper_selected_sum

theorem remark_4_31_mono (hp : ∀ i, 0 < c i) (hs : Summable c) (R : ℝ → ℝ → Prop)
    (hr : ∀ z x y, x ≤ y → R z x → R z y) : Monotone (remark_4_31 c R) := by
  intro x y h
  refine Summable.tsum_le_tsum ?_ (helper_selected_sum hp hs (fun i => R i x))
    (helper_selected_sum hp hs (fun i => R i y))
  intro i
  by_cases hi : R i x
  · simp [hi, hr _ _ _ h hi]
  simp only [if_neg hi]
  split <;> simp [(hp i).le]
abbrev IncreasingSelectedWeightSums := @remark_4_31_mono

theorem helper_jump_limit (hp : ∀ i, 0 < c i) (hs : Summable c)
    (R S : ℝ → ℝ → Prop) (x : ℝ) (l : Filter ℝ)
    (h : ∀ i : E, ∀ᶠ y in l, R i y ↔ S i x) :
    Tendsto (remark_4_31 c R) l (𝓝 (remark_4_31 c S x)) := by
  apply tendsto_tsum_of_dominated_convergence
    (f := fun y (i : E) => if R i y then c i else 0)
    (g := fun i : E => if S i x then c i else 0) hs
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [h i] with y hy
    simp only [hy]
  exact Eventually.of_forall fun y i => by
    split <;> simp [Real.norm_eq_abs, abs_of_pos (hp i), (hp i).le]
abbrev DominatedLimitOfSelectedWeights := @helper_jump_limit

theorem remark_4_31_limits (hp : ∀ i, 0 < c i) (hs : Summable c) (x : ℝ)
    (R : ℝ → ℝ → Prop) (hR : ∀ a b, a < b → R a b) (hS : ∀ a b, R a b → a ≤ b) :
    Tendsto (remark_4_31 c R) (𝓝[<] x) (𝓝 (remark_4_31 c (· < ·) x)) ∧
    Tendsto (remark_4_31 c R) (𝓝[>] x) (𝓝 (remark_4_31 c (· ≤ ·) x)) := by
  constructor
  · apply helper_jump_limit hp hs
    intro i
    rcases lt_or_ge (i : ℝ) x with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
      exact iff_of_true (hR _ _ hy) h
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact iff_of_false (fun e => (lt_of_lt_of_le hy h).not_ge (hS _ _ e)) h.not_gt
  apply helper_jump_limit hp hs
  intro i
  rcases le_or_gt (i : ℝ) x with h | h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact iff_of_true (hR _ _ (lt_of_le_of_lt h hy)) h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
  exact iff_of_false (fun e => (show y < (i : ℝ) from hy).not_ge (hS _ _ e)) h.not_ge
abbrev StrictAndInclusiveWeightSumSideLimits := @remark_4_31_limits

theorem remark_4_31_jump (hp : ∀ i, 0 < c i) (hs : Summable c) (x : E) :
    remark_4_31 c (· ≤ ·) x - remark_4_31 c (· < ·) x = c x := by
  unfold remark_4_31
  rw [← (helper_selected_sum hp hs (fun i => (i : ℝ) ≤ x)).tsum_sub
    (helper_selected_sum hp hs (fun i => (i : ℝ) < x)), tsum_eq_single x]
  · simp
  intro i hi
  have h : (i : ℝ) ≠ x := fun e => hi (Subtype.ext e)
  simp [le_iff_lt_or_eq, h]
abbrev JumpEqualsPrescribedWeight := @remark_4_31_jump

theorem remark_4_31_classify (hp : ∀ i, 0 < c i) (hs : Summable c) (x : ℝ) :
    ContinuousWithinAt (remark_4_31 c (· < ·)) (Iio x) x ∧
    ContinuousWithinAt (remark_4_31 c (· ≤ ·)) (Ioi x) x ∧
    (ContinuousAt (remark_4_31 c (· < ·)) x ↔ x ∉ E) ∧
    (ContinuousAt (remark_4_31 c (· ≤ ·)) x ↔ x ∉ E) := by
  have hl := remark_4_31_limits hp hs x (· < ·) (fun _ _ h => h) (fun _ _ h => h.le)
  have hr := remark_4_31_limits hp hs x (· ≤ ·) (fun _ _ h => h.le) (fun _ _ h => h)
  have he : remark_4_31 c (· ≤ ·) x = remark_4_31 c (· < ·) x ↔ x ∉ E := by
    constructor
    · intro eq hx
      have e := remark_4_31_jump hp hs ⟨x, hx⟩
      exact (hp ⟨x,hx⟩).ne' (e.symm.trans (sub_eq_zero.mpr eq))
    intro hn
    apply tsum_congr
    intro i
    have h : (i : ℝ) ≠ x := fun e => hn (e ▸ i.property)
    simp [le_iff_lt_or_eq, h]
  refine ⟨hl.1, hr.2, ⟨fun h => he.mp (tendsto_nhds_unique hl.2
    (h.tendsto.mono_left nhdsWithin_le_nhds)), fun hn => ?_⟩,
    ⟨fun h => he.mp (tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) hr.1),
      fun hn => ?_⟩⟩
  · apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨hl.1, ?_⟩
    rw [ContinuousWithinAt, ← he.mpr hn]
    exact hl.2
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_, hr.2⟩
  rw [ContinuousWithinAt, he.mpr hn]
  exact hr.1
abbrev ExactlyPrescribedDiscontinuitiesAndSideContinuity := @remark_4_31_classify

theorem remark_4_31_exists (hE : E.Countable) :
    ∃ f : ℝ → ℝ, Monotone f ∧ ∀ x, (ContinuousAt f x ↔ x ∉ E) := by
  letI := hE.toEncodable
  let c : E → ℝ := fun i => (1 / 2 : ℝ) ^ Encodable.encode i
  have hp : ∀ i, 0 < c i := fun i => by unfold c; positivity
  have hs : Summable c := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp_injective Encodable.encode_injective
  exact ⟨_, remark_4_31_mono hp hs (· < ·) (fun _ _ _ h k => k.trans_le h),
    fun x => (remark_4_31_classify hp hs x).2.2.1⟩
abbrev MonotoneFunctionWithAnyCountableJumpSet := @remark_4_31_exists

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04

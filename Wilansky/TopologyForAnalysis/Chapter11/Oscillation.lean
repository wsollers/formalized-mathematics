import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity

def puncturedSign (x : ℝ) : ℝ := if 0 < x then 1 else if x = 0 then 0 else -1

private theorem signJump {S : Set ℝ} (both : ∀ r : ℝ, 0 < r → r < 1 → r ∈ S ∧ -r ∈ S) :
    ¬ UniformContinuous (fun x : S => puncturedSign x.val) := by
  intro uniform
  obtain ⟨δ,positive,bound⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  let r := min δ 1 / 4
  have small : 0 < r := by unfold r; positivity
  obtain ⟨right,left⟩ := both r small (by unfold r; linarith [min_le_right δ 1])
  have close : dist (⟨r,right⟩ : S) ⟨-r,left⟩ < δ := by
    change dist r (-r) < δ
    rw [Real.dist_eq,abs_lt]
    unfold r at small ⊢
    constructor <;> linarith [min_le_left δ 1]
  have jump : dist (puncturedSign r) (puncturedSign (-r)) < 1 := bound close
  norm_num [puncturedSign,small,not_lt.mpr (neg_nonpos.mpr small.le),small.ne',Real.dist_eq] at jump

theorem problem_11_2_109 :
    ¬ UniformContinuous (fun x : ({0}ᶜ : Set ℝ) => puncturedSign x.val) :=
  signJump fun r positive _ => by simp [positive.ne']
abbrev SignOnPuncturedLineNotUniform := problem_11_2_109 -- 232:46-49

theorem problem_11_2_3 :
    ∃ S : Set ℝ, Bornology.IsBounded S ∧ ∃ f : S → ℝ, Continuous f ∧
      (∀ x, |f x| ≤ 1) ∧ ¬ UniformContinuous f := by
  let S := Icc (-1:ℝ) 1 \ {0}
  refine ⟨S,isCompact_Icc.isBounded.subset diff_subset,
    fun x => puncturedSign x.val,continuous_iff_continuousAt.mpr ?_,?_,signJump ?_⟩
  · intro x
    have nonzero : x.val ≠ 0 := x.property.2
    rcases lt_or_gt_of_ne nonzero with negative | positive
    · apply (continuousAt_const (y := (-1:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuous_subtype_val.continuousAt.eventually (gt_mem_nhds negative)]
        with y smaller using (by simp [puncturedSign,smaller.not_gt,smaller.ne])
    · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds positive)]
        with y larger using (by simp [puncturedSign,larger])
  · intro x
    change |puncturedSign x.val| ≤ 1
    unfold puncturedSign
    split_ifs <;> norm_num
  · intro r positive small
    exact ⟨⟨⟨by linarith,small.le⟩,positive.ne'⟩,
      ⟨⟨by linarith,by linarith⟩,(neg_lt_zero.mpr positive).ne⟩⟩
abbrev BoundedContinuousJumpOnBoundedDomain := problem_11_2_3 -- 231:46-49

theorem problem_11_3_12 :
    ∃ S : Set ℝ, TotallyBounded S ∧ ∃ f : S → ℝ, Continuous f ∧
      (∀ x, |f x| ≤ 1) ∧ ¬ UniformContinuous f := by
  obtain ⟨S,bounded,witness⟩ := problem_11_2_3
  exact ⟨S,bounded.isCompact_closure.totallyBounded.subset subset_closure,witness⟩
abbrev PrecompactDomainStillAllowsJump := problem_11_3_12 -- 237:29-30

theorem problem_11_2_103 :
    ∃ f g : ℝ × Icc (0:ℝ) 1 → ℝ, UniformContinuous f ∧ UniformContinuous g ∧
      (∀ x, |g x| ≤ 1) ∧ ¬ UniformContinuous (fun x => f x * g x) := by
  refine ⟨Prod.fst,fun x => x.2.val,uniformContinuous_fst,
    uniformContinuous_subtype_val.comp uniformContinuous_snd,
    fun x => by rw [abs_of_nonneg x.2.property.1]; exact x.2.property.2,fun uniform => ?_⟩
  obtain ⟨δ,positive,bound⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  let t := min δ 1 / 2
  have small : 0 < t := by unfold t; positivity
  let y : Icc (0:ℝ) 1 := ⟨t,small.le,by unfold t; linarith [min_le_right δ 1]⟩
  let z : Icc (0:ℝ) 1 := ⟨0,by simp⟩
  have close : dist (t⁻¹,y) (t⁻¹,z) < δ := by
    rw [Prod.dist_eq,max_lt_iff,dist_self]
    refine ⟨positive,?_⟩
    change dist t 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_pos small]
    unfold t; linarith [min_le_left δ 1]
  have far : dist (t⁻¹*t) (t⁻¹*0) < 1 := bound close
  simp [small.ne'] at far
abbrev OneBoundedFactorDoesNotSuffice := problem_11_2_103 -- 232:29-30

theorem problem_11_2_103_hint :
    UniformContinuous Real.sin ∧ (∀ x, |Real.sin x| ≤ 1) ∧
      ¬ UniformContinuous (fun x : ℝ => x * Real.sin x) := by
  refine ⟨Real.lipschitzWith_sin.uniformContinuous,Real.abs_sin_le_one,fun uniform => ?_⟩
  obtain ⟨δ,positive,control⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  let step := min δ Real.pi / 2
  have small : 0 < step := by unfold step; positivity
  have short : step < δ := by unfold step; linarith [min_le_left δ Real.pi]
  have rising := Real.sin_pos_of_pos_of_lt_pi small
    (by unfold step; linarith [min_le_right δ Real.pi,Real.pi_pos])
  obtain ⟨n,large⟩ := exists_nat_gt (1/(2 * Real.pi * Real.sin step))
  let start : ℝ := n * (2 * Real.pi)
  have close : dist (step+start) start < δ := by
    rwa [Real.dist_eq,add_sub_cancel_right,abs_of_pos small]
  have zero : Real.sin start = 0 := by
    simpa [start] using Real.sin_add_nat_mul_two_pi 0 n
  have bound : dist ((step+start) * Real.sin (step+start)) (start * Real.sin start) < 1 :=
    control close
  rw [zero,mul_zero,Real.dist_eq,sub_zero,
    show Real.sin (step+start) = Real.sin step from Real.sin_add_nat_mul_two_pi _ _,
    abs_of_pos (by unfold start; positivity)] at bound
  unfold start at bound
  nlinarith [(div_lt_iff₀ (by positivity)).mp large,mul_pos small rising]
abbrev SineProductFailsUniformControl := problem_11_2_103_hint -- 232:29-30 Real.sin_add_nat_mul_two_pi

theorem problem_11_2_107 :
    ¬ UniformCover (range fun r : Ioo (0:ℝ) 1 =>
      {x : Ioi (0:ℝ) | r.val < x.val ∧ x.val < r.val⁻¹}) := by
  rintro ⟨U,member,cover⟩
  obtain ⟨δ,positive,small⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
  let x : Ioi (0:ℝ) := ⟨δ/2,by change 0 < δ/2; positivity⟩
  obtain ⟨_,⟨r,rfl⟩,inside⟩ := cover x
  have close : dist x (⟨min r.val x.val,lt_min r.property.1 x.property⟩ : Ioi (0:ℝ)) < δ := by
    change dist (δ/2) (min r.val (δ/2)) < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [lt_min r.property.1 (half_pos positive),min_le_right r.val (δ/2)]
  exact (min_le_left r.val x.val).not_gt (inside (small close)).1
abbrev ReciprocalIntervalsHaveNoUniformRadius := problem_11_2_107 -- 232:41-42

theorem problem_11_2_201 : ∃ f : ℝ → ℝ, ¬ BddAbove (range f) ∧
    ∀ n : ℕ, 0 < n → UniformContinuous (fun x => f x ^ n) := by
  let clip := fun x : ℝ => max x 1
  refine ⟨Real.log ∘ clip,?_,fun n positive => ?_⟩
  · rintro ⟨M,upper⟩
    let a := max M 0 + 1
    have large : 1 ≤ Real.exp a := Real.one_le_exp (by unfold a; linarith [le_max_right M 0])
    have bound := upper (mem_range_self (f := Real.log ∘ clip) (Real.exp a))
    simp only [Function.comp_apply,clip,max_eq_left large,Real.log_exp] at bound
    unfold a at bound
    linarith [le_max_left M 0]
  have uniform : UniformContinuous clip := problem_11_2_106_c uniformContinuous_id uniformContinuous_const
  let C : ℝ := n * ((n-1).factorial : ℝ)
  have strict : 0 < C := by unfold C; positivity
  let slope := fun x : ℝ => (n:ℝ) * Real.log x ^ (n-1) * x⁻¹
  have derivative : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt (Real.log ^ n) (slope x) (Ici 1) x :=
    fun x lower => ((Real.hasDerivAt_log (zero_lt_one.trans_le lower).ne').pow n).hasDerivWithinAt
  have bounded : ∀ x ∈ Ici (1:ℝ), ‖slope x‖ ≤ C := by
    intro x lower
    have positiveX : 0 < x := zero_lt_one.trans_le lower
    have logPos := Real.log_nonneg lower
    have estimate := Real.pow_div_factorial_le_exp (Real.log x) logPos (n-1)
    rw [Real.exp_log positiveX,div_le_iff₀ (by positivity)] at estimate
    unfold slope C
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_mul_inv,div_le_iff₀ positiveX]
    simpa [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg (α := ℝ) n)
  apply Metric.uniformContinuous_iff.mpr
  intro ε pos
  obtain ⟨δ,valid,control⟩ := Metric.uniformContinuous_iff.mp uniform (ε/C) (by positivity)
  refine ⟨δ,valid,fun {x y} close => ?_⟩
  have step := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le derivative bounded
    (convex_Ici (1:ℝ)) (show clip y ∈ Ici (1:ℝ) from le_max_right y 1)
    (show clip x ∈ Ici (1:ℝ) from le_max_right x 1)
  rw [dist_eq_norm]
  apply step.trans_lt
  rw [← dist_eq_norm,mul_comm]
  exact (lt_div_iff₀ strict).mp (control close)
abbrev UnboundedLogWithUniformNaturalPowers := problem_11_2_201 -- 232:57-61 Real.pow_div_factorial_le_exp

theorem problem_11_3_17_b :
    ∃ u v : UniformSpace ℝ, CauchyEquivalent u v ∧ u ≠ v := by
  let square := fun x : ℝ => x^2
  let usual := (inferInstance : UniformSpace ℝ)
  have regular : Continuous square := continuous_id.pow 2
  haveI := problem_11_4_10 regular
  exact ⟨usual ⊓ WeakUniformity square,usual,
    problem_11_3_17_d.mpr ((problem_11_4_9_a _).mpr regular),
    mt (problem_11_4_9_b _).mp problem_11_2_4_b⟩
abbrev DistinctCompleteUniformitiesSameCauchyFilters := problem_11_3_17_b -- 237:48-50

end Wilansky.TopologyForAnalysis.Chapter11

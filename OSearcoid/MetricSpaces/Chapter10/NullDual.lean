import OSearcoid.MetricSpaces.Chapter10.Dual
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter07 Filter
open scoped Topology ENNReal NNReal

def nullSequenceSpace : Submodule ℝ BoundedSequences where
  carrier := definition_7_6_2_zero ℝ
  zero_mem' := tendsto_const_nhds
  add_mem' := fun first second => (p127_l12 ℝ _ _ 1 first second).1
  smul_mem' := fun c x member => (p127_l12 ℝ x x c member member).2.2

private def axis (n : ℕ) : nullSequenceSpace := by
  refine ⟨unitVector ∞ n,?_⟩
  change Tendsto (fun k => unitVector ∞ n k) atTop (𝓝 0)
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun _ later =>
    (lp.single_apply_ne (E := fun _ : ℕ => ℝ) ∞ n 1 later.ne').symm)

private def truncate (values : ℕ → ℝ) (indices : Finset ℕ) : nullSequenceSpace :=
  ∑ n ∈ indices, values n • axis n

private theorem truncatedEntry (values : ℕ → ℝ) (indices : Finset ℕ) (j : ℕ) :
    (truncate values indices).val j = if j ∈ indices then values j else 0 := by
  let evaluate : nullSequenceSpace →ₗ[ℝ] ℝ :=
    (lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) ∞ j).comp nullSequenceSpace.subtype
  change evaluate (truncate values indices) = _
  unfold truncate
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  have entry (n : ℕ) : evaluate (axis n) = if j = n then 1 else 0 := by
    change unitVector ∞ n j = _
    by_cases same : j = n
    · subst j; rw [if_pos rfl]; exact lp.single_apply_self _ _ _
    rw [if_neg same]; exact lp.single_apply_ne _ _ _ same
  simp [entry,mul_ite]

private theorem truncatedLimit (x : nullSequenceSpace) :
    Tendsto (fun n => truncate x.val (Finset.range n)) atTop (𝓝 x) := by
  have vanishes : Tendsto (fun j => x.val j) atTop (𝓝 0) := x.property
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨N,tail⟩ := Metric.tendsto_atTop.mp vanishes _ (half_pos positive)
  refine ⟨N,fun n late => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self positive)
  change ‖(truncate x.val (Finset.range n)).val - x.val‖ ≤ ε/2
  apply lp.norm_le_of_forall_le (half_pos positive).le
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,truncatedEntry]
  split
  · simpa using (half_pos positive).le
  next beyond =>
    have pastCutoff : n ≤ j := le_of_not_gt fun before => beyond (Finset.mem_range.mpr before)
    simpa [dist_zero_right] using (tail j (late.trans pastCutoff)).le

private theorem coefficientBound (functional : nullSequenceSpace →L[ℝ] ℝ) (indices : Finset ℕ) :
    ∑ n ∈ indices, |functional (axis n)| ≤ ‖functional‖ := by
  let signs : ℕ → ℝ := fun n => if 0 ≤ functional (axis n) then 1 else -1
  have unit : ‖truncate signs indices‖ ≤ 1 := by
    change ‖(truncate signs indices).val‖ ≤ 1
    apply lp.norm_le_of_forall_le zero_le_one
    intro j
    rw [truncatedEntry]
    unfold signs
    split_ifs <;> norm_num
  have evaluates : functional (truncate signs indices) = ∑ n ∈ indices, |functional (axis n)| := by
    unfold truncate
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul,smul_eq_mul]
    unfold signs
    split
    next nonnegative => rw [one_mul,abs_of_nonneg nonnegative]
    next negative => rw [neg_one_mul,abs_of_neg (lt_of_not_ge negative)]
  rw [← evaluates]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((functional.le_opNorm_of_le unit).trans_eq (mul_one _)))

private def scalarProduct : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

private theorem scalarBound (_ : ℕ) : ‖scalarProduct‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  apply scalarProduct.opNorm_le_bound₂ (by norm_num)
  intro x y
  change ‖x*y‖ ≤ (1:ℝ) * ‖x‖ * ‖y‖
  rw [one_mul,norm_mul]

private def pairing : AbsolutelySummableSequences →L[ℝ] BoundedSequences →L[ℝ] ℝ :=
  lp.dualPairing 1 ∞ (fun _ : ℕ => scalarProduct) (K := 1) scalarBound

private def restrictPairing (a : AbsolutelySummableSequences) : nullSequenceSpace →L[ℝ] ℝ :=
  (pairing a).comp nullSequenceSpace.subtypeL

private theorem pairingAxis (a : AbsolutelySummableSequences) (j : ℕ) :
    restrictPairing a (axis j) = a j := by
  change ∑' n, a n * unitVector ∞ j n = a j
  rw [tsum_eq_single j]
  · rw [unitVector,lp.single_apply_self,mul_one]
  intro n distinct
  rw [unitVector,lp.single_apply_ne _ _ _ distinct,mul_zero]

private theorem pairingIsometry : Isometry restrictPairing := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have bound : ‖pairing‖ ≤ 1 :=
      lp.norm_dualPairing (p := 1) (q := ∞) (fun _ : ℕ => scalarProduct) (K := 1) scalarBound
    have estimate := pairing.le_of_opNorm₂_le_of_le bound
      (le_refl ‖a-b‖) (le_refl ‖x.val‖)
    rw [one_mul,map_sub] at estimate
    exact estimate
  rw [example_7_4_5_norm_one]
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro indices
  have lower := coefficientBound (restrictPairing a - restrictPairing b) indices
  change ∑ n ∈ indices, |restrictPairing a (axis n) - restrictPairing b (axis n)| ≤
    ‖restrictPairing a - restrictPairing b‖ at lower
  simpa only [pairingAxis,lp.coeFn_sub,Pi.sub_apply] using lower

private theorem pairingOnto : Function.Surjective restrictPairing := by
  intro functional
  have summable : Summable (fun n => |functional (axis n)|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) (coefficientBound functional)
  let a : AbsolutelySummableSequences :=
    ⟨fun n => functional (axis n),(example_7_4_5_one _).mpr summable⟩
  refine ⟨a,?_⟩
  ext x
  have agrees (indices : Finset ℕ) :
      restrictPairing a (truncate x.val indices) = functional (truncate x.val indices) := by
    unfold truncate
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul,map_smul,pairingAxis]
  have left := ((restrictPairing a).continuous.tendsto x).comp (truncatedLimit x)
  have right := (functional.continuous.tendsto x).comp (truncatedLimit x)
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => agrees (Finset.range n))) right

theorem p191_l46 :
    ∃ identification : AbsolutelySummableSequences ≃ᵢ (nullSequenceSpace →L[ℝ] ℝ),
      ∀ a x, identification a x = ∑' n, a n * x.val n :=
  ⟨{ toEquiv := Equiv.ofBijective restrictPairing ⟨pairingIsometry.injective,pairingOnto⟩
     isometry_toFun := pairingIsometry }, fun _ _ => rfl⟩
abbrev TheDualOfRealNullSequencesIsTheAbsoluteSumSpace := p191_l46

end OSearcoid.MetricSpaces.Chapter10

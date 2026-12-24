import Wilansky.TopologyForAnalysis.Chapter05.Oscillation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology

namespace DiskCrossings

-- The three graphs are strictly ordered on the open interval. At the
-- vertical axis we can choose which of their limit points to include.
private def strand (offset x : ℝ) : ℝ × ℝ :=
  (x, (1 - x) * (Real.sin x⁻¹ + offset) / 2)

private def side (offset : ℝ) :=
  insert (0,0) (insert (0,offset) (strand offset '' Ioo 0 1))

private def bridge (x : ℝ) := (x, (1+x)/2)

private theorem limitPoint (offset angle : ℝ) {domain : Set ℝ}
    (contains : Ioo 0 1 ⊆ domain) :
    (0, (Real.sin angle + offset)/2) ∈ closure (strand offset '' domain) := by
  let phase (n : ℕ) := angle + (n : ℝ) * (2 * Real.pi)
  have large : Tendsto phase atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < 2 * Real.pi))
  let x (n : ℕ) := (phase n)⁻¹
  have small : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp large
  have limit : Tendsto (fun n => (x n, (1 - x n) * (Real.sin angle + offset) / 2))
      atTop (𝓝 (0, (Real.sin angle + offset)/2)) := by
    simpa using small.prodMk_nhds
      ((((tendsto_const_nhds (x := (1:ℝ))).sub small).mul_const
        (Real.sin angle + offset)).div_const 2)
  apply mem_closure_of_tendsto limit
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    small.eventually (gt_mem_nhds zero_lt_one)] with n positive below
  refine ⟨x n,contains ⟨inv_pos.mpr positive,below⟩,?_⟩
  simp only [strand,x,inv_inv,phase,Real.sin_add_nat_mul_two_pi]

private theorem continuousStrand (offset : ℝ) {domain : Set ℝ} (away : ∀ x ∈ domain, x ≠ 0) :
    ContinuousOn (strand offset) domain := by
  have wave : ContinuousOn (fun x : ℝ => Real.sin x⁻¹) domain :=
    Real.continuous_sin.comp_continuousOn (continuousOn_id.inv₀ away)
  unfold strand
  exact continuousOn_id.prodMk (((continuousOn_const.sub continuousOn_id).mul
    (wave.add continuousOn_const)).div_const _)

private theorem connectedSide (offset : ℝ) (unit : offset = 1 ∨ offset = -1) :
    IsPreconnected (side offset) := by
  have body := isPreconnected_Ioo.image (strand offset)
    (continuousStrand offset (domain := Ioo 0 1) (fun _ member => member.1.ne'))
  apply body.subset_closure ((subset_insert _ _).trans (subset_insert _ _))
  have high := limitPoint offset (Real.pi/2) (domain := Ioo 0 1) Subset.rfl
  have low := limitPoint offset (-(Real.pi/2)) (domain := Ioo 0 1) Subset.rfl
  rw [Real.sin_pi_div_two] at high
  rw [Real.sin_neg,Real.sin_pi_div_two] at low
  refine insert_subset ?_ (insert_subset ?_ subset_closure)
  · rcases unit with rfl | rfl
    · norm_num at low; exact low
    · norm_num at high; exact high
  · rcases unit with rfl | rfl
    · norm_num at high; exact high
    · norm_num at low; exact low

private def horizontal := bridge '' Icc (-1) 0 ∪ strand 0 '' Ioc 0 1

private theorem connectedHorizontal : IsPreconnected horizontal := by
  have left : IsPreconnected (bridge '' Icc (-1) 0) :=
    isPreconnected_Icc.image bridge (by unfold bridge; fun_prop)
  have right := isPreconnected_Ioc.image (strand 0)
    (continuousStrand 0 (domain := Ioc 0 1) (fun _ member => member.1.ne'))
  have tip : (0,1/2) ∈ bridge '' Icc (-1) 0 := ⟨0,by norm_num,by norm_num [bridge]⟩
  have limit : (0,1/2) ∈ closure (strand 0 '' Ioc 0 1) := by
    simpa only [Real.sin_pi_div_two,add_zero] using
      limitPoint 0 (Real.pi/2) (domain := Ioc 0 1) Ioo_subset_Ioc_self
  have extended := right.subset_closure (subset_insert _ _) (insert_subset limit subset_closure)
  have whole := left.union (0,1/2) tip (mem_insert _ _) extended
  rw [union_insert,insert_eq_of_mem (mem_union_left (strand 0 '' Ioc 0 1) tip)] at whole
  exact whole

private def disk := {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1}

private theorem inDisk {offset x : ℝ} (bound : |offset| ≤ 1) (inside : x ∈ Ioc 0 1) :
    strand offset x ∈ disk := by
  have nonnegative : 0 ≤ 1 - x := sub_nonneg.mpr inside.2
  have height : |(1-x) * (Real.sin x⁻¹ + offset) / 2| ≤ 1 - x := by
    rw [abs_div,abs_mul,abs_of_nonneg nonnegative,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have small : |Real.sin x⁻¹ + offset| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one x⁻¹])
    linarith [mul_le_mul_of_nonneg_left small nonnegative]
  change x^2 + ((1-x) * (Real.sin x⁻¹ + offset) / 2)^2 ≤ 1
  nlinarith [sq_le_sq.mpr (height.trans (le_abs_self _)),
    mul_nonneg inside.1.le nonnegative]

private theorem sideInside (offset : ℝ) (unit : offset = 1 ∨ offset = -1) :
    side offset ⊆ disk := by
  rintro _ (rfl | rfl | ⟨x,between,rfl⟩)
  · norm_num [disk]
  · rcases unit with rfl | rfl <;> norm_num [disk]
  · exact inDisk (by rcases unit with rfl | rfl <;> norm_num) (Ioo_subset_Ioc_self between)

private theorem separate (offset : ℝ) (unit : offset = 1 ∨ offset = -1) :
    Disjoint horizontal (side offset) := by
  apply disjoint_left.mpr
  rintro _ (⟨x,between,rfl⟩ | ⟨x,between,rfl⟩) (same | same | ⟨y,interval,same⟩)
  · simp only [bridge,Prod.mk.injEq] at same
    linarith [same.1,same.2]
  · simp only [bridge,Prod.mk.injEq] at same
    rcases unit with rfl | rfl <;> linarith [same.1,same.2]
  · exact interval.1.not_ge ((show y = x from congrArg Prod.fst same).trans_le between.2)
  · exact between.1.ne' (congrArg Prod.fst same)
  · exact between.1.ne' (congrArg Prod.fst same)
  · have equal : y = x := congrArg Prod.fst same
    subst y
    have height := congrArg Prod.snd same
    simp only [strand,add_zero] at height
    rcases unit with rfl | rfl <;> nlinarith [interval.2]

end DiskCrossings

open DiskCrossings in
theorem problem_5_2_206 :
    ∃ A B : Set (ℝ × ℝ), A ⊆ {p | p.1^2 + p.2^2 ≤ 1} ∧ B ⊆ {p | p.1^2 + p.2^2 ≤ 1} ∧
      IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧
      (-1,0) ∈ A ∧ (1,0) ∈ A ∧ (0,-1) ∈ B ∧ (0,1) ∈ B := by
  refine ⟨horizontal,side (-1) ∪ side 1,?_,
    union_subset (sideInside _ (.inr rfl)) (sideInside _ (.inl rfl)),connectedHorizontal,
    (connectedSide _ (.inr rfl)).union (0,0) (mem_insert _ _) (mem_insert _ _)
      (connectedSide _ (.inl rfl)),
    disjoint_union_right.mpr ⟨separate _ (.inr rfl),separate _ (.inl rfl)⟩,
    .inl ⟨-1,by norm_num,by norm_num [bridge]⟩,
    .inr ⟨1,by norm_num,by norm_num [strand]⟩,
    .inl (.inr (.inl rfl)),.inr (.inr (.inl rfl))⟩
  rintro _ (⟨x,between,rfl⟩ | ⟨x,between,rfl⟩)
  · change x^2 + ((1+x)/2)^2 ≤ 1
    have nonnegative : 0 ≤ 1+x := by linarith [between.1]
    nlinarith [mul_nonneg nonnegative (neg_nonneg.mpr between.2)]
  · exact inDisk (by norm_num) between
abbrev DisjointConnectedSetsJoiningOppositeDiskPoints := problem_5_2_206

end Wilansky.TopologyForAnalysis.Chapter05

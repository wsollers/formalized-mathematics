import Zorich.MathematicalAnalysis1.AppendixE.Mass
import Zorich.MathematicalAnalysis1.Chapter06.Extension
import Mathlib.Topology.ContinuousMap.CompactlySupported

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 ExaminationTopics Set Filter Topology
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem p601_l14 (h : a < b) (out : 0 ∉ Ioc a b) (f : ℝ → ℝ) :
    (∀ q : Tagged a b, weightedSum f p601_l06 q = 0) ∧ topic_2_1_9 f p601_l06 a b 0 := by
  have z (q : Tagged a b) : weightedSum f p601_l06 q = 0 := by
    unfold weightedSum
    apply Finset.sum_eq_zero
    intro i hi
    have r := Finset.mem_range.mp hi
    have L := (node_mem q.p r.le).1
    have R := (node_mem q.p r).2
    rcases lt_or_ge a 0 with ha | ha
    · have n : b < 0 := lt_of_not_ge fun u => out ⟨ha,u⟩
      have v := R.trans_lt n
      simp [p601_l06,atomStep,v.not_ge,((q.p.inc i r).trans v).not_ge]
    · have v := ha.trans L
      simp [p601_l06,atomStep,v,v.trans (q.p.inc i r).le]
  exact ⟨z,h,tendsto_const_nhds.congr (fun q => (z q).symm)⟩
abbrev StepOutsideActiveCells := @p601_l14

theorem p601_l16_corrected (q : Tagged a b) {i : ℕ} (hi : i < q.p.n)
    (hit : 0 ∈ Ioc (q.p.x i) (q.p.x (i+1))) (f : ℝ → ℝ) :
    weightedSum f p601_l06 q = f (q.t i) ∧ |q.t i| ≤ Mesh q.p := by
  constructor
  · unfold weightedSum
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp [p601_l06, atomStep, hit.1.not_ge, hit.2]
    intro j hj ne
    rcases lt_or_gt_of_ne ne with h | h
    · have r := (nodes q.p h hi.le).trans_lt hit.1
      simp [p601_l06, atomStep, r.not_ge, ((q.p.inc j (Finset.mem_range.mp hj)).trans r).not_ge]
    · have l := hit.2.trans (nodes q.p h (Finset.mem_range.mp hj).le)
      simp [p601_l06, atomStep, l, l.trans (q.p.inc j (Finset.mem_range.mp hj)).le]
  apply le_trans _ (width_le q.p hi)
  rw [abs_le]; unfold dx
  constructor <;> linarith [hit.1,hit.2,(q.mem i hi).1,(q.mem i hi).2]
abbrev JumpTagAndMeshBound := @p601_l16_corrected

theorem p601_l16_obstruction : ∃ q : Tagged (-1) 1, q.p.n = 1 ∧
    0 ∈ Ioc (q.p.x 0) (q.p.x 1) ∧ weightedSum id p601_l06 q ≠ id (q.p.x 1) := by
  let p : Division (-1) 1 := ⟨1,one_pos,fun i => if i = 0 then -1 else 1,rfl,rfl,by
    intro i hi
    have : i = 0 := by omega
    subst i; norm_num⟩
  exact ⟨leftTags p,rfl,by norm_num [p,leftTags],
    by norm_num [weightedSum,p,leftTags,p601_l06,atomStep]⟩
abbrev RightNodeIsNotTheTag := p601_l16_obstruction

private theorem closePairs {J : ℝ} (h : topic_2_1_9 f g a b J) (ε : ℝ) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ →
      dist (f x) (f y) * dist (g x) (g y) < ε := by
  obtain ⟨δ,d,H⟩ := fine_basis.eventually_iff.mp (Metric.tendsto_nhds.mp h.2 _ (half_pos e))
  have ordered (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
      (xy : x < y) (r : dist x y < δ) : dist (f x) (f y) * dist (g x) (g y) < ε := by
    let p : Division x y := ⟨1,one_pos,fun i => if i = 0 then x else y,rfl,rfl,by
      intro i hi
      have : i = 0 := by omega
      subst i; simpa using xy⟩
    have m : Mesh p < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr xy)] at r
      apply (Finset.sup'_lt_iff _).mpr
      intro i hi
      have : i = 0 := by simpa [p] using hi
      subst i; exact r
    obtain ⟨q,i,n,k,u,_⟩ := p363_l14 hx.1 hy.2 p
      (show Bounded (fun _ => 0) a b from ⟨0,by simp⟩)
    have hi : i < q.n := n
    have l : q.x i = x := by simpa [p] using k 0 (Nat.zero_le _)
    have t : q.x (i+1) = y := k 1 le_rfl
    let s : Tagged a b := ⟨q,Function.update q.x i y,by
      intro j hj
      by_cases w : j = i
      · subst j; simp [cell,l,t,xy.le]
      · simpa [w,leftTags] using (leftTags q).mem j hj⟩
    have C : dist (weightedSum f g s) (weightedSum f g (leftTags q)) < ε :=
      (dist_triangle_right _ _ J).trans_lt
        ((add_lt_add (@H s (u.trans_lt m)) (@H (leftTags q) (u.trans_lt m))).trans_eq (add_halves ε))
    rw [Real.dist_eq, weightedSum, weightedSum] at C
    dsimp only [s,leftTags] at C
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
      (by intro j _ ne; simp [ne]), Function.update_self, l, t, ← sub_mul, abs_mul] at C
    rw [dist_comm,dist_comm (g x),Real.dist_eq,Real.dist_eq]
    exact C
  refine ⟨δ,d,fun x hx y hy r => ?_⟩
  rcases lt_trichotomy x y with l | rfl | l
  · exact ordered x hx y hy l r
  · simpa using e
  rw [dist_comm,dist_comm (g x)]
  exact ordered y hy x hx l (by rwa [dist_comm])

theorem p601_l25 (hc : c ∈ Icc a b) (F : ¬ ContinuousWithinAt f (Icc a b) c)
    (G : ¬ ContinuousWithinAt g (Icc a b) c) : ¬ ∃ J, topic_2_1_9 f g a b J := by
  rintro ⟨J,h⟩
  rw [Metric.continuousWithinAt_iff] at F G
  push_neg at F G
  obtain ⟨u,hu,U⟩ := F
  obtain ⟨v,hv,V⟩ := G
  obtain ⟨δ,d,H⟩ := closePairs h (u/2 * (v/2)) (by positivity)
  obtain ⟨x,hx,r,X⟩ := U _ (half_pos d)
  obtain ⟨y,hy,s,Y⟩ := V _ (half_pos d)
  have l : dist (g x) (g c) < v/2 := by
    by_contra! n
    exact (H x hx c hc (by linarith)).not_ge
      (mul_le_mul (by linarith : u/2 ≤ dist (f x) (f c)) n (by positivity) dist_nonneg)
  have t : dist (f y) (f c) < u/2 := by
    by_contra! n
    exact (H y hy c hc (by linarith)).not_ge
      (mul_le_mul n (by linarith : v/2 ≤ dist (g y) (g c)) (by positivity) dist_nonneg)
  apply (H x hx y hy (by linarith [dist_triangle_right x y c])).not_ge
  exact mul_le_mul (by linarith [dist_triangle (f x) (f y) (f c)])
    (by linarith [dist_comm (g x) (g y),dist_triangle (g y) (g x) (g c)])
    (by positivity) dist_nonneg
abbrev JointDiscontinuityPrecludesLimit := @p601_l25

theorem p601_l19 (h : 0 ∈ Ioc a b) :
    (∃ J, topic_2_1_9 f p601_l06 a b J) ↔ ContinuousWithinAt f (Icc a b) 0 := by
  exact ⟨fun k => Classical.byContradiction fun n =>
      p601_l25 (Ioc_subset_Icc_self h) n (stepDiscontinuous h.1 h.2) k,
    fun u => ⟨f 0,topic_2_1_9_jump h u⟩⟩
abbrev StepIntegrabilityCriterion := @p601_l19

abbrev p601_l29 := CompactlySupportedContinuousMap ℝ ℝ
abbrev ContinuousCompactTests := p601_l29

theorem equation_e_3 (φ : p601_l29) :
    ∀ a b : ℝ, a < 0 → 0 < b → topic_2_1_9 φ p601_l06 a b (φ 0) :=
  fun _ _ l r => topic_2_1_9_jump ⟨l,r.le⟩ φ.continuous.continuousWithinAt
abbrev StepActionOnCompactTests := equation_e_3

theorem p602_l04 {J : ℝ} (h : topic_2_1_9 f g a b J) (k : ℝ) :
    topic_2_1_9 (fun x => k*f x) g a b (k*J) ∧
    topic_2_1_9 f (fun x => k*g x) a b (k*J) := by
  constructor <;> refine ⟨h.1,(h.2.const_mul k).congr fun q => ?_⟩ <;>
    rw [weightedSum, weightedSum, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring
abbrev ScalingStieltjesFactors := @p602_l04

theorem equation_e_4 (hf : ContinuousAt f 0) :
    ∀ a b : ℝ, a < 0 → 0 < b → topic_2_1_9 f p601_l06 a b (f 0) :=
  fun _ _ l r => topic_2_1_9_jump ⟨l,r.le⟩ hf.continuousWithinAt
abbrev DeltaActionAtContinuity := @equation_e_4

theorem p602_l19 :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt p601_l06 0 x) ∧
    ¬ DifferentiableAt ℝ p601_l06 0 ∧
    Tendsto (fun h : ℝ => (p601_l06 0 - p601_l06 (-h))/h) (𝓝[>] 0) atTop ∧
    (∀ h : ℝ, 0 < h → (p601_l06 h - p601_l06 0)/h = 0) := by
  refine ⟨fun x hx => ?_,fun H => ?_,tendsto_inv_nhdsGT_zero.congr' ?_,fun h hh => ?_⟩
  · apply (hasDerivAt_const x (p601_l06 x)).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hx with n | n
    · filter_upwards [gt_mem_nhds n] with y hy; simp [p601_l06,atomStep,n.not_ge,hy.not_ge]
    filter_upwards [lt_mem_nhds n] with y hy; simp [p601_l06,atomStep,n.le,hy.le]
  · exact stepDiscontinuous (a := -1) (by norm_num) zero_le_one
      H.continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have l : 0 < h := hh
    simp [p601_l06,atomStep,not_le.mpr (neg_neg_of_pos l),one_div]
  simp [p601_l06,atomStep,hh.le]
abbrev ClassicalStepSlopes := p602_l19

end
end Zorich.MathematicalAnalysis1.AppendixE

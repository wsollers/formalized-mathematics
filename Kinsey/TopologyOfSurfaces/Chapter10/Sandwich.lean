import Kinsey.TopologyOfSurfaces.Chapter10.Volumes

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Set Metric Bornology MeasureTheory Topology
noncomputable section

theorem p213_l22 (a b c : Globe → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (ea : ∀ x, a (opposite x) = 1-a x)
    (eb : ∀ x, b (opposite x) = 1-b x) (ec : ∀ x, c (opposite x) = 1-c x) :
    definition_10_7 opposite Neg.neg (fun x => (a x-b x,a x-c x)) ∧
      ∃ x, a x = b x ∧ a x = c x := by
  obtain ⟨x, firstDifference, secondDifference⟩ := exercise_10_5 _ _ (ha.sub hb) (ha.sub hc)
  simp only [Pi.sub_apply] at firstDifference secondDifference
  refine ⟨⟨(ha.sub hb).prodMk (ha.sub hc),fun z => Prod.ext ?_ ?_⟩,x,?_,?_⟩
  · change a (opposite z) - b (opposite z) = -(a z-b z)
    rw [ea,eb]; ring
  · change a (opposite z) - c (opposite z) = -(a z-c z)
    rw [ea,ec]; ring
  · linarith only [firstDifference, ea x, eb x]
  · linarith only [secondDifference, ea x, ec x]
abbrev CoincidenceOfSymmetricSweepSelections := p213_l22

theorem p213_l18_counterexample :
    ∃ s : Globe → ℝ, (∀ x, s x ∈ Icc (-1:ℝ) 1 ∧ halves ∅ (x,s x)) ∧
      ¬ Continuous s ∧ ¬ ∀ x, s (opposite x) = -s x := by
  classical
  let s (x : Globe) : ℝ := if x = equator 1 then 0 else 1
  have a : s (equator 1) = 0 := if_pos rfl
  have b : s (opposite (equator 1)) = 1 := if_neg (opposite_ne _)
  refine ⟨s,fun x => ⟨by unfold s; split <;> norm_num,by simp [halves,piece]⟩,?_,
    fun h => by linarith [h (equator 1)]⟩
  intro hc
  have he : equator (-1) = opposite (equator 1) := by
    apply Subtype.ext; simp [equator,opposite]
  have ce : Continuous equator := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  obtain ⟨z,hz⟩ := intermediate_value_univ (a := (1:Circle)) (b := -1) (hc.comp ce)
    (show (1/2:ℝ) ∈ Icc (s (equator 1)) (s (equator (-1))) by rw [a,he,b]; norm_num)
  change s (equator z) = 1/2 at hz
  unfold s at hz
  split at hz <;> norm_num at hz
abbrev BisectorNeedNotReverse := p213_l18_counterexample

variable {A B C : Set Space} {R : ℝ}

/-- The lower endpoint of a median interval moves by at most the largest
displacement of a projected point. Reversal exchanges the two endpoints. -/
-- A specific choice is made because of Errata Kinsey-013.
theorem p213_l18_selector (h : A ⊆ closedBall 0 R) (hr : 0 < R) :
    ∃ s : Globe → ℝ, Continuous s ∧ (∀ x, s (opposite x) = 1-s x) ∧
      ∀ x, s x ∈ Icc (0:ℝ) 1 ∧ halves A (x,R - 2*R*s x) := by
  have ha := isBounded_closedBall.subset h
  have cont (x : Globe) : Continuous fun t => delta A (x,t) :=
    (p213_l10 ha).2.comp (continuous_const.prodMk continuous_id)
  let roots (x : Globe) := Icc (-R) R ∩ {t | delta A (x,t) = 0}
  have least (x : Globe) : ∃ t, IsLeast (roots x) t := by
    obtain ⟨t,ht,he⟩ := p213_l16 h hr.le x
    have hk : IsCompact (roots x) :=
      isCompact_Icc.inter_right (isClosed_eq (cont x) continuous_const)
    exact hk.exists_isLeast ⟨t,ht,(p213_l11 ha _).mpr he⟩
  choose m hm using least
  have bounds (x) : m x ∈ Icc (-R) R := (hm x).1.1
  have zero (x) : delta A (x,m x) = 0 := (hm x).1.2
  have le (x y) : m x ≤ m y + dist (normal x) (normal y) * R := by
    let t := m y + dist (normal x) (normal y) * R
    by_cases ht : t ≤ R
    · have low : -R ≤ t := (bounds y).1.trans (le_add_of_nonneg_right (by positivity))
      have left : delta A (x,-R) ≤ 0 := by
        rw [(p213_l08 h x).2.2.1]; exact neg_nonpos.mpr measureReal_nonneg
      have right : 0 ≤ delta A (x,t) := (zero y).symm.le.trans (shift h x y _)
      obtain ⟨u,hu,eq⟩ := intermediate_value_Icc low (cont x).continuousOn
        (show (0:ℝ) ∈ Icc (delta A (x,-R)) (delta A (x,t)) from ⟨left,right⟩)
      exact ((hm x).2 (show u ∈ roots x from ⟨⟨hu.1,hu.2.trans ht⟩,eq⟩)).trans hu.2
    · exact (bounds x).2.trans (le_of_not_ge ht)
  have cm : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro x
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨r,hr',hδ⟩ := Metric.continuousAt_iff.mp (normal_cont.continuousAt (x := x))
      (ε/R) (div_pos hε hr)
    refine ⟨r,hr',fun y hy => ?_⟩
    have d := (lt_div_iff₀ hr).mp (hδ hy)
    have k := le x y
    rw [dist_comm] at k
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [le y x]
  let u (x : Globe) := (m x - m (opposite x))/2
  have cu : Continuous u := (cm.sub (cm.comp Chapter07.anti_cont)).div_const _
  let s (x : Globe) := (R-u x)/(2*R)
  have pos : 0 < 2*R := by positivity
  refine ⟨s,(continuous_const.sub cu).div_const _,fun x => ?_,fun x => ?_⟩
  · unfold s u
    rw [show opposite (opposite x) = x from Chapter07.anti_twice x]
    field_simp
    <;> ring
  · have rev : delta A (x,-m (opposite x)) = 0 := by
      have a := (p213_l06 A (opposite x,m (opposite x))).2
      rw [zero,neg_zero] at a
      simpa [reversePlane,show opposite (opposite x) = x from Chapter07.anti_twice x] using a
    have b := bounds (opposite x)
    have order : m x ≤ -m (opposite x) :=
      (hm x).2 (show -m (opposite x) ∈ roots x from ⟨⟨neg_le_neg b.2,by linarith [b.1]⟩,rev⟩)
    have lu : m x ≤ u x := by unfold u; linarith
    have ur : u x ≤ -m (opposite x) := by unfold u; linarith
    have cut : R - 2*R*s x = u x := by
      unfold s; rw [mul_div_cancel₀ _ pos.ne']; ring
    refine ⟨⟨div_nonneg (by linarith [b.1]) pos.le,
      (div_le_iff₀ pos).mpr (by linarith [(bounds x).1])⟩,?_⟩
    rw [cut,← p213_l11 ha]
    exact le_antisymm ((increasing ha x ur).trans rev.le)
      ((zero x).symm.le.trans (increasing ha x lu))
abbrev ContinuousSymmetricMedianSweep := @p213_l18_selector

private theorem bisectBounded (ha : IsBounded A) (hb : IsBounded B) (hc : IsBounded C) :
    ∃ p : Plane, halves A p ∧ halves B p ∧ halves C p := by
  obtain ⟨R,hr,sub⟩ := (ha.union (hb.union hc)).subset_ball_lt 0 0
  have h : A ∪ (B ∪ C) ⊆ closedBall 0 R := sub.trans ball_subset_closedBall
  obtain ⟨hA,hB,hC⟩ := (show A ⊆ closedBall 0 R ∧ B ⊆ closedBall 0 R ∧
      C ⊆ closedBall 0 R by simpa only [union_subset_iff] using h)
  obtain ⟨a,ca,oa,ma⟩ := p213_l18_selector hA hr
  obtain ⟨b,cb,ob,mb⟩ := p213_l18_selector hB hr
  obtain ⟨c,cc,oc,mc⟩ := p213_l18_selector hC hr
  obtain ⟨x,e,f⟩ := (p213_l22 a b c ca cb cc oa ob oc).2
  exact ⟨(x,R-2*R*a x),(ma x).2,by rw [e]; exact (mb x).2,by rw [f]; exact (mc x).2⟩

theorem theorem_10_13 (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C) :
    ∃ p : Plane, halves A p ∧ halves B p ∧ halves C p :=
  bisectBounded ha.isBounded hb.isBounded hc.isBounded
abbrev SimultaneousThreeVolumeBisection := @theorem_10_13

-- The preview asks for half of each ingredient, not half of every piece.
theorem p012_l28 {I J K : Type*} [Finite I] [Finite J] [Finite K]
    (bread : I → Set Space) (cheese : J → Set Space) (ham : K → Set Space)
    (hb : ∀ i, IsBounded (bread i)) (hc : ∀ j, IsBounded (cheese j))
    (hh : ∀ k, IsBounded (ham k)) :
    ∃ p : Plane, halves (⋃ i, bread i) p ∧ halves (⋃ j, cheese j) p ∧
      halves (⋃ k, ham k) p :=
  bisectBounded (isBounded_iUnion.mpr hb) (isBounded_iUnion.mpr hc) (isBounded_iUnion.mpr hh)
abbrev SliceCompositeIngredients := @p012_l28

end
end Kinsey.TopologyOfSurfaces.Chapter10

import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Cauchy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Complex Metric Filter MeasureTheory
open scoped ComplexConjugate Topology
variable {a b : ℝ} {γ : ℝ → ℂ}

private lemma firstArc (h : Pieces true γ a b) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ ∃ v : ℝ → ℂ, ContinuousOn v (Icc a c) ∧
      (∀ t ∈ Ioo a c, HasDerivAt γ (v t) t) ∧ ∀ t ∈ Icc a c, v t ≠ 0 := by
  induction h with
  | @arc a b lt v _ k D n => exact ⟨b,lt,le_rfl,v,k,D,n rfl⟩
  | join p q L _ =>
    obtain ⟨c,hc,l,k⟩ := L
    exact ⟨c,hc,l.trans q.lt.le,k⟩

theorem exercise_3_1_13_a {U : Set ℂ} (h : PathIn γ a b U)
    (i : InjOn γ (Ico a b)) : ∃ f : ℂ → ℂ, Continuous f ∧ Line γ a b f ≠ 0 := by
  obtain ⟨c,l,u,v,k,D,N⟩ := firstArc h.1
  obtain ⟨x,hx,j⟩ : ∃ x ∈ Ioo a c, γ x ≠ γ b := by
    obtain ⟨x,hx,xt⟩ := exists_between l
    obtain ⟨y,xy,yt⟩ := exists_between xt
    by_cases w : γ x = γ b
    · exact ⟨y,⟨hx.trans xy,yt⟩,fun e => xy.ne (i ⟨hx.le,xt.trans_le u⟩
        ⟨(hx.trans xy).le,yt.trans_le u⟩ (w.trans e.symm))⟩
    exact ⟨x,⟨hx,xt⟩,w⟩
  let A := fun t => (conj (v x)*v t).re
  have ca : ContinuousOn A (Icc a c) := continuous_re.comp_continuousOn (continuousOn_const.mul k)
  have m : 0 < A x := by
    simp only [A,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (N x (Ioo_subset_Icc_self hx)))]
  let W := Ioo a c ∩ {t | 0 < A t}
  have o : IsOpen W := isOpen_iff_mem_nhds.mpr fun t ht => inter_mem (isOpen_Ioo.mem_nhds ht.1)
    ((ca.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2)).eventually (lt_mem_nhds ht.2))
  let K := Icc a b \ W
  have s : IsClosed (γ '' K) := ((isCompact_Icc.diff o).image_of_continuousOn
    ((p052_l28 h.1).mono sdiff_subset)).isClosed
  have p : γ x ∉ γ '' K := by
    rintro ⟨t,ht,e⟩
    rcases ht.1.2.eq_or_lt with q|q
    · exact j (e.symm.trans (congrArg γ q))
    exact ht.2 ((i ⟨ht.1.1,q⟩ ⟨hx.1.le,hx.2.trans_le u⟩ e).symm ▸
      (show x ∈ W from ⟨hx,m⟩))
  obtain ⟨r,hr,B⟩ := Metric.isOpen_iff.mp s.isOpen_compl _ p
  let w := fun z => max 0 (r-dist z (γ x))
  let f := fun z => (w z : ℂ)*conj (v x)
  have cw : Continuous w := by unfold w; fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have zero (t) (ht : t ∈ Icc a b) (e : t ∉ W) : w (γ t) = 0 := by
    apply max_eq_left
    exact sub_nonpos.mpr <| le_of_not_gt fun z => B (mem_ball.mpr z) ⟨t,⟨ht,e⟩,rfl⟩
  let g := fun t => w (γ t)*A t
  have ca' : ContinuousOn g (Icc a c) :=
    (cw.comp_continuousOn ((p052_l28 h.1).mono (Icc_subset_Icc le_rfl u))).mul ca
  have pos : 0 < ∫ t in a..c, g t := by
    refine intervalIntegral.integral_pos l ca' ?_ ⟨x,Ioo_subset_Icc_self hx,?_⟩
    · intro t ht
      by_cases q : t ∈ W
      · exact mul_nonneg (le_max_left _ _) q.2.le
      unfold g; rw [zero _ ⟨ht.1.le,ht.2.trans u⟩ q,zero_mul]
    exact mul_pos (by simpa [w] using hr : 0 < w (γ x)) m
  have rest : Line γ c b f = 0 := by
    unfold Line definition_3_1_3
    refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le u
      (g := fun _ => (0:ℂ)) ?_) (by simp)
    intro t ht
    simp [f,zero _ ⟨(l.trans ht.1).le,ht.2.le⟩ (fun q => ht.1.not_ge q.1.2.le)]
  refine ⟨f,cf,fun e => pos.ne ?_⟩
  have H := lineSplit h.1 cf.continuousOn (left_mem_Icc.mpr (l.le.trans u))
    ⟨l.le,u⟩ (right_mem_Icc.mpr (l.le.trans u))
  rw [rest,add_zero,e] at H
  have q := Pieces.int (Pieces.sub h.1 le_rfl l u) cf.continuousOn
  calc
    0 = (Line γ a c f).re := by rw [H,zero_re]
    _ = ∫ t in a..c, (f (γ t)*deriv γ t).re := (intervalIntegral.intervalIntegral_re q).symm
    _ = ∫ t in a..c, g t := intervalIntegral.integral_congr_Ioo_of_le l.le fun t ht => by
      simp [g,f,A,(D t ht).deriv,mul_assoc]
abbrev SimpleTraceDetected := @exercise_3_1_13_a

theorem remark_3_1_11 :
    ∃ A : List (ℤ × Track (ball 0 2)), Cycle A ∧ ¬SameChain A [] ∧
      ∀ f, DifferentiableOn ℂ f (ball 0 2) → Along A f = 0 := by
  obtain ⟨⟨⟨k,e⟩,_⟩,_,L⟩ := p056_l47 0 (r := 1) one_pos
  let t : Track (ball 0 2) := ⟨0,2*Real.pi,circleMap 0 1,k,fun x _ =>
    mem_ball.mpr ((mem_sphere.mp (circleMap_mem_sphere 0 zero_le_one x)).trans_lt one_lt_two)⟩
  have h : Cycle [(1,t)] := ⟨_,fun _ _ => rfl,by simp [Track.closed,t,e]⟩
  refine ⟨_,h,?_,fun f d => theorem_3_2_13 isOpen_ball
    ⟨0,mem_ball_self two_pos,(convex_ball 0 2).starConvex (mem_ball_self two_pos)⟩ d h⟩
  intro j
  have v := j (starRingEnd ℂ) continuous_conj.continuousOn
  have i := exercise_3_1_3 (r := 1) one_pos 1
  simp only [Track.run,Along,p058_l90,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,Int.cast_one,one_mul,t,L] at v
  simp [v] at i
abbrev HolomorphicTestsInsufficient := remark_3_1_11

theorem p076_l17 :
    ContinuousOn (fun z : ℂ => z⁻¹) {0}ᶜ ∧ triangleTests (fun z => z⁻¹) {0}ᶜ ∧
      ¬IsExactOn (fun z => z⁻¹) {0}ᶜ :=
  ⟨continuousOn_id.inv₀ (fun _ hz => hz),fun _ _ _ s _ _ _ =>
    theorem_3_2_9 isClosed_singleton.isOpen_compl (fun _ hz => differentiableAt_id.inv hz) s,
    exercise_3_2_6⟩
abbrev MoreraWithoutGlobalPrimitive := p076_l17

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

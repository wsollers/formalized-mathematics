import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter03
open scoped Topology
variable {a b : ℝ} {γ : ℝ → ℂ} {U V : Set ℂ} {x y : ℂ}

private lemma chord (h : a < b) (v : Convex ℝ V) (i : x ∈ V) (j : y ∈ V) (n : x ≠ y) :
    ∃ η, PathIn η a b V ∧ η a = x ∧ η b = y := by
  let u := fun t : ℝ => (t-a)/(b-a)
  have d := sub_pos.mpr h
  have m (t) (ht : t ∈ Icc a b) : u t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) d.le,
      (div_le_one d).mpr (sub_le_sub_right ht.2 a)⟩
  refine ⟨Edge x y ∘ u,⟨.arc h (fun _ => ((1/(b-a):ℝ):ℂ)*(y-x))
    (by unfold Edge definition_3_1_12 u; fun_prop) continuousOn_const ?_ ?_,
    fun t ht => v.segment_subset i j (edgeMem (m t ht))⟩,?_,?_⟩
  · intro t _
    simpa [u,smul_eq_mul,real_smul,mul_comm] using
      (edgeD x y (u t)).scomp t (((hasDerivAt_id' t).sub_const a).div_const (b-a))
  · exact fun _ _ _ => mul_ne_zero (ofReal_ne_zero.mpr (one_div_ne_zero d.ne'))
      (sub_ne_zero.mpr n.symm)
  · simp [u,Edge,definition_3_1_12]
  · simp [u,d.ne',Edge,definition_3_1_12]

private lemma linkInBall (h : a < b) (o : IsOpen V) (v : Convex ℝ V)
    (i : x ∈ V) (j : y ∈ V) : ∃ η, PathIn η a b V ∧ η a = x ∧ η b = y := by
  by_cases n : x = y
  · subst y
    obtain ⟨w,e,k⟩ := ((o.eventually_mem i).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x) |>.and self_mem_nhdsWithin).exists
    have l : w ≠ x := k
    obtain ⟨m,u,t⟩ := exists_between h
    obtain ⟨α,⟨A,M⟩,s,r⟩ := chord u v i e l.symm
    obtain ⟨β,⟨B,N⟩,p,q⟩ := chord t v e i l
    refine ⟨_,⟨(exercise_3_1_11 A B (r.trans p.symm)).1,?_⟩,
      by simp [splice,u.le,s],by simp [splice,t.not_ge,q]⟩
    intro z hz
    unfold splice
    split
    · exact M ⟨hz.1,by assumption⟩
    · exact N ⟨le_of_not_ge (by assumption),hz.2⟩
  exact chord h v i j n

private def followsIn (ε : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :=
  ∃ η, RegularPath η a b ∧ η a = γ a ∧ η b = γ b ∧
    ∀ t ∈ Icc a b, dist (η t) (γ t) < ε

private lemma joinApprox {m ε : ℝ} (h : followsIn ε γ a m) (k : followsIn ε γ m b) :
    followsIn ε γ a b := by
  obtain ⟨α,A,s,r,i⟩ := h
  obtain ⟨β,B,p,q,j⟩ := k
  refine ⟨_,(exercise_3_1_11 A B (r.trans p.symm)).1,
    by simp [splice,A.lt.le,s],by simp [splice,B.lt.not_ge,q],?_⟩
  intro t ht
  by_cases e : t ≤ m
  · rw [splice,if_pos e]; exact i _ ⟨ht.1,e⟩
  rw [splice,if_neg e]; exact j _ ⟨le_of_not_ge e,ht.2⟩

lemma polygonApprox {ε : ℝ} (v : 0 < ε) (l : a < b) (c : ContinuousOn γ (Icc a b))
    (e : γ a = γ b) : ∃ η, ClosedPath η a b ∧ ∀ t ∈ Icc a b, dist (η t) (γ t) < ε := by
  have P := exercise_4_1_5 l.le c (V := fun z => ball z (ε/2)) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (half_pos v)⟩)
  have J : a = b ∨ followsIn ε γ a b := by
    clear e c l
    induction P with
    | start => exact .inl rfl
    | @step s t _ q H ih =>
      obtain ⟨z,h⟩ := H
      obtain ⟨η,⟨k,r⟩,i,j⟩ := linkInBall q isOpen_ball (convex_ball z (ε/2))
        (h (left_mem_Icc.mpr q.le)) (h (right_mem_Icc.mpr q.le))
      have E : followsIn ε γ s t := by
        refine ⟨η,k,i,j,fun x hx => ?_⟩
        linarith [dist_triangle_right (η x) (γ x) z,mem_ball.mp (h hx),mem_ball.mp (r hx)]
      exact .inr (ih.elim (fun u => u.symm ▸ E) (fun R => joinApprox R E))
  obtain ⟨η,k,i,j,t⟩ := J.resolve_left l.ne
  exact ⟨η,⟨k,by rw [i,j,e]⟩,t⟩

theorem exercise_4_5_2 (o : IsOpen U) (l : a < b) (c : ContinuousOn γ (Icc a b))
    (e : γ a = γ b) (m : MapsTo γ (Icc a b) U) :
    ∃ η : ℝ → ℂ, ∃ h : ClosedPath η a b,
      FreeHomotopy U l.le (onInterval c) (onInterval (p052_l28 h.1)) := by
  obtain ⟨ε,v,u⟩ := (isCompact_Icc.image_of_continuousOn c).exists_cthickening_subset_open
    o m.image_subset
  obtain ⟨η,⟨k,j⟩,t⟩ := polygonApprox v l c e
  refine ⟨η,⟨k,j⟩,⟨{ toFun := fun z =>
            (1-(z.1:ℝ)) • onInterval c z.2 + (z.1:ℝ) • onInterval (p052_l28 k) z.2
          continuous_toFun := by fun_prop
          map_zero_left := by simp
          map_one_left := by simp
          prop' := ?_ }⟩⟩
  intro s
  refine ⟨by simp [onInterval,startAt,stopAt,j,e],fun x => u ?_⟩
  apply closedBall_subset_cthickening (mem_image_of_mem γ x.property) ε
  exact convex_closedBall (γ x) ε (mem_closedBall_self v.le)
    (mem_closedBall.mpr (t x x.property).le) (sub_nonneg.mpr s.property.2) s.property.1 (by ring)
abbrev PolygonalLoopApproximation := @exercise_4_5_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

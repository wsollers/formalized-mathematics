import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Schwarz

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric Bornology Chapter02
open scoped Topology ComplexConjugate
variable {f g : ℂ → ℂ} {U : Set ℂ} {p a b z : ℂ}

lemma globalFactor (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) (v : f p = 0)
    (n : ¬ f =ᶠ[𝓝 p] 0) :
    ∃ (k : ℕ) (g : ℂ → ℂ), 0 < k ∧ Holomorphic g U ∧ g p ≠ 0 ∧
      ∀ z ∈ U, f z = (z-p)^k*g z := by
  obtain ⟨k,h,l,u,j,e⟩ := p050_l38 (((p027_l15 o).mp d).analyticAt (o.mem_nhds hp)) v n
  let g := Function.update (fun z => f z/(z-p)^k) p (h p)
  refine ⟨k,g,l,?_,by simpa [g] using j,?_⟩
  · intro z hz
    by_cases q : z = p
    · subst z
      apply u.differentiableAt.congr_of_eventuallyEq
      filter_upwards [e] with w hw
      by_cases t : w = p
      · simp [g,t]
      simp only [g,Function.update_of_ne t,hw.2]
      field_simp [sub_ne_zero.mpr t]
    apply ((d z hz).div (((differentiableAt_id.sub_const p).pow k))
      (pow_ne_zero _ (sub_ne_zero.mpr q))).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds q] with w hw
    exact Function.update_of_ne hw _ _
  intro z hz
  by_cases q : z = p
  · simp [q,v,zero_pow l.ne']
  simp only [g,Function.update_of_ne q]
  field_simp [sub_ne_zero.mpr q]

theorem p088_l23 (o : IsOpen U) (d : Holomorphic f U) (m : MapsTo f U U) (hp : p ∈ U)
    (e : f p = p) (v : deriv f p = 1) (k : ℕ) (dg : Holomorphic g U)
    (h : ∀ z ∈ U, f z-z = (z-p)^k*g z) (n : ℕ) :
    ∃ G : ℂ → ℂ, Holomorphic G U ∧ G p = n*g p ∧
      ∀ z ∈ U, f^[n] z-z = (z-p)^k*G z := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ => differentiableAt_const _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨G,t,j,u⟩ := ih
    have w := p088_l15 o d m hp e n
    have D := (p027_l15 o).mpr ((Complex.differentiableOn_dslope
      (o.mem_nhds hp)).mpr ((p027_l15 o).mp w.2.1))
    refine ⟨fun z => dslope f^[n] p z ^ k * g (f^[n] z) + G z,
      fun z hz => (((D z hz).pow k).mul ((dg _ (w.1 hz)).comp z (w.2.1 z hz))).add
        (t z hz),?_,fun z hz => ?_⟩
    · dsimp only; rw [dslope_same,w.2.2.2.deriv,v,w.2.2.1,j]; push_cast; ring
    have r := sub_smul_dslope f^[n] p z
    rw [smul_eq_mul,w.2.2.1] at r
    rw [Function.iterate_succ_apply',mul_add,← mul_assoc,← mul_pow,r,← h _ (w.1 hz),← u z hz]
    abel
abbrev FirstNonlinearIterateTerm := @p088_l23

theorem exercise_3_5_3_b (o : IsOpen U) (c : IsPreconnected U) (b : IsBounded U)
    (d : Holomorphic f U) (m : MapsTo f U U) (hp : p ∈ U)
    (e : f p = p) (v : deriv f p = 1) : EqOn f id U := by
  apply (((p027_l15 o).mp d).analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_id c hp
  by_contra j
  have D : Holomorphic (fun z => f z-z) U := fun z hz => (d z hz).sub differentiableAt_id
  obtain ⟨k,g,_,dg,q,h⟩ := globalFactor o D hp (sub_eq_zero.mpr e)
    (fun t => j (t.mono fun _ hw => sub_eq_zero.mp hw))
  obtain ⟨R,r,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  obtain ⟨B,l⟩ := isBounded_iff_forall_norm_le.mp b
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*B/R^k)/‖g p‖)
  obtain ⟨G,t,w,u⟩ := p088_l23 o d m hp e v k dg h n
  have A := ((p027_l15 o).mp t).mono s
  have H : ‖G p‖ ≤ 2*B/R^k := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := p) (r := R))
      ⟨A.mono ball_subset_closedBall,A.continuousOn.mono closure_ball_subset_closedBall⟩ ?_
      (subset_closure (mem_ball_self r))
    rw [frontier_ball _ r.ne']
    intro z hz
    have Z := s (sphere_subset_closedBall hz)
    rw [le_div_iff₀ (by positivity),mul_comm,← mem_sphere.mp hz,dist_eq_norm,← norm_pow,
      ← norm_mul,← u z Z]
    exact (norm_sub_le _ _).trans (by linarith [l z Z,l _ ((p088_l15 o d m hp e n).1 Z)])
  rw [w,norm_mul,norm_natCast] at H
  exact ((div_lt_iff₀ (norm_pos_iff.mpr q)).mp hn).not_ge H
abbrev CartanUniqueness := @exercise_3_5_3_b

lemma rotation {u : ℂ} (hu : ‖u‖ = 1) : (fun z => u*z) ∈ Automorphisms disc := by
  have n : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h : InvOn (fun w => u⁻¹*w) (fun z => u*z) disc disc :=
    ⟨fun z _ => inv_mul_cancel_left₀ n z,fun w _ => mul_inv_cancel_left₀ n w⟩
  exact ⟨⟨fun z hz => by simpa [disc,norm_mul,hu] using hz,h.1.injOn,
    h.2.surjOn fun w hw => by simpa [disc,norm_mul,norm_inv,hu] using hw⟩,
    fun _ _ => by fun_prop,_,h,fun _ _ => by fun_prop⟩

lemma bioCongr (o : IsOpen U) (h : f ∈ Automorphisms U) (e : EqOn g f U) :
    g ∈ Automorphisms U := by
  obtain ⟨b,d,w,i,k⟩ := h
  refine ⟨b.congr e.symm,fun z hz => (d z hz).congr_of_eventuallyEq
    ((o.eventually_mem hz).mono fun _ hw => e hw),w,⟨?_,?_⟩,k⟩
  · intro z hz; rw [e hz,i.1 hz]
  intro z hz; rw [e (i.1.mapsTo b.surjOn hz),i.2 hz]

theorem exercise_3_5_6 (ha : a ∈ disc) (hb : b ∈ disc) (n : a ≠ b) :
    ∃ f ∈ Automorphisms disc, f a = b ∧ f b = a ∧
    ∀ g ∈ Automorphisms disc, g a = b → g b = a → EqOn g f disc := by
  let z := Shift a b
  have hz := shiftMaps ha hb
  have na := (exercise_3_5_4_i ha).1
  have nz : z ≠ 0 := fun e =>
    n ((exercise_3_5_4_iii ha).1.1.injOn ha hb (na.trans e.symm))
  let S := fun w => -Shift z w
  have H : S ∈ Automorphisms disc := by
    simpa [Function.comp_def,S] using composeBio (exercise_3_5_4_iii hz).1
      (rotation (u := -1) (by simp))
  let F := Shift (-a) ∘ S ∘ Shift a
  have h : F ∈ Automorphisms disc := composeBio
    (composeBio (exercise_3_5_4_iii ha).1 H) (exercise_3_5_4_iii (negDisc ha)).1
  have x : F a = b := by
    simp [F,S,na,(exercise_3_5_4_i hz).2.1,z,undo ha hb]
  have y : F b = a := by
    simp [F,S,(exercise_3_5_4_i hz).1,(exercise_3_5_4_i (negDisc ha)).2.1,z]
  refine ⟨F,h,x,y,fun g hg u v => ?_⟩
  obtain ⟨B,_,G,i,dG⟩ := h
  have k : G ∈ Automorphisms disc :=
    ⟨⟨i.1.mapsTo B.surjOn,i.2.injOn,i.1.surjOn B.mapsTo⟩,dG,F,i.symm,
      (show F ∈ Automorphisms disc from composeBio
        (composeBio (exercise_3_5_4_iii ha).1 H) (exercise_3_5_4_iii (negDisc ha)).1).2.1⟩
  let T := Shift a ∘ G ∘ g ∘ Shift (-a)
  have j : T ∈ Automorphisms disc := composeBio (composeBio
    (composeBio (exercise_3_5_4_iii (negDisc ha)).1 hg) k) (exercise_3_5_4_iii ha).1
  have t : T 0 = 0 := by
    simp [T,(exercise_3_5_4_i (negDisc ha)).2.1,u,← x,i.1 ha,na]
  have w : T z = z := by
    simp only [T,z,Function.comp_apply,undo ha hb,v]
    rw [show G a = b by rw [← y]; exact i.1 hb]
  obtain ⟨θ,e⟩ := (lemma_3_5_1 j.2.1 j.1.mapsTo t).2.2
    (Or.inl ⟨z,hz,nz,by rw [w]⟩)
  have r : exp (θ*I) = 1 := mul_right_cancel₀ nz (by rw [← e z hz,w,one_mul])
  intro p hp
  have q := e _ (shiftMaps ha hp)
  simp only [T,Function.comp_apply,undo ha hp,r,one_mul] at q
  have l := (exercise_3_5_4_iii ha).1.1.injOn (k.1.mapsTo (hg.1.mapsTo hp)) hp q
  exact (i.2 (hg.1.mapsTo hp)).symm.trans (congrArg F l)
abbrev UniqueDiscExchange := @exercise_3_5_6

def unitBoundary (f : ℂ → ℂ) := ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ = 1

lemma boundaryNotZero (s : closedBall (0:ℂ) 1 ⊆ U) (h : unitBoundary f) :
    ∃ z ∈ U, f z ≠ 0 :=
  ⟨1,s (by simp [mem_closedBall]),norm_ne_zero_iff.mp (by
    rw [h 1 (by simp [mem_sphere])]; norm_num)⟩

theorem exercise_3_5_8_a (o : IsOpen U) (c : IsPreconnected U)
    (s : closedBall (0:ℂ) 1 ⊆ U) (d : Holomorphic f U) (h : unitBoundary f) :
    {z ∈ disc | f z = 0}.Finite := by
  by_cases n : ∃ a, ∀ z ∈ U, f z = a
  · obtain ⟨a,k⟩ := n
    obtain ⟨w,hw,v⟩ := boundaryNotZero s h
    exact (finite_empty.subset fun z hz => (v ((k w hw).trans
      ((k z (s (mem_closedBall_zero_iff.mpr (show ‖z‖ < 1 from hz.1).le))).symm.trans hz.2))).elim)
  refine (exercise_2_4_14 o c ((corollary_3_3_2 o).mp d) n (isCompact_closedBall 0 1) s).subset ?_
  intro z hz
  have j := mem_closedBall_zero_iff.mpr (show ‖z‖ < 1 from hz.1).le
  exact ⟨⟨s j,hz.2⟩,j⟩
abbrev FinitelyManyInteriorZeros := @exercise_3_5_8_a

theorem exercise_3_5_8_b (o : IsOpen U) (c : IsPreconnected U)
    (s : closedBall (0:ℂ) 1 ⊆ U) (d : Holomorphic f U) (h : unitBoundary f)
    (n : ∀ z ∈ disc, f z ≠ 0) : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ U, f z = a := by
  have q : disc ⊆ U := unitDisc.symm ▸ ball_subset_closedBall.trans s
  have D := ((p027_l15 o).mp d).mono s
  rw [unitDisc] at n
  obtain ⟨a,k⟩ := (exercise_3_3_20 isOpen_ball
    ((convex_ball (0:ℂ) 1).isConnected ⟨0,mem_ball_self one_pos⟩) isBounded_ball
    ⟨D.mono ball_subset_closedBall,D.continuousOn.mono closure_ball_subset_closedBall⟩
    (M := 1) (by rw [frontier_ball _ one_ne_zero]; exact h)).resolve_right
      (by rintro ⟨z,hz,e⟩; exact n z hz e)
  have e := propagate o c ((p027_l15 o).mp d) (q zeroDisc)
    ((isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) one_pos)).mono
      fun _ hz => (k _ hz).trans (k 0 (mem_ball_self one_pos)).symm)
  refine ⟨f 0,?_,e⟩
  rw [← e 1 (s (by simp [mem_closedBall]))]
  exact h 1 (by simp [mem_sphere])
abbrev ZeroFreeBoundaryRigidity := @exercise_3_5_8_b

def remove (a : ℂ) (f : ℂ → ℂ) := fun z => dslope f a z * (1-conj a*z)

theorem exercise_3_5_8_c (o : IsOpen U) (ha : a ∈ disc) (u : a ∈ U)
    (d : Holomorphic f U) (h : unitBoundary f) (e : f a = 0) :
    Holomorphic (remove a f) U ∧ unitBoundary (remove a f) ∧
    (∀ z ≠ a, remove a f z = f z * (1-conj a*z)/(z-a)) ∧
    ∀ z ∈ closedBall (0:ℂ) 1, Shift a z * remove a f z = f z := by
  have k (z : ℂ) (hz : ‖z‖ ≤ 1) : Shift a z * remove a f z = f z := by
    unfold Shift p088_l29 remove
    rw [div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ (denom ha hz),
      ← smul_eq_mul,sub_smul_dslope,e,sub_zero]
  refine ⟨(p027_l15 o).mpr (((Complex.differentiableOn_dslope (o.mem_nhds u)).mpr
    ((p027_l15 o).mp d)).mul (by fun_prop)),?_,?_,fun z hz => k z (mem_closedBall_zero_iff.mp hz)⟩
  · intro z hz
    have j := congrArg norm (k z (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hz)))
    rw [norm_mul,h z hz,show ‖Shift a z‖ = 1 by simpa [mem_sphere] using shiftSphere ha hz,
      one_mul] at j
    exact j
  intro z hz; rw [remove,dslope_of_ne _ hz,slope_def_field,e,sub_zero]; ring
abbrev RemoveDiscZero := @exercise_3_5_8_c

theorem exercise_3_5_9 (d : Holomorphic f disc) (m : MapsTo f disc disc)
    (S : Finset ℂ) (h : ∀ a ∈ S, a ∈ disc ∧ f a = 0) (hz : z ∈ disc) :
    ‖f z‖ ≤ ‖∏ a ∈ S, Shift a z‖ := by
  suffices ∀ g : ℂ → ℂ, Holomorphic g disc → (∀ w ∈ disc, ‖g w‖ ≤ 1) →
      (∀ a ∈ S, a ∈ disc ∧ g a = 0) → ‖g z‖ ≤ ‖∏ a ∈ S, Shift a z‖ from
    this f d (fun w hw => (show ‖f w‖ < 1 from m hw).le) h
  clear h
  induction S using Finset.induction_on with
  | empty => intro g _ k _; simpa using k z hz
  | @insert a S v ih =>
    intro g D b q
    obtain ⟨ha,e⟩ := q a (Finset.mem_insert_self _ _)
    let H := g ∘ Shift (-a)
    have j := (exercise_3_5_4_iii (negDisc ha)).1
    have y : Holomorphic H disc := fun w hw => (D _ (j.1.mapsTo hw)).comp w (j.2.1 w hw)
    have E : H 0 = 0 := by simp [H,(exercise_3_5_4_i (negDisc ha)).2.1,e]
    let G := dslope H 0 ∘ Shift a
    have k : Holomorphic G disc := fun w hw =>
      ((p027_l15 discOpen).mpr ((Complex.differentiableOn_dslope (discOpen.mem_nhds zeroDisc)).mpr
        ((p027_l15 discOpen).mp y)) _ (shiftMaps ha hw)).comp _ ((exercise_3_5_4_iii ha).1.2.1 w hw)
    have r (w) (hw : w ∈ disc) : Shift a w * G w = g w := by
      have J := sub_smul_dslope H 0 (Shift a w)
      rw [E,sub_zero,sub_zero,smul_eq_mul] at J
      simpa only [G,H,Function.comp_apply,undo ha hw] using! J
    have u (w) (hw : w ∈ disc) : ‖G w‖ ≤ 1 := by
      have Y := (p027_l15 discOpen).mp y
      have M : MapsTo H disc (closedBall (H 0) 1) := by
        rw [E]; exact fun t ht => mem_closedBall_zero_iff.mpr (b _ (j.1.mapsTo ht))
      have W := shiftMaps ha hw
      rw [unitDisc] at Y M W
      simpa [G] using Complex.norm_dslope_le_div_of_mapsTo_ball Y M W
    have t : ∀ w ∈ S, w ∈ disc ∧ G w = 0 := by
      intro w hw
      obtain ⟨x,l⟩ := q w (Finset.mem_insert_of_mem hw)
      refine ⟨x,(mul_eq_zero.mp ((r w x).trans l)).resolve_left ?_⟩
      intro n
      have A := (exercise_3_5_4_iii ha).1.1.injOn x ha (n.trans (exercise_3_5_4_i ha).1.symm)
      exact v (A ▸ hw)
    rw [← r z hz,Finset.prod_insert v,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (ih G k u t) (norm_nonneg _)
abbrev FiniteSchwarzProduct := @exercise_3_5_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

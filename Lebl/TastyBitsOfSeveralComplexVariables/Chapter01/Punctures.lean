import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Zeros

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Function Set Filter Metric Complex
open scoped Topology

section Bidisc
local notation "D" => UnitPolydisc 2
variable {f : Space 2 → ℂ}

theorem exercise_1_1_8_a (hc : ContinuousOn f (closure D \ {0}))
    (hf : definition_1_1_2 (D \ {0}) f) :
    ∃ M : ℝ, ∀ x ∈ closure D \ {0}, ‖f x‖ ≤ M := by
  have hk : IsCompact (frontier D) :=
    (isBounded_ball.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hs : frontier D ⊆ closure D \ {0} := by
    rintro x hx
    refine ⟨hx.1, ?_⟩
    rintro (rfl : x = 0)
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (ball_mem_nhds _ one_pos))
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  refine ⟨M, fun x hx => ?_⟩
  by_cases h : x ∈ D
  swap
  · exact hm x ⟨hx.1, fun e => h (interior_subset e)⟩
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! he
    exact hx.2 (funext he)
  obtain ⟨i,hi⟩ := exists_ne j
  let L := fun t : ℂ => update x i t
  have hn (t) : L t ≠ 0 := by
    intro e; exact hj (by simpa [L,update_of_ne hi.symm] using congrFun e j)
  have hL : MapsTo L (ball 0 1) D := fun _ ht => replace_mem one_pos h ht
  have c := (update_diff x i).continuous
  have hd : DiffContOnCl ℂ (slice f x i) (ball 0 1) :=
    ⟨fun t ht => (slice_at hf ⟨hL ht,hn t⟩).differentiableWithinAt,
      hc.comp c.continuousOn (fun t ht => ⟨hL.closure c ht,hn t⟩)⟩
  have hbd : MapsTo L (frontier (ball 0 1)) (frontier D) := by
    intro t ht
    refine ⟨hL.closure c ht.1, fun e => ht.2 ?_⟩
    rw [isOpen_ball.interior_eq]
    simpa [L,mem_ball] using p013_l32.mp (interior_subset e) i
  simpa [slice] using norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun t ht => hm _ (hbd ht))
    (subset_closure (mem_ball_zero_iff.mpr (p013_l32.mp h i)))
abbrev PuncturedBidiscBound := @exercise_1_1_8_a

theorem exercise_1_1_8_b (hc : ContinuousOn f (closure D \ {0}))
    (hf : definition_1_1_2 (D \ {0}) f) :
    ∃ F, ContinuousOn F (closure D) ∧ definition_1_1_2 D F ∧ EqOn F f (closure D \ {0}) := by
  let g := fun z : Space 2 => z 0
  have hD : Chapter00.p006_l08 D :=
    ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩⟩
  have hg : definition_1_1_2 D g := of_joint hD.1 (by unfold g; fun_prop)
  have hn : ¬ EqOn g 0 D := by
    intro e
    have := e (show (![(1/2:ℂ),0] : Space 2) ∈ D from p013_l32.mpr (by
      intro i; fin_cases i <;> norm_num))
    norm_num [g] at this
  obtain ⟨ho,hd⟩ := p041_l37 hD hg hn
  have hs : regularSet D g ⊆ D \ {0} := by
    rintro x ⟨hx,he⟩
    exact ⟨hx,fun h => he (by simp [g,show x = 0 from h])⟩
  obtain ⟨M,hm⟩ := exercise_1_1_8_a hc hf
  obtain ⟨H,hH,he,_⟩ := theorem_1_6_1 hD hg hn
    (of_joint ho ((joint (isOpen_ball.sdiff isClosed_singleton) hf).mono hs))
    (fun x _ => ⟨M, by filter_upwards [self_mem_nhdsWithin] with z hz using hm _ ⟨subset_closure hz.1,(hs hz).2⟩⟩)
  have h' : EqOn H f (D \ {0}) := he.of_subset_closure
    ((p015_l90 hD.1 hH).mono sdiff_subset)
    (hc.mono (fun _ h => ⟨subset_closure h.1,h.2⟩)) hs (sdiff_subset.trans hd)
  let F := update f 0 (H 0)
  have hF : EqOn F H D := by
    intro x hx
    by_cases e : x = 0
    · simp [F,e]
    · rw [show F x = f x from update_of_ne e _ _]; exact (h' ⟨hx,e⟩).symm
  have hd' := (joint hD.1 hH).congr hF
  refine ⟨F,fun x hx => ?_,of_joint hD.1 hd',fun _ h => update_of_ne h.2 _ _⟩
  by_cases e : x = 0
  · subst x
    exact (hd'.continuousOn.continuousAt (ball_mem_nhds _ one_pos)).continuousWithinAt
  apply ContinuousWithinAt.congr_of_eventuallyEq _ _ (update_of_ne e _ _)
  · exact (hc x ⟨hx,e⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)] with y hy
    exact update_of_ne hy _ _
abbrev FillBidiscPuncture := @exercise_1_1_8_b
end Bidisc

theorem exercise_1_6_1 {n : ℕ} {U D : Set (Space n)} {F : Space n → ℂ} {a}
    (hm : p027_l26 U D F) (hp : p027_l31 U D F a) :
    ∃ s : ℕ → Space n, (∀ k, s k ∈ D) ∧ Tendsto s atTop (𝓝 a) ∧
      Tendsto (fun k => ‖F (s k)‖) atTop atTop := by
  obtain ⟨_,ho,_,_,hF,hl⟩ := hm
  obtain ⟨W,ha,hW,g,h,hw,hg,hh,hd,hq⟩ := hl a hp.1
  have large (r M : ℝ) (hr : 0 < r) : ∃ x ∈ D, dist x a < r ∧ M < ‖F x‖ := by
    by_contra! hsmall
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hw.mem_nhds ha) (ball_mem_nhds _ hr))
    let B := ball a δ
    have hB : Chapter00.p006_l08 B :=
      ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨a,mem_ball_self hδ⟩⟩
    have sub : B ⊆ W := fun _ hx => (hsub hx).1
    have hH := of_joint hB.1 ((joint hw hh).mono sub)
    let A := regularSet B h
    have dense : B ⊆ closure (A ∩ D) := by
      intro x hx
      have he := hB.1.inter_closure ⟨hx,hd (sub hx)⟩
      refine closure_mono ?_ he
      intro y hy; exact ⟨⟨hy.1,hy.2.2⟩,hy.2.1.2⟩
    have hn : ¬ EqOn h 0 B := by
      intro hz
      obtain ⟨x,_,hx,_⟩ := mem_closure_iff.mp (dense (mem_ball_self hδ)) B hB.1 (mem_ball_self hδ)
      exact hx.2 (hz hx.1)
    have hA := (p041_l37 hB hH hn).1
    let q := fun x => g x / h x
    have hQ : definition_1_1_2 A q := of_joint hA (by
      have m : A ⊆ W := inter_subset_left.trans sub
      simpa only [q,Pi.mul_def,Pi.inv_def,div_eq_mul_inv] using!
        ((joint hw hg).mono m).mul (((joint hw hh).mono m).inv (fun x hx => hx.2)))
    have eq : EqOn q F (A ∩ D) := fun x hx =>
      (eq_div_iff (show h x ≠ 0 from hx.1.2) |>.mpr (hq x ⟨sub hx.1.1,hx.2⟩)).symm
    have bound (x) (hx : x ∈ A) : ‖q x‖ ≤ M := by
      by_contra! he
      have hN := ((p015_l90 hA hQ).continuousAt (hA.mem_nhds hx)).norm.eventually
        (lt_mem_nhds he)
      obtain ⟨y,hy,hY⟩ := (mem_closure_iff_nhds.mp (dense hx.1) _ hN)
      change M < ‖q y‖ at hy
      exact hy.not_ge (by rw [eq hY]; exact hsmall _ hY.2 (hsub hY.1.1).2)
    obtain ⟨G,hG,he,_⟩ := theorem_1_6_1 hB hH hn hQ
      (fun x _ => ⟨M,by filter_upwards [self_mem_nhdsWithin] with y hy using bound y hy⟩)
    exact hp.2 ⟨B,mem_ball_self hδ,sub.trans hW,hB.1,G,hG,
      (show EqOn F G (A ∩ D) from fun x hx => (eq hx).symm.trans (he hx.1).symm
        ).of_subset_closure ((p015_l90 ho hF).mono inter_subset_right)
        ((p015_l90 hB.1 hG).mono inter_subset_left) (fun _ h => ⟨h.1.1,h.2⟩)
        (inter_subset_left.trans dense)⟩
  choose s hs ht hb using fun k : ℕ => large (1 / ((k:ℝ)+1)) k (by positivity)
  exact ⟨s,hs,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (ht k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat),
    tendsto_atTop_mono (fun k => (hb k).le) tendsto_natCast_atTop_atTop⟩
abbrev BlowupSequenceAtPole := @exercise_1_6_1

-- On a punctured box the local representatives glue by taking limits from
-- the original dense open set. A slice missing the puncture carries the
-- boundary bound to each interior point, contradicting blowup at a pole.
theorem p027_l34 {n : ℕ} (hn : 2 ≤ n) {U D : Set (Space n)} {F : Space n → ℂ} {a}
    (hm : p027_l26 U D F) (hp : p027_l31 U D F a) :
    ∃ᶠ x in 𝓝[≠] a, p027_l31 U D F x := by
  by_contra h
  obtain ⟨s,hs,ht,hTop⟩ := exercise_1_6_1 hm hp
  obtain ⟨hu,ho,sub,dense,hF,_⟩ := hm
  have ha : a ∉ D := fun hd => hp.2 ⟨D,hd,sub,ho,F,hF,fun _ _ => rfl⟩
  obtain ⟨W,hW,hreg⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (not_frequently.mp h)
  obtain ⟨r,hr,hbox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hW (hu.mem_nhds hp.1))
  let H (x) := limUnder (𝓝[D] x) F
  have eq : EqOn H F D := fun x hx => by
    haveI : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
    exact ((p015_l90 ho hF) x hx).tendsto.limUnder_eq
  have hd (x) (hx : x ∈ closedBall a r) (he : x ≠ a) : DifferentiableAt ℂ H x := by
    have hxU := (hbox hx).2
    have ex : ∃ V, x ∈ V ∧ V ⊆ U ∧ IsOpen V ∧
        ∃ g, definition_1_1_2 V g ∧ EqOn F g (V ∩ D) :=
      Classical.byContradiction fun h => hreg ⟨(hbox hx).1,he⟩ ⟨hxU,h⟩
    obtain ⟨V,hxV,hvu,hv,g,hg,heq⟩ := ex
    refine ((joint hv hg).differentiableAt (hv.mem_nhds hxV)).congr_of_eventuallyEq ?_
    filter_upwards [hv.mem_nhds hxV] with y hy
    haveI : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense (hvu hy))
    apply Tendsto.limUnder_eq
    refine (((p015_l90 hv hg).continuousAt (hv.mem_nhds hy)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hy)]
      with z hz hz' using (heq ⟨hz',hz⟩).symm
  have hc : ContinuousOn H (sphere a r) := fun x hx =>
    (hd x (sphere_subset_closedBall hx) (fun e => by
      subst x; simpa [mem_sphere,hr.ne] using hx)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn hc
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (ball_mem_nhds a hr)).and
    (hTop.eventually (eventually_gt_atTop M))).exists
  obtain ⟨j,hj⟩ : ∃ j, s k j ≠ a j := by
    by_contra! e; exact ha ((funext e : s k = a) ▸ hs k)
  letI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨i,hi⟩ := exists_ne j
  let L (w) := update (s k) i w
  have hL : MapsTo L (closedBall (a i) r) (closedBall a r) := by
    intro w hw
    apply (dist_pi_le_iff hr.le).mpr
    intro l
    by_cases e : l = i
    · simpa [L,e] using mem_closedBall.mp hw
    · simpa [L,update_of_ne e] using ((dist_pi_lt_iff hr).mp hk l).le
  have ne (w) : L w ≠ a := fun e => hj (by simpa [L,update_of_ne hi.symm] using congrFun e j)
  have d : DifferentiableOn ℂ (H ∘ L) (closedBall (a i) r) := fun w hw =>
    ((hd _ (hL hw) (ne w)).comp w (update_diff (s k) i w)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ (H ∘ L) (ball (a i) r) :=
    ⟨d.mono ball_subset_closedBall,d.continuousOn.mono closure_ball_subset_closedBall⟩
  have bd (w) (hw : w ∈ frontier (ball (a i) r)) : ‖(H ∘ L) w‖ ≤ M := by
    have hw' := frontier_ball_subset_sphere hw
    apply hM
    exact le_antisymm (mem_closedBall.mp (hL (sphere_subset_closedBall hw')))
      (by simpa [L,mem_sphere.mp hw'] using dist_le_pi_dist (L w) a i)
  apply hk'.not_ge
  rw [← eq (hs k)]
  simpa [L] using norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl bd
    (subset_closure (show s k i ∈ ball (a i) r from (dist_pi_lt_iff hr).mp hk i))
abbrev PolesAccumulate := @p027_l34

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

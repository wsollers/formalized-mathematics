import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscPullback
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscTests
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Potentials

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter InnerProductSpace
open scoped Topology
variable {n : ℕ} {U : Set (Space n)}
local notation "D" => Chapter00.UnitDisc
local notation "J" => Icc (0:ℝ) 1

private lemma rim_compact : IsCompact (frontier D) :=
  isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

def deformation (U : Set (Space n)) :=
  ∀ P : ℝ → ℂ → Space n, (∀ t, ∀ z ∈ closure D, ContinuousAt (Function.uncurry P) (t,z)) →
    (∀ t, DifferentiableOn ℂ (P t) D) → MapsTo (P 0) (closure D) U →
    (∀ t ∈ J, MapsTo (P t) (frontier D) U) → ∀ t ∈ J, MapsTo (P t) (closure D) U

theorem p093_l27 (o : IsOpen U) (d : discProperty U) : deformation U := by
  intro P c h init rim
  let A := {t | MapsTo (P t) (closure D) U}
  have co (t) (z) (hz : z ∈ closure D) : ContinuousAt (P t) z :=
    (c t z hz).comp (x := z) (continuousAt_const.prodMk continuousAt_id)
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (show ∀ᶠ s in 𝓝 t, ∀ z ∈ closure D, P s z ∈ U from
      isBounded_ball.isCompact_closure.eventually_forall_of_forall_eventually fun z hz =>
        (c t z hz).preimage_mem_nhds (o.mem_nhds (ht hz)))
  let K := Function.uncurry P '' (J ×ˢ frontier D)
  have k : IsCompact K := (isCompact_Icc.prod rim_compact).image_of_continuousOn
    fun q hq => (c _ _ (frontier_subset_closure hq.2)).continuousWithinAt
  have s : K ⊆ U := image_subset_iff.mpr fun _ hq => rim _ hq.1 hq.2
  let I := {t : ℝ // t ∈ J ∩ A ∧ definition_1_4_5 (P t)}
  let G (t : I) := P t.val
  have ok : p090_l48 K U := by rw [p090_l48,k.isClosed.closure_eq]; exact ⟨k,s⟩
  have b : p090_l48 (⋃ i, G i '' closure D) U := by
    apply d G (fun i => ⟨i.property.2,fun z hz => (co _ z hz).continuousWithinAt⟩)
      (fun i => i.property.1.2)
    apply ok.mono
    apply iUnion_subset
    rintro i _ ⟨z,hz,rfl⟩
    exact ⟨(i.val,z),⟨i.property.1.1,hz⟩,rfl⟩
  have sub : ∀ t ∈ J ∩ A, MapsTo (P t) (closure D) ((⋃ i, G i '' closure D) ∪ K) := by
    intro t ht z hz
    by_cases disc : definition_1_4_5 (P t)
    · exact .inl (mem_iUnion.mpr ⟨⟨t,ht,disc⟩,z,hz,rfl⟩)
    have const : EqOn (P t) (fun _ => P t 0) D := fun w hw =>
      Classical.byContradiction fun e => disc ⟨h t,w,hw,0,mem_ball_self one_pos,e⟩
    have e := const.of_subset_closure (t := closure D)
      (fun y hy => (co t y hy).continuousWithinAt) continuousOn_const subset_closure Subset.rfl
    have one : (1:ℂ) ∈ frontier D := by simp [Chapter00.p009_l21.2]
    exact .inr ⟨(t,1),⟨ht.1,one⟩,(e (frontier_subset_closure one)).trans (e hz).symm⟩
  have inc : J ⊆ A := by
    -- Intersect the parameter set with the interval before taking closure.
    have closed : IsClosed (J ∩ A) := by
      apply isClosed_of_closure_subset
      intro t ht
      refine ⟨closure_minimal inter_subset_left isClosed_Icc ht,fun z hz => ?_⟩
      have l : ContinuousAt (fun t => P t z) t :=
        (c t z hz).comp (x := t) (f := fun t => (t,z)) (continuousAt_id.prodMk continuousAt_const)
      haveI : (𝓝[J ∩ A] t).NeBot := mem_closure_iff_clusterPt.mp ht
      have j := mem_closure_of_tendsto (l.continuousWithinAt (s := J ∩ A))
        (eventually_mem_nhdsWithin.mono fun w hw => sub w hw hz)
      rw [closure_union,k.isClosed.closure_eq] at j
      exact j.elim (fun h => b.2 h) (fun h => s h)
    have all : J ⊆ A ∪ (J ∩ A)ᶜ := fun t ht => or_iff_not_imp_left.mpr fun e k => e k.2
    intro t ht
    by_contra miss
    obtain ⟨z,hz,za,zn⟩ := isPreconnected_Icc A _ op closed.isOpen_compl all
      ⟨0,left_mem_Icc.mpr zero_le_one,init⟩ ⟨t,ht,fun j => miss j.2⟩
    exact zn ⟨hz,za⟩
  exact fun t ht => inc ht
abbrev PropagateDiscFamily := @p093_l27

private abbrev H (n) := EuclideanSpace ℂ (Fin n)

def euclideanDomain (U : Set (Space n)) := (euclid n).symm ⁻¹' U

private lemma transfer (d : Chapter00.p006_l08 U) :
    Chapter00.p006_l08 (euclideanDomain U) :=
  ⟨d.1.preimage (euclid n).symm.continuous,
    (euclid n).symm.toHomeomorph.isConnected_preimage.mpr d.2⟩

private lemma transfer_proper (p : U ≠ univ) : euclideanDomain U ≠ univ := by
  intro full
  apply p
  exact eq_univ_of_forall fun x => by
    have h : euclid n x ∈ euclideanDomain U := full.symm ▸ mem_univ _
    simpa [euclideanDomain] using h

private lemma back (d : Chapter00.p006_l08 U) (h : p092_l09 (euclideanDomain U)) : p092_l09 U := by
  obtain ⟨_,f,c,k,s⟩ := h
  have m : MapsTo (euclid n) U (euclideanDomain U) := by
    intro x hx; simpa [euclideanDomain] using hx
  exact ⟨d,f ∘ euclid n,c.comp (euclid n).continuous.continuousOn m,
    k.linear (euclid n).toContinuousLinearMap m,fun r =>
      ((s r).image (euclid n).symm.continuous.continuousOn
        (show MapsTo (euclid n).symm (euclideanDomain U) U from fun _ hz => hz)).mono
        fun z hz => ⟨euclid n z,⟨m hz.1,hz.2⟩,(euclid n).symm_apply_apply z⟩⟩

private lemma collar {W : Set (H n)} (o : IsOpen W) (p : W ≠ univ) {x : H n} (hx : x ∈ W) :
    0 < infDist x (frontier W) ∧ ball x (infDist x (frontier W)) ⊆ W := by
  obtain ⟨q,hq,l⟩ := exists_mem_frontier_infDist_compl_eq_dist hx p
  have e : infDist x (frontier W) = infDist x Wᶜ := by
    apply le_antisymm
    · rw [l]; exact infDist_le_dist_of_mem hq
    · exact infDist_le_infDist_of_subset (fun y hy hy' => hy.2 (show y ∈ interior W by rwa [o.interior_eq])) ⟨q,hq⟩
  rw [e]
  exact ⟨(o.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr p)).mp
    (notMem_compl_iff.mpr hx),ball_infDist_compl_subset⟩

private lemma distance_from_deformation (d : Chapter00.p006_l08 U) (p : U ≠ univ)
    (move : deformation U) :
    p084_l03 (euclideanDomain U)
      (fun x => ↑(-Real.log (infDist x (frontier (euclideanDomain U))))) := by
  let W := euclideanDomain U
  let ρ (x : H n) := infDist x (frontier W)
  have o := (transfer d).1
  have proper := transfer_proper p
  have ct : ContinuousOn (fun x => -Real.log (ρ x)) W :=
    ((continuous_infDist_pt _).continuousOn.log
      (fun _ hx => (collar o proper hx).1.ne')).neg
  have usc := (continuous_coe_real_ereal.comp_continuousOn ct).upperSemicontinuousOn
  refine ⟨fun _ _ => EReal.coe_ne_top _,usc,fun a b => p082_l21
    (fun _ _ => EReal.coe_ne_top _)
    (usc.comp (line_diff a b).continuous.continuousOn (fun _ hz => hz)) ?_⟩
  intro c r hr s V ov sub g hg edge z hz
  let L := line a b
  obtain ⟨δ,hd,fit⟩ := (isCompact_closedBall c r).exists_thickening_subset_open ov sub
  rw [thickening_closedBall hd hr.le] at fit
  obtain ⟨F,dF,e⟩ := (hg.mono fit).exists_analyticOnNhd_ball_re_eq
  have ext : closedBall c r ⊆ ball c (δ+r) := closedBall_subset_ball (lt_add_of_pos_left _ hd)
  have near : L z ∈ euclideanDomain U := s (ball_subset_closedBall hz)
  apply EReal.coe_le_coe
  change -Real.log (ρ (L z)) ≤ g z
  rw [neg_le,Real.le_log_iff_exp_le (collar o proper near).1]
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist near proper
  apply (le_infDist ⟨q,hq⟩).mpr
  intro y hy
  by_contra! bad
  -- Fix one displacement at the point of comparison, not a direction
  -- depending on each boundary parameter.
  let v := Complex.exp (F z) • (y - L z)
  have nv : ‖v‖ < 1 := by
    rw [show v = Complex.exp (F z) • (y - L z) by rfl,norm_smul,Complex.norm_exp,
      show (F z).re = g z from e (ext (ball_subset_closedBall hz)),← dist_eq_norm,dist_comm]
    exact (mul_lt_mul_of_pos_left bad (Real.exp_pos _)).trans_eq
      (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  let A (w : ℂ) := c + (r:ℂ)*w
  have distA (w) : dist (A w) c = r * ‖w‖ := by
    simp [A,dist_eq_norm,norm_mul,abs_of_pos hr]
  have closed : MapsTo A (closure D) (closedBall c r) := by
    intro w hw
    rw [mem_closedBall,distA]
    exact mul_le_of_le_one_right hr.le (by
      simpa using (show w ∈ closedBall 0 1 from closure_ball_subset_closedBall hw))
  let P (t : ℝ) (w : ℂ) := (euclid n).symm
    (L (A w) + (t : ℂ) • Complex.exp (-F (A w)) • v)
  have reg (w) (hw : w ∈ closure D) : DifferentiableAt ℂ (F ∘ A) w :=
    (dF _ (ext (closed hw))).differentiableAt.comp w (by unfold A; fun_prop)
  have cp (t) (w) (hw : w ∈ closure D) : ContinuousAt (Function.uncurry P) (t,w) := by
    have k : ContinuousAt (fun z : ℝ × ℂ => F (A z.2)) (t,w) :=
      (reg w hw).continuousAt.comp (x := (t,w)) (g := F ∘ A) (f := Prod.snd) continuousAt_snd
    unfold Function.uncurry P L line
    have ca : Continuous A := by unfold A; fun_prop
    apply (euclid n).symm.continuous.continuousAt.comp (x := (t,w))
      (f := fun z : ℝ × ℂ => a + A z.2 • b + (z.1:ℂ) • Complex.exp (-F (A z.2)) • v)
    exact (continuousAt_const.add ((ca.comp continuous_snd).continuousAt.smul continuousAt_const)).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.smul (k.neg.cexp.smul continuousAt_const))
  have dp (t) : DifferentiableOn ℂ (P t) D := by
    intro w hw
    have k : DifferentiableAt ℂ (fun z => F (A z)) w := reg w (subset_closure hw)
    have da : Differentiable ℂ A := by unfold A; fun_prop
    apply DifferentiableAt.differentiableWithinAt
    unfold P L line
    apply (euclid n).symm.differentiableAt.comp w (f := fun w => a + A w • b + (t:ℂ) • Complex.exp (-F (A w)) • v)
    exact (differentiableAt_const _ |>.add ((da w).smul_const b)).add ((differentiableAt_const (t:ℂ)).smul (k.neg.cexp.smul_const v))
  have init : MapsTo (P 0) (closure D) U := by
    intro w hw
    simpa [P] using (show (euclid n).symm (L (A w)) ∈ U from s (closed hw))
  have rim (t) (ht : t ∈ J) : MapsTo (P t) (frontier D) U := by
    intro w hw
    have bnd : A w ∈ sphere c r := by
      rw [mem_sphere,distA,show ‖w‖ = 1 by rwa [Chapter00.p009_l21.2] at hw,mul_one]
    have u := s (sphere_subset_closedBall bnd)
    have l : Real.exp (-g (A w)) ≤ ρ (L (A w)) :=
      (Real.le_log_iff_exp_le (collar o proper u).1).mp
        (neg_le.mp (EReal.coe_le_coe_iff.mp (edge _ bnd)))
    change L (A w) + (t : ℂ) • Complex.exp (-F (A w)) • v ∈ W
    apply (collar o proper u).2
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Complex.norm_exp,
      Complex.neg_re,show (F (A w)).re = g (A w) from e (ext (sphere_subset_closedBall bnd)),Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans_lt
      ((mul_lt_of_lt_one_right (Real.exp_pos _) nv).trans_le l)
  let w := (z-c)/(r:ℂ)
  have az : A w = z := by
    dsimp only [A,w]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
    abel
  have wd : w ∈ D := mem_ball_zero_iff.mpr (by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr,← dist_eq_norm]
    exact hz)
  have key := move P cp dp init rim 1 (right_mem_Icc.mpr zero_le_one) (subset_closure wd)
  have endpt : P 1 w = (euclid n).symm y := by
    simp [P,az,v,← mul_smul,← Complex.exp_add,add_comm]
  rw [endpt] at key
  exact hy.2 (by rw [o.interior_eq]; exact key)

theorem theorem_2_5_6_iv_i (d : Chapter00.p006_l08 U) (p : U ≠ univ) (h : discProperty U) :
    p084_l03 (euclideanDomain U)
      (fun x => ↑(-Real.log (infDist x (frontier (euclideanDomain U))))) :=
  distance_from_deformation d p (p093_l27 d.1 h)
abbrev DiscPropertyControlsDistance := @theorem_2_5_6_iv_i

theorem theorem_2_5_6 (d : Chapter00.p006_l08 U) (p : U ≠ univ) :
    (p084_l03 (euclideanDomain U)
      (fun x => ↑(-Real.log (infDist x (frontier (euclideanDomain U))))) ↔ p092_l09 U) ∧
    (p092_l09 U ↔ p090_l22 U {f | p084_l03 U f}) ∧
    (p090_l22 U {f | p084_l03 U f} ↔ discProperty U) := by
  have a := fun h => back d (theorem_2_5_6_i_ii (transfer d) (transfer_proper p) h)
  have b := @theorem_2_5_6_ii_iii _ _ _ U
  have c := @theorem_2_5_6_iii_iv n U
  have e := theorem_2_5_6_iv_i d p
  exact ⟨⟨a,fun h => e (c (b h))⟩,⟨b,fun h => a (e (c h))⟩,⟨c,fun h => b (a (e h))⟩⟩
abbrev HartogsEquivalences := @theorem_2_5_6

theorem exercise_2_5_9 {A : ℕ → Set (Space n)} (m : Monotone A)
    (h : ∀ i, p092_l09 (A i)) : p092_l09 (⋃ i, A i) := by
  have d : Chapter00.p006_l08 (⋃ i, A i) := by
    refine ⟨isOpen_iUnion fun i => (h i).1.1,IsConnected.iUnion_of_chain
      (fun i => (h i).1.2) (fun i => ?_)⟩
    obtain ⟨x,hx⟩ := (h i).1.2.nonempty
    exact ⟨x,hx,m (Nat.le_succ i) hx⟩
  by_cases p : (⋃ i, A i) = univ
  · apply back d
    rw [p,euclideanDomain,preimage_univ]; exact example_2_5_5.1
  apply back d
  apply theorem_2_5_6_i_ii (transfer d) (transfer_proper p)
  apply distance_from_deformation d p
  intro P c k init rim t ht z hz
  let K := P 0 '' closure D ∪ Function.uncurry P '' (J ×ˢ frontier D)
  have compact : IsCompact K :=
    (isBounded_ball.isCompact_closure.image_of_continuousOn
      (show ContinuousOn (P 0) (closure D) from fun w hw =>
        ((c 0 w hw).comp (x := w) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    ).union ((isCompact_Icc.prod rim_compact).image_of_continuousOn fun q hq =>
      (c _ _ (frontier_subset_closure hq.2)).continuousWithinAt)
  have sub : K ⊆ ⋃ i, A i := union_subset (image_subset_iff.mpr init)
    (image_subset_iff.mpr fun _ j => rim _ j.1 j.2)
  obtain ⟨i,si⟩ := compact.elim_directed_cover A (fun j => (h j).1.1) sub m.directed_le
  exact mem_iUnion.mpr ⟨i,p093_l27 (h i).1.1
    (theorem_2_5_2 (theorem_2_5_6_ii_iii (h i))) P c k
      (fun _ hw => si (.inl (mem_image_of_mem _ hw)))
      (fun s hs w hw => si (.inr ⟨(s,w),⟨hs,hw⟩,rfl⟩)) t ht hz⟩
abbrev NestedHartogsUnion := @exercise_2_5_9

theorem exercise_2_5_10 :
    ¬ p092_l09 {x : Space 2 | (x 0).im ≠ 0 ∨ (x 1).im ≠ 0} := by
  intro h
  let P (t : ℝ) (z : ℂ) : Space 2 := ![z,Complex.I * (z^2 + (1-t))]
  have c : Continuous (Function.uncurry P) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [Function.uncurry,P] <;> fun_prop
  have d (t) : DifferentiableOn ℂ (P t) D := by
    apply differentiableOn_pi.mpr; intro i; fin_cases i <;> simp [P] <;> fun_prop
  have move := p093_l27 h.1.1 (theorem_2_5_2 (theorem_2_5_6_ii_iii h)) P
    (fun _ _ _ => c.continuousAt) d
  have init : MapsTo (P 0) (closure D) {x | (x 0).im ≠ 0 ∨ (x 1).im ≠ 0} := by
    intro z _
    by_cases e : z.im = 0
    · right; simp [P,pow_two,e]; nlinarith [sq_nonneg z.re]
    · exact .inl e
  have rim (t) (ht : t ∈ J) :
      MapsTo (P t) (frontier D) {x | (x 0).im ≠ 0 ∨ (x 1).im ≠ 0} := by
    intro z hz
    by_cases e : z.im = 0
    · have p : z.re ≠ 0 := fun zero => by
        have q : z = 0 := Complex.ext zero e
        simp [q,Chapter00.p009_l21.2] at hz
      right
      simp [P,pow_two,e]
      nlinarith [sq_pos_of_ne_zero p,ht.2]
    · exact .inl e
  have bad := move init rim 1 (right_mem_Icc.mpr zero_le_one) (subset_closure (mem_ball_self one_pos))
  simp [P] at bad
abbrev RealPlaneComplementNotHartogs := exercise_2_5_10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

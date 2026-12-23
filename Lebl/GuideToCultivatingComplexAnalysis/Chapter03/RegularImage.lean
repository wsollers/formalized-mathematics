import Mathlib.Topology.UnitInterval
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Smoothing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Filter Function
open scoped Topology
variable {a b c : ℝ} {γ v : ℝ → ℂ}

/-- The old time is carried to the new time by an increasing homeomorphism.
Keeping the endpoints fixed allows independent changes on adjacent pieces. -/
def AdmitsRegularClock (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ (u : ℝ → ℝ) (α : ℝ → ℂ), ContinuousOn u (Icc a b) ∧ StrictMonoOn u (Icc a b) ∧
    u a = a ∧ u b = b ∧ RegularPath α a b ∧ EqOn (α ∘ u) γ (Icc a b)

private lemma AdmitsRegularClock.join (p : AdmitsRegularClock γ a b)
    (q : AdmitsRegularClock γ b c) : AdmitsRegularClock γ a c := by
  obtain ⟨u,α,cu,mu,ua,ub,pa,hα⟩ := p
  obtain ⟨w,β,cw,mw,wb,wc,pb,hβ⟩ := q
  let r := fun t => if t ≤ b then u t else w t
  let δ := fun t => if t ≤ b then α t else β t
  have le₁ := pa.lt.le
  have le₂ := pb.lt.le
  have seam : α b = β b := by
    simpa [comp_apply, ub, wb] using
      (hα (right_mem_Icc.mpr le₁)).trans (hβ (left_mem_Icc.mpr le₂)).symm
  have ru : EqOn r u (Icc a b) := fun _ ht => if_pos ht.2
  have rw' : EqOn r w (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; simp [r, ub, wb]
    exact if_neg h.not_ge
  have left : EqOn δ α (Icc a b) := fun _ ht => if_pos ht.2
  have right : EqOn δ β (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; simp [δ, seam]
    exact if_neg h.not_ge
  have mr : StrictMonoOn r (Icc a b) :=
    fun _ hs _ ht h => by rw [ru hs, ru ht]; exact mu hs ht h
  have ms : StrictMonoOn r (Icc b c) :=
    fun _ hs _ ht h => by rw [rw' hs, rw' ht]; exact mw hs ht h
  refine ⟨r,δ,?_,?_,(ru (left_mem_Icc.mpr le₁)).trans ua,
    (rw' (right_mem_Icc.mpr le₂)).trans wc,
    (pa.congr left.symm).join (pb.congr right.symm),?_⟩
  · rw [← Icc_union_Icc_eq_Icc le₁ le₂]
    exact (cu.congr ru).union_of_isClosed (cw.congr rw') isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc le₁ le₂]
    exact mr.union ms (isGreatest_Icc le₁) (isLeast_Icc le₂)
  intro t ht
  rcases le_total t b with h|h
  · have mem : t ∈ Icc a b := ⟨ht.1,h⟩
    have img := mem_image_of_mem u mem
    rw [cu.image_Icc_of_monotoneOn le₁ mu.monotoneOn, ua, ub] at img
    rw [comp_apply, ru mem, left img]; exact hα mem
  have mem : t ∈ Icc b c := ⟨h,ht.2⟩
  have img := mem_image_of_mem w mem
  rw [cw.image_Icc_of_monotoneOn le₂ mw.monotoneOn, wb, wc] at img
  rw [comp_apply, rw' mem, right img]; exact hβ mem

private lemma changeClock {u : ℝ → ℝ} {speed : ℝ → ℝ}
    (lt : a < b) (cu : ContinuousOn u (Icc a b)) (ua : u a = a) (ub : u b = b)
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (speed t) t)
    (pos : ∀ t ∈ Ioo a b, 0 < speed t)
    (path : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (nz : ∀ t ∈ Icc a b, v t ≠ 0)
    (D : ∀ t ∈ Ioo a b, HasDerivAt γ (speed t • v t) t) :
    AdmitsRegularClock γ a b := by
  have mono : StrictMonoOn u (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cu
    rw [interior_Icc]
    intro t ht
    rw [(du t ht).deriv]; exact pos t ht
  have onto := cu.image_Icc_of_monotoneOn lt.le mono.monotoneOn
  rw [ua,ub] at onto
  let r := invFunOn u (Icc a b)
  have map : MapsTo r (Icc a b) (Icc a b) := fun _ ht => invFunOn_mem (onto.symm ▸ ht : _ ∈ u '' Icc a b)
  have inv : RightInvOn r u (Icc a b) := SurjOn.rightInvOn_invFunOn onto.ge
  have back : LeftInvOn r u (Icc a b) := mono.injOn.leftInvOn_invFunOn
  have cr : ContinuousOn r (Icc a b) := by
    rw [continuousOn_iff_isClosed]
    intro K hk
    refine ⟨u '' (Icc a b ∩ K), ((isCompact_Icc.inter_right hk).image_of_continuousOn
      (cu.mono inter_subset_left)).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨hk',ht⟩
      exact ⟨⟨r t, ⟨map ht,hk'⟩,inv ht⟩,ht⟩
    rintro ⟨⟨s,⟨hs,hs'⟩,rfl⟩,ht⟩
    exact ⟨show r (u s) ∈ K by rwa [back hs],ht⟩
  refine ⟨u,γ ∘ r,cu,mono,ua,ub,.arc lt (v ∘ r) (path.comp cr map) (cv.comp cr map)
    ?_ (fun _ t ht => nz _ (map ht)),fun t ht => by simp [back ht]⟩
  intro t ht
  have inside := map (Ioo_subset_Icc_self ht)
  have inner : r t ∈ Ioo a b := by
    refine ⟨inside.1.lt_of_ne ?_,inside.2.lt_of_ne ?_⟩
    · intro h; exact ht.1.ne (ua.symm.trans ((congrArg u h).trans (inv (Ioo_subset_Icc_self ht))))
    intro h; exact ht.2.ne ((inv (Ioo_subset_Icc_self ht)).symm.trans ((congrArg u h).trans ub))
  have neighborhood := Icc_mem_nhds ht.1 ht.2
  have dr := HasDerivAt.of_local_left_inverse (cr.continuousAt neighborhood)
    (du _ inner) (pos _ inner).ne' ((eventually_mem_set.mpr neighborhood).mono fun _ h => inv h)
  have composed := (D _ inner).scomp t dr
  rw [inv_smul_smul₀ (pos _ inner).ne'] at composed
  exact composed

-- When the velocity has a factor (t - x)^n, integrate just this factor.
-- Normalize the primitive to fix both endpoints, choosing its sign on each side.
private lemma powerClock (lt : a < b) (x : ℝ) (n : ℕ) (side : b ≤ x ∨ x ≤ a)
    (path : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (nz : ∀ t ∈ Icc a b, v t ≠ 0)
    (D : ∀ t ∈ Ioo a b, HasDerivAt γ ((t - x)^n • v t) t) :
    AdmitsRegularClock γ a b := by
  obtain ⟨s,ns,pos⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ t ∈ Ioo a b, 0 < s * (t - x)^n := by
    rcases side with l|r
    · refine ⟨(-1)^n,pow_ne_zero _ (by norm_num),fun t ht => ?_⟩
      rw [← mul_pow, neg_one_mul, neg_sub]
      exact pow_pos (sub_pos.mpr (ht.2.trans_le l)) _
    refine ⟨1,one_ne_zero,fun t ht => ?_⟩
    rw [one_mul]
    exact pow_pos (sub_pos.mpr (r.trans_lt ht.1)) _
  let F := fun t : ℝ => s * (t - x)^(n+1)
  have dF (t : ℝ) : HasDerivAt F (((n:ℝ)+1) * (s * (t - x)^n)) t := by
    convert ((((hasDerivAt_id' t).sub_const x).pow (n+1)).const_mul s) using 1 <;> first | rfl | (push_cast; ring)
  have cF : ContinuousOn F (Icc a b) := fun t _ => (dF t).continuousAt.continuousWithinAt
  have inc : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cF
    rw [interior_Icc]
    intro t ht; rw [(dF t).deriv]; exact mul_pos (by positivity) (pos t ht)
  have diff := sub_pos.mpr (inc (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt)
  let m := (b - a) / (F b - F a)
  have mp : 0 < m := div_pos (sub_pos.mpr lt) diff
  let k := m * ((n:ℝ)+1) * s
  have nk : k ≠ 0 := mul_ne_zero (by positivity) ns
  let u := fun t => a + m * (F t - F a)
  refine changeClock (v := fun t => k⁻¹ • v t) (speed := fun t => k * (t-x)^n)
    (u := u) lt (continuousOn_const.add (continuousOn_const.mul (cF.sub continuousOn_const)))
    (by simp [u]) (by simp [u, m, div_mul_cancel₀ _ diff.ne']) ?_ ?_ path
    ((continuousOn_const (c := k⁻¹)).smul cv) (fun t ht => smul_ne_zero (inv_ne_zero nk) (nz t ht)) ?_
  · intro t _
    convert (((dF t).sub_const (F a)).const_mul m).const_add a using 1 <;> first | rfl | (unfold k; ring)
  · intro t ht
    unfold k
    rw [mul_assoc]; exact mul_pos (by positivity) (pos t ht)
  intro t ht
  rw [smul_smul, mul_comm k, mul_assoc, mul_inv_cancel₀ nk, mul_one]
  exact D t ht

private lemma subdivideClock (lt : a < b)
    (nearby : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝 x, ∀ y z : ℝ, a ≤ y → y < z → z ≤ b →
      Icc y z ⊆ U → AdmitsRegularClock γ y z) : AdmitsRegularClock γ a b := by
  choose U memU small using fun x : Icc a b => nearby x x.property
  let cover := fun x => (Subtype.val : Icc a b → ℝ) ⁻¹' interior (U x)
  have covers : univ ⊆ ⋃ x, cover x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (memU x)⟩
  obtain ⟨t,start,mono,⟨m,stop⟩,refines⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc lt.le
      (fun x => isOpen_interior.preimage continuous_subtype_val) covers
  have step (n : ℕ) : a < (t n).val → AdmitsRegularClock γ a (t n).val := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      intro larger
      rcases (show (t n).val ≤ (t (n+1)).val from mono n.le_succ).eq_or_lt with e|h
      · rw [← e] at larger ⊢; exact ih larger
      obtain ⟨x,hx⟩ := refines n
      have thisPiece := small x _ _ (t n).property.1 h (t (n+1)).property.2 (by
        intro y hy
        have hy' := Icc_subset_Icc (t n).property.1 (t (n+1)).property.2 hy
        exact interior_subset (hx (show (⟨y,hy'⟩ : Icc a b) ∈ Icc (t n) (t (n+1)) from hy)))
      rcases (t n).property.1.eq_or_lt with e|e
      · rwa [← e] at thisPiece
      exact (ih e).join thisPiece
  simpa [stop m le_rfl] using step m (by rwa [stop m le_rfl])

-- Fill the divided difference with the one-sided derivative at a corner.
private lemma dividedDifference (path : ContinuousOn γ (Icc a b))
    {x : ℝ} {w : ℂ} (D : HasDerivWithinAt γ w (Icc a b) x) :
    ContinuousOn (update (slope γ x) x w) (Icc a b) := by
  intro y hy
  by_cases eq : y = x
  · subst y
    exact continuousWithinAt_update_same.mpr (hasDerivWithinAt_iff_tendsto_slope.mp D)
  rw [continuousWithinAt_update_of_ne eq]
  simp only [funext (slope_def_module γ x)]
  exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀
    (sub_ne_zero.mpr eq)).smul ((path y hy).sub continuousWithinAt_const)

private lemma regularImageArc {g : ℂ → ℂ} (lt : a < b)
    (path : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (nz : ∀ t ∈ Icc a b, v t ≠ 0)
    (analytic : ∀ t ∈ Icc a b, AnalyticAt ℂ g (γ t))
    (nonflat : ∀ t ∈ Icc a b, ¬ ∀ᶠ z in 𝓝 (γ t), deriv g z = 0) :
    AdmitsRegularClock (g ∘ γ) a b := by
  have imagePath : ContinuousOn (g ∘ γ) (Icc a b) :=
    fun t ht => (analytic t ht).continuousAt.comp_continuousWithinAt (path t ht)
  apply subdivideClock lt
  intro x hx
  obtain ⟨n,h,ah,nh,factor⟩ :=
    (analytic x hx).deriv.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (nonflat x hx)
  let q := update (slope γ x) x (v x)
  have cq : ContinuousOn q (Icc a b) :=
    dividedDifference path (p052_l25 lt path cv D x hx)
  have nq : q x ≠ 0 := by simpa [q] using nz x hx
  have nearby : ∀ᶠ t in 𝓝[Icc a b] x, q t ≠ 0 ∧ AnalyticAt ℂ h (γ t) ∧
      h (γ t) ≠ 0 ∧ deriv g (γ t) = (γ t - γ x)^n * h (γ t) := by
    have cp : Tendsto γ (𝓝[Icc a b] x) (𝓝 (γ x)) := path x hx
    have cs : Tendsto q (𝓝[Icc a b] x) (𝓝 (q x)) := cq x hx
    exact (cs.eventually_ne nq).and (cp.eventually (ah.eventually_analyticAt.and
      ((ah.continuousAt.eventually_ne nh).and factor)))
  obtain ⟨U,nu,inside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nearby
  refine ⟨U,nu,?_⟩
  intro y z ay yz zb sub
  let w := fun t => q t ^ n * h (γ t) * v t
  have range := Icc_subset_Icc ay zb
  have facts (t) (ht : t ∈ Icc y z) : q t ≠ 0 ∧ AnalyticAt ℂ h (γ t) ∧
      h (γ t) ≠ 0 ∧ deriv g (γ t) = (γ t - γ x)^n * h (γ t) :=
    inside ⟨sub ht, range ht⟩
  have ch : ContinuousOn (h ∘ γ) (Icc y z) :=
    fun t ht => (facts t ht).2.1.continuousAt.comp_continuousWithinAt ((path.mono range) t ht)
  have cw : ContinuousOn w (Icc y z) :=
    (((cq.mono range).pow n).mul ch).mul (cv.mono range)
  have nw (t) (ht : t ∈ Icc y z) : w t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (facts t ht).1) (facts t ht).2.2.1)
      (nz t (range ht))
  have derivative (t) (ht : t ∈ Ioo y z) : HasDerivAt (g ∘ γ) ((t-x)^n • w t) t := by
    have mem := Ioo_subset_Icc_self ht
    have diff : γ t - γ x = (t-x) • q t := by
      by_cases same : t = x
      · simp [same]
      simp only [q,update_of_ne same,sub_smul_slope,vsub_eq_sub]
    have chain := (analytic t (range mem)).differentiableAt.hasDerivAt.scomp t
      (D t (Ioo_subset_Ioo ay zb ht))
    rw [(facts t mem).2.2.2,diff, Complex.real_smul,smul_eq_mul] at chain
    rw [Complex.real_smul,Complex.ofReal_pow]
    convert chain using 1 <;> first | rfl | (unfold w; ring)
  have piece (s t : ℝ) (ys : y ≤ s) (st : s < t) (tz : t ≤ z)
      (side : t ≤ x ∨ x ≤ s) : AdmitsRegularClock (g ∘ γ) s t :=
    powerClock st x n side (imagePath.mono ((Icc_subset_Icc ys tz).trans range))
      (cw.mono (Icc_subset_Icc ys tz)) (fun u hu => nw u (Icc_subset_Icc ys tz hu))
      (fun u hu => derivative u (Ioo_subset_Ioo ys tz hu))
  rcases le_or_gt z x with zx|xz
  · exact piece y z le_rfl yz le_rfl (.inl zx)
  rcases le_or_gt x y with xy|yx
  · exact piece y z le_rfl yz le_rfl (.inr xy)
  exact (piece y x le_rfl yx xz.le (.inl le_rfl)).join
    (piece x z yx.le xz le_rfl (.inr le_rfl))

/-- Supplied proof of the footnote to Proposition 3.1.7. A critical point
of order n absorbs n powers of the old time in the change of parameter. -/
theorem p057_l112 {g : ℂ → ℂ} {V : Set ℂ} (path : RegularPath γ a b)
    (openV : IsOpen V) (maps : MapsTo γ (Icc a b) V)
    (holomorphic : Chapter02.Holomorphic g V)
    (nonconstant : ¬ ∃ z, ∀ t ∈ Icc a b, g (γ t) = z) :
    ∃ (α : ℝ → ℂ) (u : ℝ → ℝ), RegularPath α a b ∧
      Change α (g ∘ γ) a b a b u ∧ StrictMonoOn u (Icc a b) := by
  suffices result : AdmitsRegularClock (g ∘ γ) a b by
    obtain ⟨u,α,continuous,inc,start,finish,regular,same⟩ := result
    have onto := continuous.image_Icc_of_monotoneOn path.lt.le inc.monotoneOn
    rw [start,finish] at onto
    exact ⟨α,u,regular,⟨continuous,onto,same,.inl inc⟩,inc⟩
  have diff := (Chapter02.p027_l15 openV).mp holomorphic
  have analytic := diff.analyticOnNhd openV
  have onPath : ∀ t ∈ Icc a b, AnalyticAt ℂ g (γ t) := fun _ ht => analytic _ (maps ht)
  -- Constancy on any germ would propagate along the entire connected trace.
  have nonflat : ∀ t ∈ Icc a b, ¬ ∀ᶠ z in 𝓝 (γ t), deriv g z = 0 := by
    intro t ht vanishes
    obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (openV.mem_nhds (maps ht)) vanishes)
    have sub : Metric.ball (γ t) r ⊆ V := fun _ hz => (ball hz).1
    obtain ⟨z,constant⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected (diff.mono sub) (fun _ hz => (ball hz).2)
    have equal : g =ᶠ[𝓝 (γ t)] fun _ => z :=
      (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hr)).mono constant
    have trace := isPreconnected_Icc.image γ (p052_l28 path)
    have agree := (analytic.mono maps.image_subset).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const trace (mem_image_of_mem γ ht) equal
    exact nonconstant ⟨z,fun _ hx => agree (mem_image_of_mem γ hx)⟩
  clear nonconstant maps
  unfold RegularPath definition_3_1_1 at path
  induction path with
  | arc lt v c cv D nz => exact regularImageArc lt c cv D (nz rfl) onPath nonflat
  | @join a b c p q l r =>
    have left := Icc_subset_Icc (le_refl a) q.lt.le
    have right := Icc_subset_Icc p.lt.le (le_refl c)
    exact (l (fun _ ht => onPath _ (left ht)) (fun _ ht => nonflat _ (left ht))).join
      (r (fun _ ht => onPath _ (right ht)) (fun _ ht => nonflat _ (right ht)))

abbrev RegularHolomorphicImage := @p057_l112

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

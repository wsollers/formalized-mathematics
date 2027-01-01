import Kinsey.TopologyOfSurfaces.Chapter10.PlaneLogs
import Kinsey.TopologyOfSurfaces.Chapter10.Separation

/-!
The Jordan curve theorem for every embedded circle. The book proves only the
polygonal case; here two arcs of the curve give two logarithms of one quotient,
which would glue if the complement were connected, and two bounded components
would give independent functions on a circle.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Bornology Complex Topology PlaneLogs
noncomputable section

/-- Two arcs which meet only at their two ends separate the plane. -/
theorem two_arcs (α β : C(unitInterval,ℂ)) (h0 : β 0 = α 0) (h1 : β 1 = α 1)
    (ne : α 0 ≠ α 1) (meet : range α ∩ range β ⊆ {α 0,α 1}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro pre
  let J := range α ∪ range β
  have cA := isCompact_range α.continuous
  have cB := isCompact_range β.continuous
  obtain ⟨x,hx⟩ : (Jᶜ).Nonempty := nonempty_compl.mpr (cA.union cB).ne_univ
  have sA {z} (h : z ∈ Jᶜ) : z ∈ (range α)ᶜ := fun k => h (.inl k)
  have sB {z} (h : z ∈ Jᶜ) : z ∈ (range β)ᶜ := fun k => h (.inr k)
  obtain ⟨L,hL⟩ := logged_path α Subset.rfl
  obtain ⟨M,hM⟩ := logged_path β Subset.rfl
  rw [h0,h1] at hM
  let c := L ⟨x,sA hx⟩ - M ⟨x,sB hx⟩
  have hc : exp c = 1 := by
    change exp (_ - _) = 1
    rw [exp_sub,hL,hM]
    exact div_self (by rw [← hL ⟨x,sA hx⟩]; exact exp_ne_zero _)
  letI : PreconnectedSpace ↥(Jᶜ) := isPreconnected_iff_preconnectedSpace.mp pre
  have agree (z : ↥(Jᶜ)) : L ⟨z,sA z.property⟩ = M ⟨z,sB z.property⟩ + c := by
    have h := Complex.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun z : ↥(Jᶜ) => L ⟨z,sA z.property⟩)
      (g₂ := fun z : ↥(Jᶜ) => M ⟨z,sB z.property⟩ + c)
      (L.continuous.comp (continuous_subtype_val.subtype_mk _))
      ((M.continuous.comp (continuous_subtype_val.subtype_mk _)).add continuous_const) ?_ ⟨x,hx⟩
      (by simp [c])
    · exact congrFun h z
    · funext w
      apply Subtype.ext
      change exp (L ⟨w,sA w.property⟩) = exp (M ⟨w,sB w.property⟩ + c)
      rw [exp_add,hc,mul_one,hL,hM]
  let F (z : ℂ) : ℂ := if h : z ∈ (range α)ᶜ then L ⟨z,h⟩ else
    if k : z ∈ (range β)ᶜ then M ⟨z,k⟩ + c else 0
  have onA (z : ↥((range α)ᶜ)) : F z = L z := dif_pos z.property
  have onB (z : ↥((range β)ᶜ)) : F z = M z + c := by
    by_cases h : z.val ∈ (range α)ᶜ
    · exact (dif_pos h).trans (agree ⟨z,fun k => k.elim h z.property⟩)
    · exact (dif_neg h).trans (dif_pos z.property)
  have cF {z : ℂ} (hz : z ∉ ({α 0,α 1} : Set ℂ)) :
      ContinuousAt F z ∧ exp (F z) = (z-α 0)/(z-α 1) := by
    by_cases h : z ∈ (range α)ᶜ
    · have k : ContinuousOn F (range α)ᶜ := continuousOn_iff_continuous_restrict.mpr
        (L.continuous.congr fun z => (onA z).symm)
      exact ⟨k.continuousAt (cA.isClosed.isOpen_compl.mem_nhds h),by rw [onA ⟨z,h⟩,hL]⟩
    · have hB : z ∈ (range β)ᶜ := fun k => hz (meet ⟨not_notMem.mp h,k⟩)
      have k : ContinuousOn F (range β)ᶜ := continuousOn_iff_continuous_restrict.mpr
        ((M.continuous.add continuous_const).congr fun z => (onB z).symm)
      exact ⟨k.continuousAt (cB.isClosed.isOpen_compl.mem_nhds hB),
        by rw [onB ⟨z,hB⟩,exp_add,hc,mul_one,hM]⟩
  let r := ‖α 0 - α 1‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have far (z : ℂ) (hz : ‖z‖ ≤ 1) : α 0 + r*z - α 1 ≠ 0 := by
    intro h
    have e : α 0 - α 1 = -(r*z) := by linear_combination h
    have e' := congrArg norm e
    rw [norm_neg,norm_mul,norm_real,Real.norm_of_nonneg hr.le] at e'
    have : r*‖z‖ ≤ r := mul_le_of_le_one_right hr.le hz
    have : ‖α 0 - α 1‖ = 2*r := by unfold r; ring
    linarith
  have near (u : Circle) : ring (α 0) r u - α 0 ≠ 0 := by
    change α 0 + r*(u:ℂ) - α 0 ≠ 0
    rw [add_sub_cancel_left]
    exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero u)
  have off (u : Circle) : ring (α 0) r u ∉ ({α 0,α 1} : Set ℂ) := by
    rintro (h|h)
    · exact near u (sub_eq_zero.mpr h)
    · exact far u u.norm_coe.le (sub_eq_zero.mpr h)
  have l1 : Logged fun u : Circle => (ring (α 0) r u - α 0)/(ring (α 0) r u - α 1) :=
    ⟨⟨fun u => F (ring (α 0) r u),continuous_iff_continuousAt.mpr fun u =>
      (cF (off u)).1.comp (f := ring (α 0) r) (ring (α 0) r).continuous.continuousAt⟩,
      fun u => (cF (off u)).2⟩
  have l2 : Logged fun u : Circle => ring (α 0) r u - α 1 := by
    obtain ⟨N,hN⟩ := Chapter01.disk_log (fun z => α 0 + r*z.val - α 1) (by fun_prop)
      fun z => far _ (mem_closedBall_zero_iff.mp z.property)
    exact ⟨N.comp ⟨Chapter01.rim,Chapter01.rim_continuous⟩,fun u => hN _⟩
  have l3 := (l1.mul l2).congr (g := fun u => (ring (α 0) r u - α 0)^(1:ℤ)) fun u => by
    rw [zpow_one]
    exact div_mul_cancel₀ _ (far u u.norm_coe.le)
  exact one_ne_zero (ring_power hr l3)

/-- An embedded circle separates the plane. -/
theorem circle_separates {h : Circle → ℂ} (hc : Continuous h) (hi : Function.Injective h) :
    ¬ IsPreconnected (range h)ᶜ := by
  let α : C(unitInterval,ℂ) := ⟨fun t => h (Circle.exp (Real.pi*t.val)),by fun_prop⟩
  let β : C(unitInterval,ℂ) := ⟨fun t => h (Circle.exp (-(Real.pi*t.val))),by fun_prop⟩
  have one : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
    rw [Circle.exp_eq_exp]
    exact ⟨-1,by push_cast; ring⟩
  have all : range α ∪ range β = range h := by
    apply Subset.antisymm
    · rintro _ (⟨t,rfl⟩|⟨t,rfl⟩) <;> exact ⟨_,rfl⟩
    · rintro _ ⟨u,rfl⟩
      have hu : Circle.exp (arg u) = u := Circle.exp_arg u
      rcases le_total 0 (arg u) with k|k
      · refine .inl ⟨⟨arg u/Real.pi,by positivity,
          (div_le_one Real.pi_pos).mpr (arg_le_pi u)⟩,?_⟩
        change h (Circle.exp (Real.pi*(arg u/Real.pi))) = h u
        rw [mul_div_cancel₀ _ Real.pi_ne_zero,hu]
      · refine .inr ⟨⟨-arg u/Real.pi,div_nonneg (neg_nonneg.mpr k) Real.pi_pos.le,
          (div_le_one Real.pi_pos).mpr (by linarith [neg_pi_lt_arg (u:ℂ)])⟩,?_⟩
        change h (Circle.exp (-(Real.pi*(-arg u/Real.pi)))) = h u
        rw [mul_div_cancel₀ _ Real.pi_ne_zero,neg_neg,hu]
  rw [← all]
  apply two_arcs α β
  · simp [α,β]
  · simpa [α,β] using congrArg h one
  · intro e
    have e' := congrArg (fun z : Circle => (z:ℂ)) (hi e)
    simp at e'
    norm_num at e'
  · rintro _ ⟨⟨s,rfl⟩,⟨t,e⟩⟩
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (hi e)
    have e : -t.val = s.val + 2*m := by
      have := Real.pi_pos
      apply mul_left_cancel₀ this.ne'
      linear_combination hm
    have s0 := s.property.1
    have s1 := s.property.2
    have t0 := t.property.1
    have t1 := t.property.2
    have lo : -2 < (m:ℝ) ∧ (m:ℝ) ≤ 0 := ⟨by linarith,by linarith⟩
    have lo' : -2 < m ∧ m ≤ 0 := by exact_mod_cast lo
    rcases (show m = -1 ∨ m = 0 by omega) with rfl|rfl
    · have : s = 1 := Subtype.ext (by push_cast at e; change s.val = 1; linarith)
      exact .inr (congrArg α this)
    · have : s = 0 := Subtype.ext (by push_cast at e; change s.val = 0; linarith)
      exact .inl (congrArg α this)

/-- Outside a compact set there is one unbounded component. -/
lemma one_unbounded {K : Set ℂ} (hK : IsCompact K) :
    ∃ x ∈ Kᶜ, ¬ IsBounded (connectedComponentIn Kᶜ x) ∧
      ∀ y ∈ Kᶜ, ¬ IsBounded (connectedComponentIn Kᶜ y) →
        connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ x := by
  obtain ⟨r,hr,sub⟩ := hK.isBounded.subset_ball_lt 0 0
  have conn : IsConnected {z : ℂ | r < ‖z‖} := by
    obtain ⟨-,-,-,h,-⟩ := Chapter01.p008_l18
    have e : {z : ℂ | r < ‖z‖} = (fun z : ℂ => (r:ℂ)*z) '' {z | 1 < ‖z‖} := by
      have rc : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      ext z
      constructor
      · intro hz
        refine ⟨z/r,?_,mul_div_cancel₀ _ rc⟩
        change 1 < ‖z/r‖
        rw [norm_div,norm_real,Real.norm_of_nonneg hr.le]
        exact (one_lt_div hr).mpr hz
      · rintro ⟨w,hw,rfl⟩
        change r < ‖(r:ℂ)*w‖
        rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le]
        exact lt_mul_of_one_lt_right hr hw
    rw [e]
    exact h.image _ (by fun_prop)
  have out : {z : ℂ | r < ‖z‖} ⊆ Kᶜ := fun z hz h => by
    have := mem_ball_zero_iff.mp (sub h)
    exact lt_asymm this hz
  obtain ⟨x,hx⟩ := conn.nonempty
  have big := conn.isPreconnected.subset_connectedComponentIn hx out
  refine ⟨x,out hx,fun h => ?_,fun y hy uy => ?_⟩
  · obtain ⟨s,hs,k⟩ := (h.subset big).subset_ball_lt r 0
    have := k (show ((s:ℝ):ℂ) ∈ {z : ℂ | r < ‖z‖} by
      change r < ‖(s:ℂ)‖
      rw [norm_real,Real.norm_of_nonneg (hr.trans hs).le]; exact hs)
    rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg (hr.trans hs).le] at this
    exact lt_irrefl _ this
  · obtain ⟨z,hz,hn⟩ : ∃ z ∈ connectedComponentIn Kᶜ y, r < ‖z‖ := by
      by_contra! h
      exact uy ((isBounded_closedBall (x := (0:ℂ)) (r := r)).subset fun z hz =>
        mem_closedBall_zero_iff.mpr (h z hz))
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (big hn)).symm

/-- An embedded circle leaves at most one bounded component. -/
theorem one_bounded {h : Circle → ℂ} (hc : Continuous h) (hi : Function.Injective h)
    {p q : ℂ} (hp : p ∉ range h) (hq : q ∉ range h)
    (bp : IsBounded (connectedComponentIn (range h)ᶜ p))
    (bq : IsBounded (connectedComponentIn (range h)ᶜ q)) :
    connectedComponentIn (range h)ᶜ p = connectedComponentIn (range h)ᶜ q := by
  by_contra ne
  have cl := (isCompact_range hc).isClosed
  let e : Circle ≃ₜ range h := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have nz {p} (hp : p ∉ range h) (u) : h u - p ≠ 0 := fun k => hp ⟨u,sub_eq_zero.mp k⟩
  obtain ⟨m,hm⟩ := circle_normal (hc.sub continuous_const) (nz hp)
  obtain ⟨n,hn⟩ := circle_normal (hc.sub continuous_const) (nz hq)
  have ev (z : range h) : h (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  have n0 : n = 0 := by
    refine independent cl hp hq bp (n := -m) (fun k => ne (connectedComponentIn_eq k)) ?_
    refine (((hm.zpow n).mul (hn.zpow (-m))).comp (e.symm : C(range h,Circle))).congr fun z => ?_
    change ((h (e.symm z) - p) * (e.symm z : ℂ)^m)^n * ((h (e.symm z) - q) * (e.symm z : ℂ)^n)^(-m)
      = _
    rw [ev,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,mul_mul_mul_comm,
      ← zpow_add₀ (Circle.coe_ne_zero _),show m*n + n*(-m) = 0 by ring,zpow_zero,mul_one]
  refine one_ne_zero (independent cl hq hp bq (m := 1) (n := 0)
    (fun k => ne (connectedComponentIn_eq k).symm) ?_)
  refine (hn.comp (e.symm : C(range h,Circle))).congr fun z => ?_
  change (h (e.symm z) - q) * (e.symm z : ℂ)^n = _
  rw [ev,n0]
  simp

theorem theorem_10_14 (C : Set ℂ) (circle : Nonempty (Circle ≃ₜ C)) :
    ∃ A B, separates C A B := by
  obtain ⟨f⟩ := circle
  let h (u : Circle) : ℂ := f u
  have hc : Continuous h := continuous_subtype_val.comp f.continuous
  have hi : Function.Injective h := Subtype.val_injective.comp f.injective
  have hr : range h = C := by
    change range (Subtype.val ∘ f) = C
    rw [f.surjective.range_comp,Subtype.range_coe]
  have cK : IsCompact C := hr ▸ isCompact_range hc
  have op := cK.isClosed.isOpen_compl
  obtain ⟨x,hx,ux,only⟩ := one_unbounded cK
  obtain ⟨y,hy,by'⟩ : ∃ y ∈ Cᶜ, IsBounded (connectedComponentIn Cᶜ y) := by
    by_contra! all
    refine circle_separates hc hi ?_
    rw [hr]
    have : connectedComponentIn Cᶜ x = Cᶜ := Subset.antisymm (connectedComponentIn_subset _ _)
      fun y hy => only y hy (all y hy) ▸ mem_connectedComponentIn hy
    rw [← this]
    exact isPreconnected_connectedComponentIn
  refine ⟨_,_,p215_l14 C (connectedComponentIn Cᶜ x) (connectedComponentIn Cᶜ y) ?_ ?_
    op.connectedComponentIn op.connectedComponentIn
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
    ⟨⟨y,mem_connectedComponentIn hy⟩,isPreconnected_connectedComponentIn⟩ ux by'⟩
  · apply Subset.antisymm
    · intro z hz
      by_cases b : IsBounded (connectedComponentIn Cᶜ z)
      · right
        have e := one_bounded hc hi (p := z) (q := y) (by rw [hr]; exact hz)
          (by rw [hr]; exact hy) (by rw [hr]; exact b) (by rw [hr]; exact by')
        rw [hr] at e
        exact e ▸ mem_connectedComponentIn hz
      · left
        exact only z hz b ▸ mem_connectedComponentIn hz
    · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  · refine disjoint_left.mpr fun z hz hw => ux ?_
    rw [connectedComponentIn_eq hz,← connectedComponentIn_eq hw]
    exact by'
abbrev JordanCurveTheorem := theorem_10_14

end
end Kinsey.TopologyOfSurfaces.Chapter10

import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Jordan

/-!
# Winding on the bounded side of a Jordan path

A continuous logarithm along the parameter changes by 2πi times the
index. A zero index would give a logarithm on the trace and allow a
nonvanishing extension of z ↦ z-a over the bounded component.
For a nonzero index k, dividing by k and exponentiating instead gives
a closed path of index one. Its rotations by kth roots of unity cannot
be disjoint from it.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00.JordanGreen Set Filter Metric Complex MeasureTheory
open scoped Topology Real

namespace InteriorWinding

variable (P : RegularPath) {a : ℂ}

lemma componentBoundary : frontier (connectedComponentIn (Trace P)ᶜ a) ⊆ Trace P := by
  have compact : IsCompact (Trace P) := isCompact_Icc.image_of_continuousOn P.cont
  have opened := compact.isClosed.isOpen_compl
  intro w hw
  by_contra off
  have near := connectedComponentIn_mem_nhds (opened.mem_nhds off)
  obtain ⟨y,hy,hw'⟩ := (mem_closure_iff_frequently.mp hw.1).and_eventually
    (eventually_mem_set.mpr near) |>.exists
  apply hw.2
  rw [opened.connectedComponentIn.interior_eq,connectedComponentIn_eq hy,
    ← connectedComponentIn_eq hw']
  exact mem_connectedComponentIn off

lemma nonzeroIndex (closed : ClosedPath P) (simple : SimplePath P)
    (inside : InBoundedComponent P a) : Winding P a ≠ 0 := by
  classical
  intro zero
  obtain ⟨L,cL,identity,increment⟩ := pathLog P inside.1
  rw [zero,mul_zero] at increment
  obtain ⟨D,cD,descends⟩ := descend P simple closed cL
    (sub_eq_zero.mp increment.symm).symm
  let U := connectedComponentIn (Trace P)ᶜ a
  let F := U.piecewise (fun z => exp (D z)) (fun z => z-a)
  have continuous : Continuous F := by
    refine Continuous.piecewise ?_ cD.cexp (continuous_id.sub continuous_const)
    intro w hw
    obtain ⟨t,ht,rfl⟩ := componentBoundary P hw
    rw [descends t ht,identity t ht]
  refine largeCircle (a := a) inside.2 continuous ?_ (fun z hz => by simp [F,U,hz])
  intro z
  by_cases hz : z ∈ U
  · simp [F,hz,exp_ne_zero]
  rw [show F z = z-a from piecewise_eq_of_notMem _ _ _ hz]
  have center : a ∈ U := mem_connectedComponentIn (show a ∈ (Trace P)ᶜ from inside.1)
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem center hz).symm

-- A closed loop winding around zero must meet each rotation of itself.
-- Otherwise its index would be constant on the rotated trace. The inner
-- and outer tangent circles give two different values for that index.
lemma meetsRotation (closed : ClosedPath P) (avoids : (0 : ℂ) ∉ Trace P)
    (winds : Winding P 0 ≠ 0) (u : ℂ) (unit : ‖u‖ = 1) :
    ∃ w ∈ Trace P, u*w ∈ Trace P := by
  by_contra! separate
  let A := loop P closed
  have compact : IsCompact (Trace P) := A.compact
  have connected : IsConnected (Trace P) :=
    (isConnected_Icc P.ab.le).image _ P.cont
  obtain ⟨p,hp,smallest⟩ := compact.exists_isMinOn connected.nonempty continuous_norm.continuousOn
  obtain ⟨q,hq,largest⟩ := compact.exists_isMaxOn connected.nonempty continuous_norm.continuousOn
  have minimum : 0 < ‖p‖ := norm_pos_iff.mpr (ne_of_mem_of_not_mem hp avoids)
  have maximum : 0 < ‖q‖ := norm_pos_iff.mpr (ne_of_mem_of_not_mem hq avoids)
  have inside : A.index (u*p) = A.index 0 := by
    have tangent : u*p ∈ closure (ball (0:ℂ) ‖p‖) := by
      rw [closure_ball _ minimum.ne',mem_closedBall_zero_iff,norm_mul,unit,one_mul]
    obtain ⟨v,hv,equal⟩ := ((mem_closure_iff_frequently.mp tangent).and_eventually
      (A.index_near (separate p hp))).exists
    have avoidsPath : ball (0:ℂ) ‖p‖ ⊆ A.Kᶜ := fun _ member hit =>
      (mem_ball_zero_iff.mp member).not_ge (smallest hit)
    exact equal.symm.trans (A.same_index isOpen_ball (convex_ball (0:ℂ) ‖p‖).isPreconnected
      avoidsPath (mem_ball_self minimum) hv)
  have outside : A.index (u*q) = 0 := by
    have tangent : u*q ∈ closure (closedBall (0:ℂ) ‖q‖)ᶜ := by
      rw [closure_compl,interior_closedBall _ maximum.ne',mem_compl_iff,mem_ball_zero_iff,
        norm_mul,unit,one_mul]
      exact lt_irrefl _
    obtain ⟨v,hv,equal⟩ := ((mem_closure_iff_frequently.mp tangent).and_eventually
      (A.index_near (separate q hq))).exists
    have far : ‖q‖ < ‖v‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hv)
    have allInside : A.K ⊆ ball (0:ℂ) ‖v‖ := fun _ hw =>
      mem_ball_zero_iff.mpr ((largest hw).trans_lt far)
    exact equal.symm.trans (A.index_ball allInside (by simp))
  let S := (fun w => u*w) '' Trace P
  have preconnected : IsPreconnected S := connected.isPreconnected.image _
    (continuous_const.mul continuous_id).continuousOn
  have off : S ⊆ (Trace P)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩
    exact separate w hw
  have same : A.index (u*q) = A.index (u*p) :=
    p205_l37_component P closed (separate p hp)
      (preconnected.subset_connectedComponentIn (mem_image_of_mem _ hp) off
        (mem_image_of_mem _ hq))
  exact winds (inside.symm.trans (same.symm.trans outside))

-- The lifting operation preserves one-sided velocities at the cuts.
lemma rootPieces {γ L : ℝ → ℂ} {x y : ℝ} {k : ℂ} (nonzero : k ≠ 0)
    (pieces : Pieces γ x y) (cont : ContinuousOn γ (Icc x y))
    (continuousLog : Continuous L) (identity : ∀ t ∈ Icc x y, exp (L t) = γ t-a) :
    Pieces (fun t => exp (L t / k)) x y := by
  induction pieces with
  | @arc x y xy v velocity speed derivative =>
    have avoids (t) (ht : t ∈ Icc x y) : γ t-a ≠ 0 := (identity t ht) ▸ exp_ne_zero _
    let lifted := fun t => exp (L t / k) * (((γ t-a)⁻¹ * v t) / k)
    refine .arc xy lifted ?_ ?_ ?_
    · exact ((continuousLog.div_const _).cexp.continuousOn).mul
        ((((cont.sub continuousOn_const).inv₀ avoids).mul velocity).div_const _)
    · exact fun t ht => mul_ne_zero (exp_ne_zero _)
        (div_ne_zero (mul_ne_zero (inv_ne_zero (avoids t ht)) (speed t ht)) nonzero)
    intro t ht
    exact ((branchDerivative continuousLog identity ht (derivative t ht)).div_const k).cexp
  | @cut x c y xc cy _ _ first second =>
    have left : Icc x c ⊆ Icc x y := Icc_subset_Icc_right cy.le
    have right : Icc c y ⊆ Icc x y := Icc_subset_Icc_left xc.le
    exact .cut xc cy (first (cont.mono left) (fun t ht => identity t (left ht)))
      (second (cont.mono right) (fun t ht => identity t (right ht)))

lemma unitIndex (closed : ClosedPath P) (simple : SimplePath P)
    (avoid : a ∉ Trace P) {k : ℤ} (index : Winding P a = k) (nonzero : (k:ℂ) ≠ 0) :
    k = 1 ∨ k = -1 := by
  obtain ⟨L,continuousLog,identity,increment⟩ := pathLog P avoid
  let R (t : ℝ) := exp (L t / (k:ℂ))
  have continuousRoot : Continuous R := (continuousLog.div_const _).cexp
  have increase : L P.b / k - L P.a / k = period := by
    rw [index] at increment
    rw [← sub_div,← increment,mul_div_cancel_right₀ _ nonzero]
  have ends : R P.a = R P.b := by
    unfold R
    rw [show L P.b / k = L P.a / k + period by linear_combination increase]
    exact (exp_periodic _).symm
  let Q : RegularPath := ⟨P.a,P.b,P.ab,R,continuousRoot.continuousOn,
    rootPieces nonzero P.pieces P.cont continuousLog identity⟩
  have misses : (0 : ℂ) ∉ Trace Q := by
    rintro ⟨t,_,zero⟩
    exact exp_ne_zero _ zero
  have once : Winding Q 0 = 1 := by
    have integral := branchIntegral Q.pieces Q.cont (z := 0)
      (continuousLog.div_const (k:ℂ)) (fun t _ => (sub_zero (R t)).symm)
    rw [Winding,p205_l28,LineIntegral,p204_l26,integral]
    exact (congrArg (period⁻¹ * ·) increase).trans (inv_mul_cancel₀ period_ne)
  -- Rotation through one kth of a full turn fixes the kth power.
  let u := exp (period / (k:ℂ))
  have normRotation : ‖u‖ = 1 := by simp [u,norm_exp,div_re,period,mul_re,mul_im]
  have power (z : ℂ) : exp (z / (k:ℂ)) ^ k = exp z := by
    rw [← exp_int_mul,mul_div_cancel₀ _ nonzero]
  have rotationPower : u ^ k = 1 := (power period).trans exp_two_pi_mul_I
  obtain ⟨w,⟨t,ht,rfl⟩,⟨s,hs,equal⟩⟩ :=
    meetsRotation Q ends misses (by rw [once]; exact one_ne_zero) u normRotation
  change R s = u * R t at equal
  have projects (v) (hv : v ∈ Icc P.a P.b) : R v ^ k = P.γ v-a :=
    (power (L v)).trans (identity v hv)
  have collision : P.γ s = P.γ t := by
    suffices shifted : P.γ s - a = P.γ t - a by linear_combination shifted
    rw [← projects s hs,← projects t ht,equal,mul_zpow,rotationPower,one_mul]
  -- Simplicity makes the root a single-valued function on the trace.
  obtain ⟨D,_,descends⟩ := descend P simple closed continuousRoot ends
  have fixed : u = 1 := by
    apply mul_right_cancel₀ (show R t ≠ 0 from exp_ne_zero _)
    rw [← equal,one_mul,← descends s hs,← descends t ht,collision]
  obtain ⟨n,periodic⟩ := exp_eq_one_iff.mp fixed
  have product : k*n = 1 := by
    have complexProduct : (k:ℂ)*n = 1 := by
      apply mul_right_cancel₀ period_ne
      rw [mul_assoc,← periodic,mul_div_cancel₀ _ nonzero,one_mul]
    exact_mod_cast complexProduct
  exact Int.eq_one_or_neg_one_of_mul_eq_one product

end InteriorWinding

theorem p205_l53_interior (P : RegularPath) (closed : ClosedPath P)
    (simple : SimplePath P) {a : ℂ} (inside : InBoundedComponent P a) :
    Winding P a = 1 ∨ Winding P a = -1 := by
  obtain ⟨k,index⟩ := p205_l37_integer P closed inside.1
  have nonzero : (k:ℂ) ≠ 0 :=
    index ▸ InteriorWinding.nonzeroIndex P closed simple inside
  rcases InteriorWinding.unitIndex P closed simple inside.1 index nonzero with h|h
  · left; simpa [h] using index
  right; simpa [h] using index

abbrev InteriorIndexSign := @p205_l53_interior

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB

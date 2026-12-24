import Tao.Analysis2.Chapter08.RealFatou

/-! PDF 194. Apply Fatou to H+uₖ and H−uₖ. Subtraction from
a fixed real reverses order and turns liminf into limsup. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)}
variable {u : ℕ → Coordinates n → ℝ} {v H : Coordinates n → ℝ}

theorem integralBoundByDominator (hv : RealIntegrable Ω v) (hh : RealIntegrable Ω H)
    (hd : ∀ x ∈ Ω, |v x| ≤ H x) :
    -realIntegral Ω H ≤ realIntegral Ω v ∧ realIntegral Ω v ≤ realIntegral Ω H := by
  rw [← realIntegralNeg]
  exact ⟨proposition_8_3_3_c (integrableNeg hh) hv (fun x hx => (abs_le.mp (hd x hx)).1),
    proposition_8_3_3_c hv hh (fun x hx => (abs_le.mp (hd x hx)).2)⟩

variable [NeZero n]

theorem p194_l14 (hu : ∀ k, RealIntegrable Ω (u k)) (hv : RealIntegrable Ω v)
    (hh : RealIntegrable Ω H) (hd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ H x)
    (hd' : ∀ x ∈ Ω, |v x| ≤ H x)
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    realIntegral Ω H + realIntegral Ω v ≤
      liminf (fun k => realIntegral Ω H + realIntegral Ω (u k)) atTop := by
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun k => realIntegral Ω (H + u k)) :=
    isBoundedUnder_of_eventually_le (a := realIntegral Ω H + realIntegral Ω H)
      (.of_forall fun k => by
        rw [(proposition_8_3_3_b hh (hu k)).2]
        exact add_le_add le_rfl (integralBoundByDominator (hu k) hh (hd k)).2)
  have h := realFatou (u := fun k => H + u k) (v := H + v)
    (fun k => integrableAdd hh (hu k)) (integrableAdd hh hv)
    (fun k x hx => by
      change 0 ≤ H x + u k x
      linarith [(abs_le.mp (hd k x hx)).1])
    (fun x hx => by
      change 0 ≤ H x + v x
      linarith [(abs_le.mp (hd' x hx)).1])
    (fun x hx => tendsto_const_nhds.add (ht x hx)) hb
  have he (k) := (proposition_8_3_3_b hh (hu k)).2
  simpa only [he,(proposition_8_3_3_b hh hv).2] using h

abbrev FatouAfterAddingDominator := @p194_l14

theorem p194_l31 (hu : ∀ k, RealIntegrable Ω (u k)) (hv : RealIntegrable Ω v)
    (hh : RealIntegrable Ω H) (hd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ H x)
    (hd' : ∀ x ∈ Ω, |v x| ≤ H x)
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    realIntegral Ω H - realIntegral Ω v ≤
      liminf (fun k => realIntegral Ω H - realIntegral Ω (u k)) atTop := by
  have h := p194_l14 (u := fun k => -(u k)) (v := -v)
    (fun k => integrableNeg (hu k)) (integrableNeg hv) hh
    (fun k x hx => by simpa using hd k x hx)
    (fun x hx => by simpa using hd' x hx)
    (fun x hx => (ht x hx).neg)
  simpa only [realIntegralNeg,sub_eq_add_neg] using h

abbrev FatouAfterSubtractingFromDominator := @p194_l31

omit [NeZero n] in
theorem p194_l40 (hu : ∀ k, RealIntegrable Ω (u k)) (hh : RealIntegrable Ω H)
    (hd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ H x) :
    liminf (fun k => realIntegral Ω H - realIntegral Ω (u k)) atTop =
      realIntegral Ω H - limsup (fun k => realIntegral Ω (u k)) atTop := by
  have hb (k) := integralBoundByDominator (hu k) hh (hd k)
  exact liminf_const_sub atTop _ _
    (isBoundedUnder_of_eventually_le (.of_forall fun k => (hb k).2))
    (isBoundedUnder_of_eventually_ge (.of_forall fun k => (hb k).1)).isCoboundedUnder_le

abbrev SubtractionExchangesTailLimits := @p194_l40

theorem p194_l53 (hu : ∀ k, RealIntegrable Ω (u k)) (hv : RealIntegrable Ω v)
    (hh : RealIntegrable Ω H) (hd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ H x)
    (hd' : ∀ x ∈ Ω, |v x| ≤ H x)
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    Tendsto (fun k => realIntegral Ω (u k)) atTop (𝓝 (realIntegral Ω v)) := by
  have hb (k) := integralBoundByDominator (hu k) hh (hd k)
  have hi : atTop.IsBoundedUnder (· ≤ ·) (fun k => realIntegral Ω (u k)) :=
    isBoundedUnder_of_eventually_le (.of_forall fun k => (hb k).2)
  have lo : atTop.IsBoundedUnder (· ≥ ·) (fun k => realIntegral Ω (u k)) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun k => (hb k).1)
  have hl := p194_l14 hu hv hh hd hd' ht
  have hr := p194_l31 hu hv hh hd hd' ht
  rw [liminf_const_add atTop _ _ hi.isCoboundedUnder_ge lo] at hl
  rw [p194_l40 hu hh hd] at hr
  exact tendsto_of_le_liminf_of_limsup_le (by linarith) (by linarith) hi lo

abbrev RealDominatedConvergence := @p194_l53

end

end Tao.Analysis2.Chapter08

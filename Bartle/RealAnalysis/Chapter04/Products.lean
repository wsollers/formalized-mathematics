import Bartle.RealAnalysis.Chapter04.Tails

/-! §4.3 exercises 11–12. Indeterminate products and the quotient of nearby functions. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology

theorem exercise_4_3_11 {A : Set ℝ} {f g : ℝ → ℝ} {c L : ℝ} (_hc : Accum A c)
    (p : Has A c f L) (h : 0 < L) (q : Tendsto g (approach A c) atTop) :
    Tendsto (fun x => f x*g x) (approach A c) atTop := p.pos_mul_atTop h q

theorem exercise_4_3_11_counterexample :
    Accum {0}ᶜ 0 ∧ Has {0}ᶜ 0 (fun x => x^2) 0 ∧
    Tendsto (fun x => 1/x^2) (approach {0}ᶜ 0) atTop ∧
    Has {0}ᶜ 0 (fun x => x^2*(1/x^2)) 1 ∧
    ¬ Tendsto (fun x => x^2*(1/x^2)) (approach {0}ᶜ 0) atTop := by
  haveI : (approach {0}ᶜ 0).NeBot := accPt_principal_iff_nhdsWithin.mp (deletedAccum 0)
  have t : Has {0}ᶜ 0 (fun x => x^2*(1/x^2)) 1 := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [inputs {0}ᶜ 0] with x hx
    rw [one_div,mul_inv_cancel₀ (pow_ne_zero 2 hx.2)]
  exact ⟨deletedAccum 0,by simpa using (inputLim {0}ᶜ 0).pow 2,example_4_3_6_a,t,
    fun h => not_tendsto_nhds_of_tendsto_atTop h 1 t⟩

theorem exercise_4_3_12 : ∃ f g : ℝ → ℝ, Tendsto f atTop atTop ∧ Tendsto g atTop atTop ∧
    Tendsto (fun x => f x-g x) atTop (𝓝 0) ∧ ∀ x > 0, 0 < g x ∧ g x < f x := by
  refine ⟨fun x => x+1/x,id,?_,tendsto_id,?_,fun x hx => ⟨hx,lt_add_of_pos_right _ (by positivity)⟩⟩
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact le_add_of_nonneg_right (by positivity)
  · simpa using example_4_3_12_a.1

theorem hint_4_3_12 {f g : ℝ → ℝ} (p : Tendsto (fun x => f x-g x) atTop (𝓝 0))
    (q : Tendsto g atTop atTop) (h : ∀ x > 0, 0 < g x) :
    (∀ x > 0, f x/g x = 1+(f x-g x)/g x) ∧ Tendsto (fun x => f x/g x) atTop (𝓝 1) := by
  have e (x : ℝ) (hx : 0 < x) : f x/g x = 1+(f x-g x)/g x := by
    have hg := h x hx
    field_simp
    ring
  have t := (p.div_atTop q).const_add 1
  rw [add_zero] at t
  exact ⟨e,t.congr' ((eventually_gt_atTop 0).mono fun x hx => (e x hx).symm)⟩

theorem exercise_4_3_12_ratio {f g : ℝ → ℝ} (_t : Tendsto f atTop atTop)
    (q : Tendsto g atTop atTop) (p : Tendsto (fun x => f x-g x) atTop (𝓝 0))
    (h : ∀ x > 0, 0 < g x) : ¬ Tendsto (fun x => f x/g x) atTop (𝓝 0) :=
  fun H => one_ne_zero (tendsto_nhds_unique (hint_4_3_12 p q h).2 H)

abbrev PositiveTimesInfinite := @exercise_4_3_11
abbrev ZeroTimesInfinite := @exercise_4_3_11_counterexample
abbrev InfiniteWithZeroDifference := @exercise_4_3_12
abbrev QuotientViaDifference := @hint_4_3_12
abbrev ZeroRatioImpossible := @exercise_4_3_12_ratio

end
end Bartle.RealAnalysis.Chapter04

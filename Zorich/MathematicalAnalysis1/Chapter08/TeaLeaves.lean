import Zorich.MathematicalAnalysis1.Chapter08.Fields
import Zorich.MathematicalAnalysis1.Chapter05.Laws

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Set Filter Topology Real

-- PDF 470:35–37. The ideal velocity field itself admits
-- a suspended tracer with constant positive radius and height.
theorem exercise_8_3_4_h_obstruction (ω : ℝ) :
    ∃ x y z : ℝ → ℝ, (∀ t, HasDerivAt x (-ω*y t) t ∧
      HasDerivAt y (ω*x t) t ∧ HasDerivAt z 0 t) ∧
      ∀ t, x t^2+y t^2 = 1 ∧ z t = 1 := by
  let x := fun t => cos (ω*t)
  let y := fun t => sin (ω*t)
  let z := fun _ : ℝ => (1 : ℝ)
  have flow (t) : HasDerivAt x (-ω*y t) t ∧
      HasDerivAt y (ω*x t) t ∧ HasDerivAt z 0 t := by
    have phase := (hasDerivAt_id' t).const_mul ω
    refine ⟨?_,?_,hasDerivAt_const _ _⟩
    · convert! phase.cos using 1
      unfold y
      ring
    convert! phase.sin using 1
    unfold x
    ring
  refine ⟨x,y,z,flow,fun t => ?_⟩
  obtain ⟨radius,level⟩ := exercise_8_3_4_h_tracer x y z ω flow t 0
  exact ⟨radius.trans (by simp [x,y]),level⟩

namespace TeaLeaf

-- In the supplied model σ is leaf density, ρ liquid density.
-- The downward velocity V starts at zero. Divide the forces by
-- volume and use the vertical pressure derivative from part (g).
def pressure (H g ρ ω p₀ r z : ℝ) := p₀ + ρ*g*(H+ω^2*r^2/(2*g)-z)

variable {H g ρ σ ω Ω p₀ κ : ℝ} {V z r : ℝ → ℝ}

def Falling (H g ρ σ ω p₀ κ : ℝ) (V z : ℝ → ℝ) : Prop :=
  V 0 = 0 ∧ 0 < z 0 ∧ ∀ t ≥ 0, HasDerivAt z (-V t) t ∧
    ∃ a, HasDerivAt V a t ∧
      σ*a = σ*g + deriv (pressure H g ρ ω p₀ 0) (z t) - κ*V t

def terminal (g ρ σ κ : ℝ) := (σ-ρ)*g/κ

lemma settlingSpeed (gravity : 0 < g) (density : 0 < ρ) (heavier : ρ < σ)
    (drag : 0 < κ) (fall : Falling H g ρ σ ω p₀ κ V z) :
    (∀ t > 0, 0 < V t ∧ V t < terminal g ρ σ κ) ∧
    Tendsto V atTop (𝓝 (terminal g ρ σ κ)) := by
  have mass := density.trans heavier
  let effective := (σ-ρ)*g/σ
  have vertical (t) : deriv (pressure H g ρ ω p₀ 0) (z t) = -ρ*g :=
    (exercise_8_3_4_g H g ρ ω 0 (z t) p₀ gravity).2.deriv
  have velocity (t : ℝ) (after : 0 ≤ t) :
      V t = σ/κ*effective+(V 0-σ/κ*effective)*exp (-κ/σ*t) := by
    apply Chapter05.p315_l19 mass drag after
    intro u hu
    obtain ⟨a,acceleration,forces⟩ := (fall.2.2 u hu.1).2
    rw [vertical] at forces
    convert! acceleration using 1
    unfold effective
    field_simp
    linarith
  have terminalEq : σ/κ*effective = terminal g ρ σ κ := by
    unfold terminal effective
    field_simp
  constructor
  · intro t after
    rw [velocity t after.le,terminalEq,fall.1,zero_sub,neg_mul]
    have positive : 0 < terminal g ρ σ κ := div_pos (mul_pos (sub_pos.mpr heavier) gravity) drag
    have small := exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos drag) mass) after)
    constructor
    · linarith [mul_lt_mul_of_pos_left small positive]
    linarith [mul_pos positive (exp_pos (-κ/σ*t))]
  rw [← terminalEq]
  exact (Chapter05.p316_l04 mass drag (V 0) effective).congr'
    ((eventually_ge_atTop 0).mono fun t ht => (velocity t ht).symm)

-- Extrapolate the free fall only to locate the first contact.
-- Eventually V exceeds half the terminal speed, so the extended
-- height must cross zero within finite time.
lemma contact {D : ℝ} (start : 0 < z 0) (motion : ∀ t ≥ 0, HasDerivAt z (-V t) t)
    (moving : ∀ t > 0, 0 < V t) (positive : 0 < D) (limit : Tendsto V atTop (𝓝 D)) :
    ∃ T > 0, z T = 0 ∧ ∀ t ∈ Ico 0 T, 0 < z t := by
  have continuous : ContinuousOn z (Ici 0) := fun t ht =>
    (motion t ht).continuousAt.continuousWithinAt
  have decreasing : StrictAntiOn z (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) continuous
    rw [interior_Ici]
    intro t ht
    rw [(motion t (le_of_lt ht)).deriv]
    exact neg_neg_of_pos (moving t ht)
  obtain ⟨N,tail⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (limit.eventually (lt_mem_nhds (half_lt_self positive))))
  have nonneg : 0 ≤ N := (tail N le_rfl).1
  let stop := N + (|z N|+1)/(D/2)
  have later : N < stop := lt_add_of_pos_right _ (by positivity)
  obtain ⟨u,inside,slope⟩ := exists_hasDerivAt_eq_slope z (fun t => -V t) later
    (continuous.mono (fun _ ht => nonneg.trans ht.1)) (fun t ht => motion t (nonneg.trans ht.1.le))
  have fast : D/2 < V u := (tail u inside.1.le).2
  have bound : z stop < 0 := by
    have gap := sub_pos.mpr later
    have estimate := mul_lt_mul_of_pos_right fast gap
    have distance : D/2*(stop-N) = |z N|+1 := by
      unfold stop
      rw [add_sub_cancel_left,mul_div_cancel₀ _ (half_pos positive).ne']
    rw [distance] at estimate
    have secant := (eq_div_iff gap.ne').mp slope
    linarith [le_abs_self (z N)]
  have span := nonneg.trans later.le
  obtain ⟨T,between,hit⟩ := intermediate_value_Icc' span
    (continuous.mono (fun _ ht => ht.1)) (show 0 ∈ Icc (z stop) (z 0) from ⟨bound.le,start.le⟩)
  have after : 0 < T := lt_of_le_of_ne between.1 (fun equal => start.ne' (equal ▸ hit))
  exact ⟨T,after,hit,fun t ht => hit ▸ decreasing ht.1 after.le ht.2⟩

-- One realization of the vertical model, extended past the first
-- contact solely for the intermediate value argument.
lemma fallingExists (H ω p₀ : ℝ) (gravity : 0 < g) (density : 0 < ρ)
    (heavier : ρ < σ) (drag : 0 < κ) {z₀ : ℝ} (above : 0 < z₀) :
    ∃ V z, z 0 = z₀ ∧ Falling H g ρ σ ω p₀ κ V z := by
  have mass := density.trans heavier
  let D := terminal g ρ σ κ
  let E := fun t : ℝ => exp (-κ/σ*t)
  let V := fun t => D * (1-E t)
  let z := fun t => z₀-D*t-D*σ/κ*(E t-1)
  have initial : z 0 = z₀ := by simp [z,E]
  refine ⟨V,z,initial,by simp [V,E],initial.symm ▸ above,fun t _ => ?_⟩
  have decay : HasDerivAt E (E t * (-κ/σ)) t := by
    simpa [E] using ((hasDerivAt_id' t).const_mul (-κ/σ)).exp
  constructor
  · convert! (((hasDerivAt_id' t).const_mul D).const_sub z₀).sub
      ((decay.sub_const 1).const_mul (D*σ/κ)) using 1
    unfold V
    field_simp
    ring
  refine ⟨_,(decay.const_sub 1).const_mul D,?_⟩
  have vertical : deriv (pressure H g ρ ω p₀ 0) (z t) = -ρ*g :=
    (exercise_8_3_4_g H g ρ ω 0 (z t) p₀ gravity).2.deriv
  rw [vertical]
  unfold V D terminal
  field_simp
  ring

-- In the bottom layer, take outward as positive and neglect the
-- radial acceleration other than the centripetal term. The liquid
-- retains the bulk pressure gradient but has angular speed Ω.
def BottomFlow (H g ρ ω Ω p₀ η : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < r 0 ∧ ∀ t ≥ 0, ∃ u, HasDerivAt r u t ∧
    -ρ*Ω^2*r t = -deriv (fun x => pressure H g ρ ω p₀ x 0) (r t) - η*u

lemma radialLaw {η : ℝ} (gravity : 0 < g) (drag : 0 < η) :
    BottomFlow H g ρ ω Ω p₀ η r ↔ 0 < r 0 ∧
      ∀ t ≥ 0, HasDerivAt r ((-ρ*(ω^2-Ω^2)/η)*r t) t := by
  have radial (t) : deriv (fun x => pressure H g ρ ω p₀ x 0) (r t) = ρ*ω^2*r t :=
    (exercise_8_3_4_g H g ρ ω (r t) 0 p₀ gravity).1.deriv
  constructor
  · rintro ⟨start,flow⟩
    refine ⟨start,fun t ht => ?_⟩
    obtain ⟨u,motion,balance⟩ := flow t ht
    rw [radial] at balance
    convert! motion using 1
    field_simp
    linarith
  rintro ⟨start,law⟩
  refine ⟨start,fun t ht => ⟨_,law t ht,?_⟩⟩
  rw [radial]
  field_simp
  ring

lemma radialExists {η : ℝ} (H ρ ω Ω p₀ : ℝ) (gravity : 0 < g)
    (drag : 0 < η) {r₀ : ℝ} (outside : 0 < r₀) :
    ∃ r, r 0 = r₀ ∧ BottomFlow H g ρ ω Ω p₀ η r := by
  let c := -ρ*(ω^2-Ω^2)/η
  refine ⟨fun t => r₀*exp (c*t),by simp,(radialLaw gravity drag).mpr
    ⟨by simpa using outside, fun t _ => ?_⟩⟩
  convert! (((hasDerivAt_id' t).const_mul c).exp.const_mul r₀) using 1
  unfold c
  ring

lemma center {η : ℝ} (gravity : 0 < g) (density : 0 < ρ) (drag : 0 < η)
    (slower : Ω^2 < ω^2) (flow : BottomFlow H g ρ ω Ω p₀ η r) :
    StrictAntiOn r (Ici 0) ∧ Tendsto r atTop (𝓝 0) := by
  let c := -ρ*(ω^2-Ω^2)/η
  have negative : c < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos density) (sub_pos.mpr slower)) drag
  obtain ⟨start,law⟩ := (radialLaw gravity drag).mp flow
  have solution (t : ℝ) (after : 0 ≤ t) : r t = r 0 * exp (c*t) :=
    Chapter05.p316_l32 after fun u hu => law u hu.1
  constructor
  · intro s hs t ht before
    rw [solution s hs,solution t ht]
    exact (Chapter05.p313_l55 (α := c) start).2.1 negative before
  have limit : Tendsto (fun t : ℝ => exp (c*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg negative)
  have scaled := limit.const_mul (r 0)
  rw [mul_zero] at scaled
  exact scaled.congr' ((eventually_ge_atTop 0).mono fun t ht => (solution t ht).symm)

end TeaLeaf
open TeaLeaf

-- Supply the extra laws explicitly. The bottom clock starts at
-- contact. A deposited leaf is assumed to follow the radial flow.
theorem exercise_8_3_4_h_corrected {H g ρ σ ω Ω p₀ κ η : ℝ} {V z r : ℝ → ℝ}
    (gravity : 0 < g) (density : 0 < ρ) (heavier : ρ < σ)
    (drag : 0 < κ) (friction : 0 < η) (slower : Ω^2 < ω^2)
    (fall : Falling H g ρ σ ω p₀ κ V z) (flow : BottomFlow H g ρ ω Ω p₀ η r) :
    (∀ t > 0, 0 < V t ∧ V t < terminal g ρ σ κ) ∧
    (∀ ε > 0, (σ-ρ)*g/ε < κ → ∀ t > 0, V t < ε) ∧
    (∃ T > 0, z T = 0 ∧ ∀ t ∈ Ico 0 T, 0 < z t) ∧
    StrictAntiOn r (Ici 0) ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨speed,limit⟩ := settlingSpeed gravity density heavier drag fall
  have positive : 0 < terminal g ρ σ κ := div_pos (mul_pos (sub_pos.mpr heavier) gravity) drag
  have reaches := contact fall.2.1 (fun t ht => (fall.2.2 t ht).1)
    (fun t ht => (speed t ht).1) positive limit
  refine ⟨speed,?_,reaches,center gravity density friction slower flow⟩
  intro ε tolerance large t after
  apply (speed t after).2.trans
  exact (div_lt_iff₀ drag).mpr (((div_lt_iff₀ tolerance).mp large).trans_eq (mul_comm _ _))

abbrev SuspendedTracer := @exercise_8_3_4_h_obstruction
abbrev SettlingAndCentralTransport := @exercise_8_3_4_h_corrected
end
end Zorich.MathematicalAnalysis1.Chapter08

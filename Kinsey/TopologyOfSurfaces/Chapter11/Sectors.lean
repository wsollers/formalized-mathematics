import Kinsey.TopologyOfSurfaces.Chapter11.Turns
import Kinsey.TopologyOfSurfaces.Chapter11.Potentials
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Finset Real
noncomputable section

inductive Sector
  | radial | returning | crossing
  deriving DecidableEq

open Sector

def excess : Sector → ℝ
  | .radial => 0
  | .returning => π
  | .crossing => -π

theorem exercise_11_12_1 (n : ℕ) (θ : ℕ → ℝ) (h : θ n = θ 0 + 2*π) :
    ∑ i ∈ range n, (θ (i+1)-θ i) = 2*π := by
  rw [sum_range_sub,h]; ring
abbrev AnglesExhaustOneTurn := exercise_11_12_1

/-- Change of arrow angle after removing the change in polar angle. -/
def relative (α θ : C(unitInterval,ℝ)) : C(unitInterval,ℝ) :=
  ⟨fun t => α t - α 0 - (θ t - θ 0), by fun_prop⟩

theorem exercise_11_12_2_radial (α θ : C(unitInterval,ℝ))
    (he : cos (relative α θ 1) = 1) (h : ∀ t, cos (relative α θ t) ≠ -1) :
    α 1 - α 0 = θ 1 - θ 0 := by
  let δ := relative α θ
  have h₀ : δ 0 = 0 := by simp [δ,relative]
  have hu : δ 1 < π := by
    by_contra! hu
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (zero_le_one : (0:unitInterval) ≤ 1)
      δ.continuous.continuousOn (show π ∈ Set.Icc (δ 0) (δ 1) from ⟨h₀.le.trans pi_pos.le,hu⟩)
    apply h t
    change cos (δ t) = -1
    rw [ht,cos_pi]
  have hl : -π < δ 1 := by
    by_contra! hl
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (zero_le_one : (0:unitInterval) ≤ 1)
      δ.continuous.continuousOn (show -π ∈ Set.Icc (δ 1) (δ 0) from
        ⟨hl, (neg_nonpos.mpr pi_pos.le).trans h₀.ge⟩)
    apply h t
    change cos (δ t) = -1
    rw [ht,cos_neg,cos_pi]
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (x := δ 1)
    (by linarith [pi_pos]) (by linarith [pi_pos])).mp he)
abbrev SameRaySectorTurn := exercise_11_12_2_radial

private lemma positiveHalfTurn (δ : C(unitInterval,ℝ)) (h₀ : δ 0 = 0)
    (he : cos (δ 1) = -1) (hs : 0 ≤ δ 1) (h : ∀ t, t ≠ 0 → cos (δ t) ≠ 1) :
    δ 1 = π := by
  have hu : δ 1 < 2*π := by
    by_contra! hu
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (zero_le_one : (0:unitInterval) ≤ 1)
      δ.continuous.continuousOn (show 2*π ∈ Set.Icc (δ 0) (δ 1) from
        ⟨h₀.le.trans two_pi_pos.le,hu⟩)
    have ht₀ : t ≠ 0 := by rintro rfl; linarith [two_pi_pos]
    exact h t ht₀ (by rw [ht,cos_two_pi])
  apply sub_eq_zero.mp
  exact (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp
    (by rw [cos_sub_pi,he,neg_neg])

theorem exercise_11_12_3_returning (α θ : C(unitInterval,ℝ))
    (he : cos (relative α θ 1) = -1) (hs : 0 ≤ relative α θ 1)
    (h : ∀ t, t ≠ 0 → cos (relative α θ t) ≠ 1) :
    α 1 - α 0 = θ 1 - θ 0 + π := by
  have e := positiveHalfTurn (relative α θ) (by simp [relative]) he hs h
  change α 1 - α 0 - (θ 1 - θ 0) = π at e
  linarith
abbrev PositiveHalfTurnSector := exercise_11_12_3_returning

theorem exercise_11_12_4_crossing (α θ : C(unitInterval,ℝ))
    (he : cos (relative α θ 1) = -1) (hs : relative α θ 1 ≤ 0)
    (h : ∀ t, t ≠ 0 → cos (relative α θ t) ≠ 1) :
    α 1 - α 0 = θ 1 - θ 0 - π := by
  have e := positiveHalfTurn (-(relative α θ)) (by simp [relative])
    (by simpa using he) (neg_nonneg.mpr hs) (fun t ht => by simpa using h t ht)
  change -(α 1 - α 0 - (θ 1 - θ 0)) = π at e
  linarith
abbrev NegativeHalfTurnSector := exercise_11_12_4_crossing

/-- Angles of the arrows are lifted continuously, not reduced modulo a full turn. -/
theorem exercise_11_12_5_sum (n : ℕ) (θ α : ℕ → ℝ) (s : ℕ → Sector)
    (h : θ n = θ 0 + 2*π)
    (hu : ∀ i < n, α (i+1) - α i = θ (i+1) - θ i + excess (s i)) :
    (α n - α 0)/(2*π) = 1 +
      (((range n).filter (fun i => s i = returning)).card -
        (((range n).filter (fun i => s i = crossing)).card : ℝ))/2 := by
  have he (i : ℕ) : excess (s i) =
      (if s i = returning then π else 0) - (if s i = crossing then π else 0) := by
    cases s i <;> simp [excess]
  rw [← sum_range_sub α, sum_congr rfl (fun i hi => hu i (mem_range.mp hi)),
    sum_add_distrib, exercise_11_12_1 n θ h]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,div_eq_iff two_pi_pos.ne']
  ring
abbrev FiniteSectorSum := exercise_11_12_5_sum

def sectorValue (e h : ℕ) : ℚ := 1 + ((e : ℚ) - h)/2

theorem exercise_11_13_1 (a : ℂ) (ha : a ≠ 0) :
    Turns (fun t => a * loop t) 1 := by
  refine ⟨congrArg (fun z => a * z) figure_11_6.1,⟨fun t => Complex.log a + (t.val : ℂ)*period,
    by fun_prop⟩,?_,?_⟩
  · intro t; simp [loop,Complex.exp_add,Complex.exp_log ha]
  · simp
abbrev FocusTurn := exercise_11_13_1

theorem exercise_11_13_2 : sectorValue 0 6 = -2 := by norm_num [sectorValue]
abbrev SixCrossingSectors := exercise_11_13_2

theorem exercise_11_13_3 : sectorValue 2 0 = 2 := by norm_num [sectorValue]
abbrev TwoReturningSectors := exercise_11_13_3

theorem exercise_11_13_4 : sectorValue 0 4 = -1 := by norm_num [sectorValue]
abbrev FourCrossingsWithRadialFan := exercise_11_13_4

theorem exercise_11_13_5 : sectorValue 4 0 = 3 := by norm_num [sectorValue]
abbrev FourReturningSectors := exercise_11_13_5

theorem exercise_11_13_6 : sectorValue 2 4 = 0 := by norm_num [sectorValue]
abbrev MixedSixSectors := exercise_11_13_6

def spiral (a b : ℝ) (z : ℂ) (t : ℝ) :=
  Complex.exp ((t : ℂ)*((a : ℂ)+b*Complex.I))*z

theorem p235_l03 (a b t : ℝ) (hb : b ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (spiral a b z) (((a : ℂ)+b*Complex.I) * spiral a b z t) t ∧
    ‖spiral a b z t‖ = Real.exp (a*t) * ‖z‖ ∧ spiral a b z t ≠ 0 ∧
    (∀ u : ℝ, ∃ s, b*s = u) ∧
    (a ≠ 0 → ∀ s, ‖spiral a b z t‖ = ‖spiral a b z s‖ → t = s) := by
  have he (s : ℝ) : ‖spiral a b z s‖ = Real.exp (a*s) * ‖z‖ := by
    simp [spiral,norm_mul,Complex.norm_exp,mul_comm]
  refine ⟨?_,he t,mul_ne_zero (Complex.exp_ne_zero _) hz,fun u => ⟨u/b,by field_simp⟩,?_⟩
  · exact ((((hasDerivAt_id' t).ofReal_comp.mul_const
      ((a : ℂ)+b*Complex.I)).cexp).mul_const z).congr_deriv (by simp [spiral] <;> ring)
  · intro ha s h; rw [he,he] at h
    exact mul_left_cancel₀ ha (Real.exp_injective (mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) h))
abbrev SpiralRadiusAndAngle := p235_l03

theorem exercise_11_15_round (f : C(unitInterval,ℝ)) (h : ∀ t, 0 < f t) (hc : f 0 = f 1)
    (a : ℂ) (ha : a ≠ 0) :
    Turns (fun t => (f t : ℂ)*(a*loop t)) 1 := by
  obtain ⟨loopEndpoints,L,hL,hl⟩ := exercise_11_13_1 a ha
  change a * loop 0 = a * loop 1 at loopEndpoints
  have hd : Continuous (fun t => Real.log (f t)) :=
    f.continuous.log (fun t => (h t).ne')
  have endpoints : (f 0 : ℂ) * (a * loop 0) = (f 1 : ℂ) * (a * loop 1) := by
    rw [hc,loopEndpoints]
  refine ⟨endpoints,⟨fun t => (Real.log (f t) : ℂ)+L t,
    (Complex.continuous_ofReal.comp hd).add L.continuous⟩,?_,?_⟩
  · intro t
    change Complex.exp ((Real.log (f t) : ℂ)+L t) = _
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (h t),hL]
  · change (Real.log (f 1) : ℂ)+L 1-((Real.log (f 0) : ℂ)+L 0) = _
    rw [hc,add_sub_add_left_eq_sub,hl]
abbrev RoundCoastTangentTurn := exercise_11_15_round

theorem figure_11_16 (x y : ℝ) :
    ((x,y) ∈ Level (fun p => (p.2^2-p.1^2)/2) 0 ↔ y = x ∨ y = -x) ∧
    (x ≠ 0 → (0:ℝ) < x^2/2 ∧ (0-x^2)/2 < 0) := by
  constructor
  · simp [Level,p229_l09,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]
  · intro hx; constructor <;> nlinarith [sq_pos_of_ne_zero hx]
abbrev CrossingSaddleLevel := figure_11_16

theorem p237_l15 (v : C(ℂ,ℂ)) (c a : Chain (Edge v)) :
    windingChain v (c+a-a) = windingChain v c := by rw [add_sub_cancel_right]
abbrev CancelBothBanks := p237_l15

theorem p237_l20 (v : C(ℂ,ℂ)) {m j : ℕ} (outer : Chain (Edge v))
    (inner : Fin m → Chain (Edge v))
    (tiles : Fin j → Chain (Edge v)) (ht : ∀ i, Patch v (tiles i))
    (he : outer - ∑ i, inner i = ∑ i, tiles i) :
    windingChain v outer = ∑ i, windingChain v (inner i) := by
  rw [← sub_eq_zero,← map_sum,← map_sub,he,map_sum]
  exact sum_eq_zero fun i _ => patch_zero v _ (ht i)
abbrev CutDiscIndexSum := p237_l20

theorem p238_l12 (peaks pits passes : ℕ)
    (i : Fin peaks ⊕ Fin pits ⊕ Fin passes → ℤ)
    (hp : ∀ a, i (.inl a) = 1) (hq : ∀ a, i (.inr (.inl a)) = 1)
    (hr : ∀ a, i (.inr (.inr a)) = -1) (hs : ∑ a, i a = 1) :
    (peaks : ℤ) + pits - passes = 1 := by
  simp [Fintype.sum_sum_type,hp,hq,hr] at hs
  omega
abbrev IslandIndexArithmetic := p238_l12

theorem exercise_11_17_fill (peaks pits passes lakes : ℕ)
    (h : (peaks : ℤ) + (pits + lakes : ℕ) - passes = 1) :
    (peaks : ℤ) + pits - passes + lakes = 1 := by omega
abbrev FillEachLakeByAPit := exercise_11_17_fill

def twoPeaks (p : XY) := 2 - (p.1^2-1)^2 - p.2^2
def tiltedRim (p : XY) := 100 - (p.1^2+p.2^2-7)^2 + 24*p.1

theorem exercise_11_16_1 (x y : ℝ) :
    twoPeaks (x,y) ≤ 2 ∧
    (twoPeaks (x,y) = 2 ↔ (x = 1 ∨ x = -1) ∧ y = 0) ∧
    (Critical (LevelField twoPeaks) (x,y) ↔ (x = 0 ∨ x = 1 ∨ x = -1) ∧ y = 0) ∧
    (0 < |x| → |x| < 1 → twoPeaks (x,0) > twoPeaks (0,0)) ∧
    (y ≠ 0 → twoPeaks (0,y) < twoPeaks (0,0)) := by
  have hd : Induces twoPeaks (fun p => (-2*p.2,4*p.1*(p.1^2-1))) := by
    apply build (by unfold twoPeaks; fun_prop)
    · intro a b
      exact ((((((hasDerivAt_id' a).pow 2).sub_const 1).pow 2).const_sub 2).sub_const
        (b^2)).congr_deriv (by dsimp; ring)
    · intro a b
      exact (((hasDerivAt_id' b).pow 2).const_sub (2-(a^2-1)^2)).congr_deriv (by dsimp; ring)
  have hr : x^2 - 1 = 0 ↔ x = 1 ∨ x = -1 := by
    simpa [sub_eq_zero] using (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := (1:ℝ)))
  rw [hd.2, ← hr]
  simp only [twoPeaks, Critical, definition_11_2, Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  refine ⟨by nlinarith [sq_nonneg (x^2-1)],?_,?_,?_,?_⟩
  · constructor
    · intro h; constructor <;> nlinarith [sq_nonneg (x^2-1),sq_nonneg y]
    · rintro ⟨hx,hy⟩; rw [hx,hy]; norm_num
  · simp [mul_eq_zero, and_comm,hr,or_assoc]
  · intro hx h
    have hu : x^2 < 1 := by simpa using (sq_lt_sq.mpr (by simpa using h : |x| < |(1:ℝ)|))
    have hl : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hx)
    nlinarith
  · intro hy; nlinarith [sq_pos_of_ne_zero hy]
abbrev DoublePeakHeightMap := exercise_11_16_1

theorem exercise_11_16_2_critical (x y : ℝ) :
    Critical (LevelField tiltedRim) (x,y) ↔
      (x = -2 ∨ x = -1 ∨ x = 3) ∧ y = 0 := by
  have hd : Induces tiltedRim (fun p =>
      (-4*p.2*(p.1^2+p.2^2-7),4*p.1*(p.1^2+p.2^2-7)-24)) := by
    apply build (by unfold tiltedRim; fun_prop)
    · intro a b
      exact (((((((hasDerivAt_id' a).pow 2).add_const (b^2)).sub_const 7).pow 2).const_sub
        100).add ((hasDerivAt_id' a).const_mul 24)).congr_deriv (by dsimp; ring)
    · intro a b
      exact (((((((hasDerivAt_id' b).pow 2).const_add (a^2)).sub_const 7).pow 2).const_sub
        100).add_const (24*a)).congr_deriv (by dsimp; ring)
  rw [hd.2]
  simp only [Critical,definition_11_2,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  constructor
  · rintro ⟨h,k⟩
    have hy : y = 0 := by
      rcases mul_eq_zero.mp h with hu|hu
      · linarith
      · rw [hu] at k; norm_num at k
    subst y
    have he : (x+2)*((x+1)*(x-3)) = 0 := by linarith
    rw [mul_eq_zero,mul_eq_zero] at he
    exact ⟨by rcases he with h'|(h'|h') <;> first | left; linarith | right; left; linarith |
      right; right; linarith,rfl⟩
  · rintro ⟨rfl|rfl|rfl,rfl⟩ <;> norm_num
abbrev TiltedCraterCriticalSet := exercise_11_16_2_critical

end
end Kinsey.TopologyOfSurfaces.Chapter11

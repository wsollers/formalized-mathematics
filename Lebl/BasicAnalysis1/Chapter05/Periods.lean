import Lebl.BasicAnalysis1.Chapter05.Sinc

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Filter Set
open scoped Topology

def cutAt (n : ℕ) := (n:ℝ)*(2*π)

theorem p220_l58 (n : ℕ) (h : 0 < n) :
    (∀ x ∈ Icc (cutAt n) (cutAt n+π),
      (cutAt n+π)⁻¹*sin x ≤ sinc x ∧ sinc x ≤ (cutAt n)⁻¹*sin x) ∧
    (∀ x ∈ Icc (cutAt n+π) (cutAt (n+1)),
      (cutAt n+π)⁻¹*sin x ≤ sinc x ∧ sinc x ≤ (cutAt (n+1))⁻¹*sin x) := by
  have p : 0 < cutAt n := by unfold cutAt; positivity
  constructor
  · intro x hx
    have k := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1)
      (show x-cutAt n ≤ π by linarith [hx.2])
    have j : 0 ≤ sin x := by
      simpa [cutAt] using k.trans_eq (sin_add_nat_mul_two_pi (x-cutAt n) n).symm
    have i := p.trans_le hx.1
    rw [sinc_of_ne_zero i.ne',div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_right (by simpa using one_div_le_one_div_of_le i hx.2) j,
      mul_le_mul_of_nonneg_right (by simpa using one_div_le_one_div_of_le p hx.1) j⟩
  intro x hx
  have c : cutAt (n+1) = cutAt n+2*π := by simp [cutAt,add_mul]
  have k := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1)
    (show x-(cutAt n+π) ≤ π by linarith [hx.2])
  have j : sin x ≤ 0 := by
    have t := sin_add_nat_mul_two_pi (x-(cutAt n+π)+π) n
    rw [show x-(cutAt n+π)+π+n*(2*π) = x by unfold cutAt; ring,sin_add_pi] at t
    linarith
  have q : 0 < cutAt n+π := by positivity
  have i := q.trans_le hx.1
  rw [sinc_of_ne_zero i.ne',div_eq_inv_mul]
  exact ⟨mul_le_mul_of_nonpos_right (by simpa using one_div_le_one_div_of_le q hx.1) j,
    mul_le_mul_of_nonpos_right (by simpa using one_div_le_one_div_of_le i hx.2) j⟩
abbrev SineLobeComparisons := p220_l58

theorem p221_l11 (n : ℕ) (h : 0 < n) :
    (2/(cutAt n+π) ≤ area sinc (cutAt n) (cutAt n+π) ∧
      area sinc (cutAt n) (cutAt n+π) ≤ 2/cutAt n) ∧
    (-2/(cutAt n+π) ≤ area sinc (cutAt n+π) (cutAt (n+1)) ∧
      area sinc (cutAt n+π) (cutAt (n+1)) ≤ -2/cutAt (n+1)) := by
  have l : cutAt n ≤ cutAt n+π := le_add_of_nonneg_right pi_pos.le
  have r : cutAt n+π ≤ cutAt (n+1) := by unfold cutAt; push_cast; linarith [pi_pos]
  have v (m : ℕ) : cos (cutAt m) = 1 := by simpa [cutAt] using cos_add_nat_mul_two_pi 0 m
  have t {a b c d : ℝ} (e : a ≤ b)
      (w : ∀ x ∈ Icc a b, c⁻¹*sin x ≤ sinc x ∧ sinc x ≤ d⁻¹*sin x) :
      (cos a-cos b)/c ≤ area sinc a b ∧ area sinc a b ≤ (cos a-cos b)/d := by
    have i := lemma_5_2_7 e continuous_sin.continuousOn
    have j := lemma_5_2_7 e continuous_sinc.continuousOn
    have u := (i.scale c⁻¹).1.mono j fun _ hx => (w _ hx).1
    have z := j.mono (i.scale d⁻¹).1 fun _ hx => (w _ hx).2
    have k := everywhere continuous_sin (F := fun x => -cos x)
      (fun x => by simpa using! (hasDerivAt_cos x).neg) a b
    rw [(i.scale c⁻¹).2,k,neg_sub_neg] at u
    rw [(i.scale d⁻¹).2,k,neg_sub_neg] at z
    exact ⟨by rwa [div_eq_inv_mul],by rwa [div_eq_inv_mul]⟩
  obtain ⟨u,w⟩ := p220_l58 n h
  have m := t l u
  have k := t r w
  simpa only [cos_add_pi,v,show (1:ℝ)- -1 = 2 by norm_num,show (-1:ℝ)-1 = -2 by norm_num]
    using And.intro m k
abbrev SincHalfPeriodBounds := p221_l11

theorem p221_l42 (n : ℕ) (h : 0 < n) :
    0 ≤ area sinc (cutAt n) (cutAt (n+1)) ∧
      area sinc (cutAt n) (cutAt (n+1)) ≤ 1/(π*n*(n+1)) := by
  have l : cutAt n ≤ cutAt n+π := le_add_of_nonneg_right pi_pos.le
  have r : cutAt n+π ≤ cutAt (n+1) := by unfold cutAt; push_cast; linarith [pi_pos]
  rw [(proposition_5_2_2 l r).2 (lemma_5_2_7 (l.trans r) continuous_sinc.continuousOn)]
  obtain ⟨⟨u,v⟩,⟨w,z⟩⟩ := p221_l11 n h
  have i : 2/cutAt n + -2/cutAt (n+1) = 1/(π*n*(n+1)) := by
    unfold cutAt; push_cast; field_simp; ring
  rw [neg_div] at w
  constructor <;> linarith
abbrev PairedLobeEstimate := p221_l42

theorem p221_l88 (k : ℕ) :
    area sinc (2*π) (cutAt (k+1)) =
      ∑ n ∈ Finset.range k, area sinc (cutAt (n+1)) (cutAt (n+2)) ∧
    area sinc (2*π) (cutAt (k+1)) ≤ (1-1/((k:ℝ)+1))/π := by
  induction k with
  | zero => simp [cutAt,(point sinc _).2]
  | succ k ih =>
    have l : 2*π ≤ cutAt (k+1) := by
      unfold cutAt; push_cast; nlinarith [pi_pos,mul_nonneg (Nat.cast_nonneg k) pi_pos.le]
    have r : cutAt (k+1) ≤ cutAt (k+2) := by
      unfold cutAt; push_cast; nlinarith [pi_pos]
    rw [(proposition_5_2_2 l r).2 (lemma_5_2_7 (l.trans r) continuous_sinc.continuousOn),
      Finset.sum_range_succ]
    refine ⟨by rw [ih.1],?_⟩
    apply (add_le_add ih.2 (p221_l42 (k+1) (by omega)).2).trans
    push_cast
    apply le_of_eq
    field_simp; ring
abbrev SincPeriodPrefixes := p221_l88

theorem p221_l109 : ∃ L, HasTail sinc (2*π) L ∧ L ≤ 1/π ∧
    Tendsto (fun k => area sinc (2*π) (cutAt (k+1))) atTop (𝓝 L) := by
  obtain ⟨L,t⟩ := p222_l49
  have w : Tendsto (fun k => cutAt (k+1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity)
  refine ⟨L,t,le_of_tendsto (t.2.comp w) ?_,t.2.comp w⟩
  exact Eventually.of_forall fun k => (p221_l88 k).2.trans (div_le_div_of_nonneg_right
    (sub_le_self _ (by positivity)) pi_pos.le)
abbrev SincLimitUpperBound := p221_l109

def completePeriods (x : ℝ) := ⌊x/(2*π)⌋₊

theorem p222_l29 : Tendsto completePeriods atTop atTop ∧
    (∀ x ≥ 0, cutAt (completePeriods x) ≤ x ∧ x < cutAt (completePeriods x+1)) ∧
    Tendsto (fun x => area sinc (cutAt (completePeriods x)) x) atTop (𝓝 0) := by
  have p : 0 < 2*π := by positivity
  have t : Tendsto completePeriods atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const p)
  have w (x : ℝ) (h : 0 ≤ x) : cutAt (completePeriods x) ≤ x ∧ x < cutAt (completePeriods x+1) := by
    unfold cutAt completePeriods
    rw [Nat.cast_succ]
    exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg h p.le)),
      (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩
  refine ⟨t,w,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp t)
  filter_upwards [eventually_ge_atTop (0:ℝ),t.eventually (eventually_gt_atTop 0)] with x hx i
  rw [sub_zero,Real.norm_eq_abs]
  obtain ⟨l,r⟩ := w x hx
  unfold cutAt at l r ⊢
  rw [Nat.cast_succ] at r
  simpa only [Function.comp_apply,cutAt,mul_left_comm,mul_assoc,mul_comm] using!
    p222_l03 (completePeriods x) i x (by linarith) (by linarith)
abbrev VanishingLastPeriod := p222_l29

end Lebl.BasicAnalysis1.Chapter05

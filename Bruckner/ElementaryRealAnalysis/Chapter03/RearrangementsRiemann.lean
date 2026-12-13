import Bruckner.ElementaryRealAnalysis.Chapter03.RearrangementsGreedy
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-! §3.7.2 and Exercises 3.7.13–14. The targets are finite even when their
limits are infinite. On an ascent the upper target stays fixed, and dually
on a descent. This also works if the two targets occasionally coincide. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Rearrange
open scoped Topology Classical

namespace Rearrange

private theorem approximate (x : EReal) :
    ∃ t : ℕ → ℝ, Tendsto (fun n => (t n : EReal)) atTop (𝓝 x) := by
  cases x with
  | bot => exact ⟨fun n => -(n : ℝ), EReal.tendsto_coe_nhds_bot_iff.mpr
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)⟩
  | coe x => exact ⟨fun _ => x, tendsto_const_nhds⟩
  | top => exact ⟨fun n => (n : ℝ), EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop⟩

noncomputable abbrev level (A B : ℕ → ℝ) (p q : ℕ) (d : Prop) := if d then B q else A p

theorem traceLimits {a A B : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (w : Merge a (level A B)) {α β : EReal} (hab : α ≤ β)
    (hA : Tendsto (fun n => (A n : EReal)) atTop (𝓝 α))
    (hB : Tendsto (fun n => (B n : EReal)) atTop (𝓝 β)) :
    liminf (fun n => (sums (a ∘ w.σ) n : EReal)) atTop = α ∧
    limsup (fun n => (sums (a ∘ w.σ) n : EReal)) atTop = β := by
  let S := sums (a ∘ w.σ)
  have step (n : ℕ) : S (n + 1) = S n + a (w.σ n) := sum_range_succ _ _
  have small : Tendsto (fun n => a (w.σ n)) atTop (𝓝 0) :=
    ha.comp w.σ.injective.nat_tendsto_atTop
  have aT : Tendsto (fun n => (A (w.p n) : EReal)) atTop (𝓝 α) := hA.comp w.pt
  have bT : Tendsto (fun n => (B (w.q n) : EReal)) atTop (𝓝 β) := hB.comp w.qt
  have below (n : ℕ) (hd : w.d (n + 1)) : S n ≤ level A B (w.p n) (w.q n) (w.d n) :=
    (w.rule n).mp hd
  have above (n : ℕ) (hd : ¬w.d (n + 1)) : level A B (w.p n) (w.q n) (w.d n) < S n :=
    lt_of_not_ge (mt (w.rule n).mpr hd)
  constructor
  · apply le_antisymm
    · by_contra! h
      obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((aT.eventually (gt_mem_nhds hc)).and (eventually_lt_of_lt_liminf hc'))
      obtain ⟨n, hn, hd, he⟩ := w.lower N
      have hs := below n he
      rw [level, if_neg hd] at hs
      exact (not_lt_of_ge (EReal.coe_le_coe hs)) ((hN n hn).1.trans (hN n hn).2)
    · by_contra! h
      obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp hc'
      have hcb := EReal.coe_lt_coe_iff.mp hb
      have ev : ∀ᶠ n in atTop, b < level A B (w.p n) (w.q n) (w.d n) ∧
          c - b < a (w.σ n) := by
        filter_upwards [aT.eventually (lt_mem_nhds hb'), bT.eventually (lt_mem_nhds (hb'.trans_le hab)),
          small.eventually (lt_mem_nhds (sub_neg.mpr hcb))] with n h₁ h₂ h₃
        refine ⟨?_, h₃⟩
        unfold level
        split
        · exact EReal.coe_lt_coe_iff.mp h₂
        · exact EReal.coe_lt_coe_iff.mp h₁
      obtain ⟨N, hN⟩ := eventually_atTop.mp ev
      obtain ⟨m, hm, _, hd⟩ := w.upper N
      have reset (n : ℕ) (hn : N ≤ n) (he : ¬w.d (n + 1)) : c ≤ S (n + 1) := by
        rw [step]
        linarith [(hN n hn).1, (hN n hn).2, above n he]
      apply (not_le_of_gt hc)
      rw [liminf_eq]
      apply le_sSup
      refine eventually_atTop.mpr ⟨m + 1, fun n hn => EReal.coe_le_coe ?_⟩
      change c ≤ S n
      induction n, hn using Nat.le_induction with
      | base => exact reset m hm hd
      | succ n hn ih =>
        by_cases he : w.d (n + 1)
        · rw [step]; exact ih.trans (le_add_of_nonneg_right (w.up n he).le)
        · exact reset n (by omega) he
  · apply le_antisymm
    · by_contra! h
      obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp hc
      have hbc := EReal.coe_lt_coe_iff.mp hb'
      have ev : ∀ᶠ n in atTop, level A B (w.p n) (w.q n) (w.d n) < b ∧
          a (w.σ n) < c - b := by
        filter_upwards [aT.eventually (gt_mem_nhds (hab.trans_lt hb)), bT.eventually (gt_mem_nhds hb),
          small.eventually (gt_mem_nhds (sub_pos.mpr hbc))] with n h₁ h₂ h₃
        refine ⟨?_, h₃⟩
        unfold level
        split
        · exact EReal.coe_lt_coe_iff.mp h₂
        · exact EReal.coe_lt_coe_iff.mp h₁
      obtain ⟨N, hN⟩ := eventually_atTop.mp ev
      obtain ⟨m, hm, _, hd⟩ := w.lower N
      have reset (n : ℕ) (hn : N ≤ n) (he : w.d (n + 1)) : S (n + 1) ≤ c := by
        rw [step]
        linarith [(hN n hn).1, (hN n hn).2, below n he]
      apply (not_le_of_gt hc')
      rw [limsup_eq]
      apply sInf_le
      refine eventually_atTop.mpr ⟨m + 1, fun n hn => EReal.coe_le_coe ?_⟩
      change S n ≤ c
      induction n, hn using Nat.le_induction with
      | base => exact reset m hm hd
      | succ n hn ih =>
        by_cases he : w.d (n + 1)
        · exact reset n (by omega) he
        · rw [step]; exact (add_le_of_nonpos_right (w.down n he).2).trans ih
    · by_contra! h
      obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((eventually_lt_of_limsup_lt hc).and (bT.eventually (lt_mem_nhds hc')))
      obtain ⟨n, hn, hd, he⟩ := w.upper N
      have hs := above n he
      rw [level, if_pos hd] at hs
      exact (not_lt_of_ge (EReal.coe_le_coe hs.le)) ((hN n hn).1.trans (hN n hn).2)

theorem twoLevels {a : ℕ → ℝ} (hp : ¬ Summable (pos a)) (hq : ¬ Summable (neg a))
    (A B : ℕ → ℝ) : Nonempty (Merge a (level A B)) := by
  exact merge hp hq (level A B) (fun j => ⟨B j, by simp [level]⟩)
    (fun i => ⟨A i, by simp [level]⟩)

end Rearrange

theorem exercise_3_7_14 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) (α β : EReal) (hab : α ≤ β) :
    ∃ σ : Equiv.Perm ℕ, liminf (fun n => (sums (a ∘ σ) n : EReal)) atTop = α ∧
      limsup (fun n => (sums (a ∘ σ) n : EReal)) atTop = β := by
  obtain ⟨hp, hq, ht⟩ := p198_l27 h hn
  obtain ⟨A, hA⟩ := Rearrange.approximate α
  obtain ⟨B, hB⟩ := Rearrange.approximate β
  obtain ⟨w⟩ := twoLevels hp hq A B
  exact ⟨w.σ, traceLimits ht w hab hA hB⟩

abbrev PrescribeLowerAndUpperLimits := @exercise_3_7_14

/-- Note 60. Both queues keep their internal order. At equality take a
positive term; above the target take the next nonpositive one immediately. -/
theorem note_60 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) (y : ℝ) :
    ∃ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) y ∧
      (∀ n, a (σ n) ≤ 0 ↔ y < sums (a ∘ σ) n) ∧
      (∀ i j, i < j → (0 < a (σ i) ↔ 0 < a (σ j)) → σ i < σ j) := by
  obtain ⟨hp, hq, ht⟩ := p198_l27 h hn
  obtain ⟨w⟩ := twoLevels hp hq (fun _ => y) (fun _ => y)
  obtain ⟨hi, hs⟩ := traceLimits ht w (le_refl (y : EReal)) tendsto_const_nhds tendsto_const_nhds
  have sg (n : ℕ) : 0 < a (w.σ n) ↔ w.d (n + 1) := by
    exact ⟨fun hp => by_contra fun he => (not_lt.mpr (w.down n he).2) hp, w.up n⟩
  refine ⟨w.σ, EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hi hs), ?_, ?_⟩
  · intro n
    rw [← not_lt, sg, w.rule, level, ite_self, not_le]
  · intro i j hij he
    exact w.ordered i j hij ((sg i).symm.trans (he.trans (sg j)))

abbrev FirstCrossingRule := @note_60

theorem exercise_3_7_13 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) (y : ℝ) :
    ∃ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) y := by
  obtain ⟨σ, hs, _⟩ := note_60 h hn y
  exact ⟨σ, hs⟩

abbrev PrescribeRearrangedSum := @exercise_3_7_13

theorem p199_l07 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) :
    Tendsto (a ∘ downIndex a) atTop (𝓝 0) ∧
    ∃ m : ℕ → ℕ, m 0 = 0 ∧ StrictMono m ∧ ∀ k,
      (2 : ℝ) ^ k < sums (a ∘ upIndex a) (m (k + 1)) - sums (a ∘ upIndex a) (m k) := by
  obtain ⟨hp, hq, ht⟩ := p198_l27 h hn
  obtain ⟨ipu, hu⟩ := Rearrange.enumerate (D := fun i => 0 < a i) hp
    (fun _ => le_max_right _ _) (fun _ hi => max_eq_right (le_of_not_gt hi))
  obtain ⟨ipd, _⟩ := Rearrange.enumerate (D := fun i => a i ≤ 0) hq
    (fun _ => le_max_right _ _) (fun _ hi => max_eq_right (neg_nonpos.mpr (lt_of_not_ge hi).le))
  have he : pos a ∘ upIndex a = a ∘ upIndex a :=
    funext fun k => max_eq_left (Nat.nth_mem_of_infinite ipu k).le
  change Tendsto (sums (pos a ∘ upIndex a)) atTop atTop at hu
  rw [he] at hu
  let P := sums (a ∘ upIndex a)
  have step (k i : ℕ) : ∃ j, i < j ∧ (2 : ℝ) ^ k < P j - P i := by
    obtain ⟨j, hij, hj⟩ := ((eventually_gt_atTop i).and
      (hu.eventually (eventually_gt_atTop ((2 : ℝ) ^ k + P i)))).exists
    exact ⟨j, hij, lt_sub_iff_add_lt.mpr hj⟩
  let m := Nat.rec (motive := fun _ => ℕ) 0 (fun k i => Classical.choose (step k i))
  exact ⟨ht.comp (Nat.nth_injective ipd).nat_tendsto_atTop, m, rfl,
    strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (step k (m k))).1,
    fun k => (Classical.choose_spec (step k (m k))).2⟩

abbrev ExponentiallyLargePositiveBlocks := @p199_l07

theorem theorem_3_49 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) :
    ConditionallyConvergent a ∧ (∃ σ : Equiv.Perm ℕ, Tendsto (sums (a ∘ σ)) atTop atTop) ∧
      ∀ y : ℝ, ∃ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) y := by
  obtain ⟨hp, hq, _⟩ := p198_l27 h hn
  obtain ⟨σ, hs⟩ := toTop hp hq
  refine ⟨⟨⟨x, h⟩, ?_⟩, ⟨σ, hs⟩, exercise_3_7_13 h hn⟩
  rintro ⟨y, hy⟩
  exact not_tendsto_atTop_of_tendsto_nhds (hy σ) hs

abbrev RiemannRearrangement := @theorem_3_49

theorem p196_l26 (a : ℕ → ℝ) :
    UnconditionallyConvergent a ↔ ∃ t, OrderedSum (fun n => |a n|) t := by
  refine ⟨fun hu => ?_, theorem_3_48⟩
  by_contra hn
  obtain ⟨x, hx⟩ := hu
  have h : OrderedSum a x := hx (Equiv.refl ℕ)
  exact (theorem_3_49 h hn).1.2 ⟨x, hx⟩

abbrev UnconditionalIffAbsolute := p196_l26

theorem p198_l13 (a : ℕ → ℝ) :
    ConditionallyConvergent a ↔ (∃ x, OrderedSum a x) ∧ ¬ ∃ t, OrderedSum (fun n => |a n|) t := by
  unfold ConditionallyConvergent p196_l21
  rw [p196_l26]

abbrev ConditionalIffNonabsolute := p198_l13

theorem p196_l23 {a : ℕ → ℝ} (h : ConditionallyConvergent a) :
    (∃ σ : Equiv.Perm ℕ, Tendsto (sums (a ∘ σ)) atTop atTop) ∧
    ∀ y : ℝ, ∃ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) y := by
  obtain ⟨⟨_, hx⟩, hn⟩ := (p198_l13 a).mp h
  exact (theorem_3_49 hx hn).2

abbrev ConditionalSeriesCanTargetAnySum := @p196_l23

theorem p198_l06 {a : ℕ → ℝ} (h : ConditionallyConvergent a) {x : ℝ} (hx : OrderedSum a x) :
    (∃ σ : Equiv.Perm ℕ, ¬ ∃ y, OrderedSum (a ∘ σ) y) ∧
    (∃ σ : Equiv.Perm ℕ, ∃ y, OrderedSum (a ∘ σ) y ∧ y ≠ x) := by
  obtain ⟨_, ⟨σ, hs⟩, ht⟩ := theorem_3_49 hx ((p198_l13 a).mp h).2
  obtain ⟨τ, hu⟩ := ht (x + 1)
  exact ⟨⟨σ, fun ⟨_, hy⟩ => not_tendsto_atTop_of_tendsto_nhds hy hs⟩,
    ⟨τ, x + 1, hu, by linarith⟩⟩

abbrev BothKindsOfRearrangement := @p198_l06

end Bruckner.ElementaryRealAnalysis.Chapter03

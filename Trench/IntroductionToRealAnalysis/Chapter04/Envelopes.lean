import Trench.IntroductionToRealAnalysis.Chapter04.Computations
import Trench.IntroductionToRealAnalysis.Chapter02.Expansions
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Lebl.BasicAnalysis1.Chapter02
open Filter Set Real
open scoped Topology
variable {x y : ℕ → ℝ} {a b r : ℝ} {s t : EReal}

lemma highSpec (x : ℕ → ℝ) (L : ℝ) : eHigh x = L ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    (∀ n ≥ N, x n < L+ε) ∧ {n | N ≤ n ∧ L-ε < x n}.Infinite := by
  have coe {n : ℕ} {q : ℝ} : liftSeq x n < q ↔ x n < q := EReal.coe_lt_coe_iff
  have coe' {n : ℕ} {q : ℝ} : (q:EReal) < liftSeq x n ↔ q < x n := EReal.coe_lt_coe_iff
  refine ⟨fun h ε p => ?_,fun h => le_antisymm ?_ ?_⟩
  · obtain ⟨N,g⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (u := liftSeq x) (f := atTop)
      (show eHigh x < ((L+ε:ℝ):EReal) by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith)))
    have k := frequently_lt_of_lt_limsup (u := liftSeq x) (f := atTop) (by isBoundedDefault)
      (show ((L-ε:ℝ):EReal) < eHigh x by rw [h]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    exact ⟨N,fun n hn => coe.mp (g n hn),Nat.frequently_atTop_iff_infinite.mp
      ((k.and_eventually (eventually_ge_atTop N)).mono fun n hn => ⟨hn.2,coe'.mp hn.1⟩)⟩
  · refine EReal.le_of_forall_lt_iff_le.mp fun q hq => ?_
    obtain ⟨N,g,_⟩ := h (q-L) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hq))
    exact limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N,fun n hn =>
      (coe.mpr (by linarith [g n hn])).le⟩)
  · refine EReal.ge_of_forall_gt_iff_ge.mp fun q hq => ?_
    obtain ⟨N,_,g⟩ := h (L-q) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hq))
    exact le_limsup_of_frequently_le ((Nat.frequently_atTop_iff_infinite.mpr g).mono fun n hn =>
      (coe'.mpr (by linarith [hn.2])).le) (by isBoundedDefault)

-- @198:32-59 InfiniteExtremeCases
theorem definition_4_1_10 (x : ℕ → ℝ) :
    (eHigh x = ⊤ ↔ ¬ BddAbove (range x)) ∧ (eHigh x = ⊥ ↔ Tendsto x atTop atBot) ∧
    (eLow x = ⊥ ↔ ¬ BddBelow (range x)) ∧ (eLow x = ⊤ ↔ Tendsto x atTop atTop) := by
  have top : eHigh x = ⊤ ↔ ¬ BddAbove (range x) := by
    refine ⟨fun h ⟨b,hb⟩ => ?_,fun h => by_contra fun ne => ?_⟩
    · exact (EReal.coe_lt_top b).not_ge (h ▸ limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hb ⟨n,rfl⟩)))
    · obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr ne)
      exact h (isBoundedUnder_of_eventually_le (u := x) (a := b)
        ((eventually_lt_of_limsup_lt hb).mono fun _ hn =>
          (EReal.coe_lt_coe_iff.mp hn).le)).bddAbove_range
  have bot : eLow x = ⊥ ↔ ¬ BddBelow (range x) := by
    refine ⟨fun h ⟨b,hb⟩ => ?_,fun h => by_contra fun ne => ?_⟩
    · exact (EReal.bot_lt_coe b).not_ge (h ▸ le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hb ⟨n,rfl⟩)))
    · obtain ⟨b,_,hb⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr ne)
      exact h (isBoundedUnder_of_eventually_ge (u := x) (a := b)
        ((eventually_lt_of_lt_liminf hb).mono fun _ hn =>
          (EReal.coe_lt_coe_iff.mp hn).le)).bddBelow_range
  have le : eLow x ≤ eHigh x := liminf_le_limsup
  refine ⟨top,?_,bot,?_⟩
  · rw [← EReal.tendsto_coe_nhds_bot_iff]
    exact ⟨fun h => tendsto_of_liminf_eq_limsup (le_bot_iff.mp (le.trans h.le)) h,
      fun h => h.limsup_eq⟩
  · rw [← EReal.tendsto_coe_nhds_top_iff]
    exact ⟨fun h => tendsto_of_liminf_eq_limsup h (top_le_iff.mp (h.ge.trans le)),
      fun h => h.liminf_eq⟩

-- @197:34-198:31 UpperEnvelopeCharacterization
theorem theorem_4_1_9_a (u : BddAbove (range x)) (v : ¬ Tendsto x atTop atBot) :
    ∃! L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      (∀ n ≥ N, x n < L+ε) ∧ {n | N ≤ n ∧ L-ε < x n}.Infinite := by
  simp_rw [← highSpec]
  have p : eHigh x ≠ ⊤ := fun e => (definition_4_1_10 x).1.mp e u
  have q : eHigh x ≠ ⊥ := mt (definition_4_1_10 x).2.1.mp v
  exact ⟨_,(EReal.coe_toReal p q).symm,fun _ h => EReal.coe_injective
    (h.symm.trans (EReal.coe_toReal p q).symm)⟩

-- @197:34-198:31 LowerEnvelopeCharacterization
theorem theorem_4_1_9_b (u : BddBelow (range x)) (v : ¬ Tendsto x atTop atTop) :
    ∃! L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      (∀ n ≥ N, L-ε < x n) ∧ {n | N ≤ n ∧ x n < L+ε}.Infinite := by
  obtain ⟨l,h⟩ := u
  obtain ⟨L,P,U⟩ := theorem_4_1_9_a (x := fun n => -x n)
    ⟨-l,by rintro _ ⟨n,rfl⟩; exact neg_le_neg (h ⟨n,rfl⟩)⟩
    (fun e => v (by simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp e))
  refine ⟨-L,fun ε p => ?_,fun z H => ?_⟩
  · obtain ⟨N,g,k⟩ := P ε p
    exact ⟨N,fun n hn => by linarith [g n hn],k.mono fun n hn => ⟨hn.1,by linarith [hn.2]⟩⟩
  · apply neg_eq_iff_eq_neg.mp
    apply U
    intro ε p
    obtain ⟨N,g,k⟩ := H ε p
    exact ⟨N,fun n hn => by linarith [g n hn],k.mono fun n hn => ⟨hn.1,by linarith [hn.2]⟩⟩

-- @197:51-198:7 MonotoneTailEnvelopes
abbrev p197_l51 := proposition_2_3_13
-- @198:60-199:8 OrderedUniqueTailLimits
theorem theorem_4_1_11 (x : ℕ → ℝ) :
    (∃! z, Tendsto (eUpper x) atTop (𝓝 z)) ∧
    (∃! z, Tendsto (eLower x) atTop (𝓝 z)) ∧ eLow x ≤ eHigh x := by
  obtain ⟨_,_,p,q⟩ := proposition_2_3_13 x
  exact ⟨⟨_,p,fun _ h => tendsto_nhds_unique h p⟩,
    ⟨_,q,fun _ h => tendsto_nhds_unique h q⟩,liminf_le_limsup⟩
-- @199:64-82 EqualEnvelopesCriterion
theorem theorem_4_1_12 : Tendsto (liftSeq x) atTop (𝓝 s) ↔ eHigh x = s ∧ eLow x = s :=
  ⟨fun h => ⟨h.limsup_eq,h.liminf_eq⟩,fun h => tendsto_of_liminf_eq_limsup h.2 h.1⟩

-- @203:14-16 SequenceScaling
theorem exercise_4_1_15 (h : Lim x a) (b : ℝ) : Lim (fun n => b*x n) (b*a) := h.const_mul _
-- @203:17-19 ScalingInfiniteLimits
theorem exercise_4_1_16 (h : Tendsto (liftSeq x) atTop (𝓝 s)) (p : a ≠ 0) :
    Tendsto (liftSeq (fun n => a*x n)) atTop (𝓝 ((a:EReal)*s)) := by
  unfold liftSeq
  simpa [liftSeq] using EReal.Tendsto.mul (tendsto_const_nhds (x := (a:EReal))) h
    (.inl (by simpa)) (.inl (by simpa)) (.inl (by simp)) (.inl (by simp))
-- @203:20-26 SumAndDifference
theorem exercise_4_1_17 (u : Lim x a) (v : Lim y b) : Lim (x+y) (a+b) ∧ Lim (x-y) (a-b) :=
  ⟨u.add v,u.sub v⟩
-- @203:27-32 ExtendedAddition
theorem exercise_4_1_18 {u v : ℕ → EReal} (p : Tendsto u atTop (𝓝 s)) (q : Tendsto v atTop (𝓝 t))
    (c : s ≠ ⊤ ∨ t ≠ ⊥) (d : s ≠ ⊥ ∨ t ≠ ⊤) : Tendsto (u+v) atTop (𝓝 (s+t)) :=
  (EReal.continuousAt_add (p := (s,t)) c d).tendsto.comp (p.prodMk_nhds q)
-- @203:33-36 EventualRelativeSign
theorem exercise_4_1_19 (u : Lim x a) (p : a ≠ 0) (q : r ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, (0 < a → r*a < x n) ∧ (a < 0 → x n < r*a) ∧ r*|a| < |x n| := by
  rcases p.lt_or_gt with h|h
  · filter_upwards [u.eventually (gt_mem_nhds (show a < r*a by nlinarith [q.2]))] with n g
    exact ⟨fun k => (h.not_ge k.le).elim,fun _ => g,by
      rw [abs_of_neg h]; linarith [neg_le_abs (x n)]⟩
  · filter_upwards [u.eventually (lt_mem_nhds (show r*a < a by nlinarith [q.2]))] with n g
    exact ⟨fun _ => g,fun k => (h.not_ge k.le).elim,by
      rw [abs_of_pos h]; exact g.trans_le (le_abs_self _)⟩
-- @203:37-46 InvertRelativeError
theorem exercise_4_1_20 (nz : ∀ᶠ n in atTop, x n+a ≠ 0)
    (h : Lim (fun n => (x n-a)/(x n+a)) 0) : Lim x a := by
  have t := ((h.const_add 1).const_mul a).div (h.const_sub 1) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [nz,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n p q
  rw [Pi.div_apply, div_eq_iff (sub_pos.mpr q).ne']; field_simp; ring
-- @203:47-52 ExtendedMultiplication
abbrev exercise_4_1_21 := @EReal.Tendsto.mul

-- @203:53-63 QuotientByFiniteOrEscapingDenominator
theorem exercise_4_1_22 (u : Tendsto (liftSeq x) atTop (𝓝 s))
    (v : (b ≠ 0 ∧ Lim y b) ∨ (b = 0 ∧ (Tendsto y atTop atTop ∨ Tendsto y atTop atBot)))
    (c : s ≠ ⊥ ∨ b ≠ 0) (d : s ≠ ⊤ ∨ b ≠ 0) :
    (Tendsto (liftSeq (x/y)) atTop (𝓝 (s * ↑(b⁻¹))) ∧ ∀ᶠ n in atTop, y n ≠ 0) ∧
    (Lim (fun n => -reciprocal n) 0 ∧
      Tendsto (fun n => 1 / (-reciprocal n)) atTop atBot) := by
  have e : Lim (fun n => (y n)⁻¹) b⁻¹ ∧ ∀ᶠ n in atTop, y n ≠ 0 := by
    rcases v with ⟨p,h⟩|⟨rfl,h|h⟩
    · exact ⟨h.inv₀ p,h.eventually (isOpen_ne.mem_nhds p)⟩
    · rw [inv_zero]; exact ⟨tendsto_inv_atTop_zero.comp h,
        (h.eventually (eventually_gt_atTop 0)).mono fun _ z => z.ne'⟩
    · rw [inv_zero]; exact ⟨tendsto_inv_atBot_zero.comp h,
        (h.eventually (eventually_lt_atBot 0)).mono fun _ z => z.ne⟩
  refine ⟨⟨?_,e.2⟩,by simpa using example_2_1_4.neg,?_⟩
  · unfold liftSeq; simpa [liftSeq,div_eq_mul_inv] using EReal.Tendsto.mul u (EReal.tendsto_coe.mpr e.1)
      (.inr (by simp)) (.inr (by simp)) (by simpa) (by simpa)
  · simpa [reciprocal,Function.comp_def] using tendsto_neg_atTop_atBot.comp idxTop
-- @203:64-65 LowerEnvelopeProof
abbrev exercise_4_1_23 := @theorem_4_1_9_b

-- @204:21-25 NonzeroMagnitudeRequiresStableSign
theorem exercise_4_1_26 (u : Lim (fun n => |x n|) b) (p : b ≠ 0) (v : conv x) :
    (∀ᶠ n in atTop, x n < 0) ∨ (∀ᶠ n in atTop, 0 < x n) := by
  obtain ⟨a,t⟩ := v
  have d : a ≠ 0 := by rintro rfl; exact p (by simpa using tendsto_nhds_unique u t.abs)
  have e := exercise_4_1_19 t d (show 1/2 ∈ Ioo (0:ℝ) 1 by norm_num)
  rcases d.lt_or_gt with h|h
  · exact .inl (e.mono fun _ g => by linarith [g.2.1 h])
  · exact .inr (e.mono fun _ g => by linarith [g.1 h])
-- @204:26-28 SingleTailDiameterBoundsSequence
theorem exercise_4_1_27 (N : ℕ) (h : ∀ m ≥ N, ∀ n ≥ N, |x m-x n| < r) : bounded x := by
  have g : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n => |x n|) :=
    ⟨r+|x N|,(eventually_ge_atTop N).mono fun n hn => by
      change |x n| ≤ r+|x N|
      linarith [h n hn N le_rfl,abs_sub_abs_le_abs_sub (x n) (x N),le_abs_self (|x n|-|x N|)]⟩
  obtain ⟨c,hc⟩ := g.bddAbove_range
  exact ⟨c,fun n => hc ⟨n,rfl⟩⟩
-- @204:29-34 NegatedUpperEnvelope
abbrev exercise_4_1_28_a := @EReal.limsup_neg
-- @204:35-37 NegatedLowerEnvelope
abbrev exercise_4_1_28_b := @EReal.liminf_neg
-- @204:38-40 UpperSequenceEnvelopeSum
abbrev exercise_4_1_29_a := @EReal.limsup_add_le
-- @204:41-43 LowerSequenceEnvelopeSum
abbrev exercise_4_1_29_b := @EReal.le_liminf_add

section
variable {u v : ℕ → EReal}
-- @204:44-48 NonnegativeProductExtremes
theorem exercise_4_1_30_a (p : 0 ≤ᶠ[atTop] u) (q : 0 ≤ᶠ[atTop] v) :
    ((limsup u atTop ≠ 0 ∨ limsup v atTop ≠ ⊤) → (limsup u atTop ≠ ⊤ ∨ limsup v atTop ≠ 0) →
      limsup (u*v) atTop ≤ limsup u atTop * limsup v atTop) ∧
    liminf u atTop * liminf v atTop ≤ liminf (u*v) atTop :=
  ⟨EReal.limsup_mul_le p.frequently q,EReal.le_liminf_mul p q⟩
-- @204:49-52 MixedSignProductExtremes
theorem exercise_4_1_30_b (p : u ≤ᶠ[atTop] 0) (q : 0 ≤ᶠ[atTop] v) :
    limsup (u*v) atTop ≤ limsup u atTop * liminf v atTop ∧
    ((liminf u atTop ≠ 0 ∨ limsup v atTop ≠ ⊤) → (liminf u atTop ≠ ⊥ ∨ limsup v atTop ≠ 0) →
      liminf u atTop * limsup v atTop ≤ liminf (u*v) atTop) := by
  have h := exercise_4_1_30_a (u := -u) (p.mono fun n hn => EReal.neg_nonneg.mpr (show u n ≤ 0 from hn)) q
  simpa [neg_mul,EReal.limsup_neg,EReal.liminf_neg,EReal.neg_eq_top_iff,Ne] using h.symm
-- @204:53-58 PositiveLimitTimesNonnegative
theorem exercise_4_1_31_a (h : Tendsto u atTop (𝓝 s)) (p : 0 < s) (q : 0 ≤ᶠ[atTop] v) :
    ((s ≠ ⊤ ∨ limsup v atTop ≠ 0) → limsup (u*v) atTop = s*limsup v atTop) ∧
    ((s ≠ ⊤ ∨ liminf v atTop ≠ 0) → liminf (u*v) atTop = s*liminf v atTop) := by
  have r : 0 ≤ᶠ[atTop] u := (h.eventually (lt_mem_nhds p)).mono fun _ e => e.le
  constructor
  · intro e
    have l := EReal.le_limsup_mul q.frequently r
    have d := EReal.limsup_mul_le r.frequently q (Or.inl (by rw [h.limsup_eq]; exact p.ne'))
      (by rwa [h.limsup_eq])
    rw [h.limsup_eq] at d
    rw [h.liminf_eq,mul_comm,mul_comm v] at l
    exact le_antisymm d l
  · intro e
    have l := EReal.le_liminf_mul r q
    rw [h.liminf_eq] at l
    exact le_antisymm (by simpa [h.limsup_eq] using EReal.liminf_mul_le r q (.inl (by rw [h.limsup_eq]; exact p.ne')) (by rwa [h.limsup_eq])) l
-- @204:59-64 NegativeLimitTimesNonnegative
theorem exercise_4_1_31_b (h : Tendsto u atTop (𝓝 s)) (p : s < 0) (q : 0 ≤ᶠ[atTop] v) :
    ((s ≠ ⊥ ∨ liminf v atTop ≠ 0) → limsup (u*v) atTop = s*liminf v atTop) ∧
    ((s ≠ ⊥ ∨ limsup v atTop ≠ 0) → liminf (u*v) atTop = s*limsup v atTop) := by
  simpa [neg_mul,EReal.limsup_neg,EReal.liminf_neg,EReal.neg_eq_top_iff,Ne] using
    (exercise_4_1_31_a (u := -u) h.neg (EReal.neg_pos.mpr p) q).symm
end

-- @204:65-67 FiniteRangeStabilizes
theorem exercise_4_1_32 (t : Lim x a) (p : (range x).Finite) : ∀ᶠ n in atTop, x n = a := by
  filter_upwards [t.eventually ((p.diff (t := {a})).isClosed.isOpen_compl.mem_nhds
    (show a ∈ (range x \ {a})ᶜ by simp))] with n h
  by_contra e; exact h ⟨mem_range_self n,e⟩
-- @204:68-74 TwoTermAverageCauchy
theorem exercise_4_1_33 (s : ∀ n, x (n+2) = (x (n+1)+x n)/2) : conv x := by
  apply theorem_2_4_5.mp
  apply exercise_2_4_2 (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  intro i
  rw [s,show (x (i+1)+x i)/2-x (i+1) = -(1/2)*(x (i+1)-x i) by ring,abs_mul]
  norm_num
-- @204:75-80 CesaroSequenceLimit
abbrev exercise_4_1_34_a := @Filter.Tendsto.cesaro
-- @204:81-82 AlternatingBinaryMeans
theorem exercise_4_1_34_b :
    let z := fun i => (1-swing i)/2
    ¬conv z ∧ Lim (fun n => (n⁻¹:ℝ)*∑ i ∈ Finset.range n, z i) (1/2) := by
  intro z
  constructor
  · rintro ⟨l,t⟩
    exact example_2_1_5 ⟨_,((t.const_mul 2).const_sub 1).congr'
      (Eventually.of_forall fun i => by unfold z; ring)⟩
  · have e (n : ℕ) : ∑ i ∈ Finset.range n, z i = (n:ℝ)/2+(1-(-1:ℝ)^n)/4 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; unfold z swing; push_cast; rw [pow_succ]; ring
    apply exercise_4_1_2_b (t := invN)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e,show (n:ℝ)⁻¹*(n/2+(1-(-1:ℝ)^n)/4)-1/2 = ((1-(-1:ℝ)^n)/4)/n by
      field_simp; ring,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]; have g := abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])
    constructor <;> linarith

def shrink (a : ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (1-a/((i:ℝ)+1))

-- @205:3-22 DampedHarmonicProduct
theorem exercise_4_1_35_a (p : 0 < a) : Lim (shrink a) 0 := by
  let H := fun n => ∑ i ∈ Finset.range n, (1/((i:ℝ)+1))
  obtain ⟨N,hN⟩ := exists_nat_gt a
  let C := |shrink a N| / exp (-(H N*a))
  have e (n : ℕ) (hn : N ≤ n) : |shrink a n| ≤ C*exp (-(H n*a)) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_of_eq (div_mul_cancel₀ _ (exp_pos _).ne').symm
    | succ n h ih =>
      have u : a < (n:ℝ)+1 := by linarith [show (N:ℝ) ≤ n by exact_mod_cast h]
      have v := sub_pos.mpr ((div_lt_one (by positivity)).mpr u)
      rw [show shrink a (n+1) = shrink a n*(1-a/(n+1:ℝ)) by
        simp [shrink,Finset.prod_range_succ],abs_mul,abs_of_pos v,
        show -(H (n+1)*a) = -(H n*a) + -(a/(n+1:ℝ)) by
          unfold H; rw [Finset.sum_range_succ]; ring,exp_add,← mul_assoc]
      exact mul_le_mul ih (by linarith [add_one_le_exp (-(a/(n+1:ℝ)))]) v.le
        ((abs_nonneg _).trans ih)
  have t : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  apply exercise_4_1_2_b (y := fun n => C*exp (-(H n*a)))
  · filter_upwards [eventually_ge_atTop N] with n hn; simpa using e n hn
  · simpa only [mul_zero] using! (tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (t.atTop_mul_const p))).const_mul C

-- @205:23-39 BinomialCoefficientsDecay
theorem exercise_4_1_35_b (p : -1 < a) : Lim (Chapter02.p111_l03 a) 0 := by
  have e (n) : Chapter02.p111_l03 a n = (-1:ℝ)^n*shrink (a+1) n := by
    induction n with
    | zero => simp [Chapter02.p111_l03,shrink]
    | succ n ih =>
      unfold Chapter02.p111_l03 shrink at *
      rw [Finset.prod_range_succ,Finset.prod_range_succ,Nat.factorial_succ,pow_succ]
      push_cast; rw [show (-1:ℝ)^n * -1 * ((∏ i ∈ Finset.range n, (1-(a+1)/((i:ℝ)+1))) *
        (1-(a+1)/((n:ℝ)+1))) = (-1:ℝ)^n * (∏ i ∈ Finset.range n, (1-(a+1)/((i:ℝ)+1))) *
        (-(1-(a+1)/((n:ℝ)+1))) by ring,← ih]
      field_simp; ring
  apply exercise_4_1_2_b (y := fun n => |shrink (a+1) n|) (t := by
    simpa using! (exercise_4_1_35_a (show 0 < a+1 by linarith)).abs)
  filter_upwards with n; simp [e,abs_mul,abs_pow]

abbrev UpperEnvelopeCharacterization := @theorem_4_1_9_a -- 197:34-198:31
abbrev LowerEnvelopeCharacterization := @theorem_4_1_9_b -- 197:34-198:31
abbrev MonotoneTailEnvelopes := @p197_l51 -- 197:51-198:7
abbrev InfiniteExtremeCases := @definition_4_1_10 -- 198:32-59
abbrev OrderedUniqueTailLimits := @theorem_4_1_11 -- 198:60-199:8
abbrev EqualEnvelopesCriterion := @theorem_4_1_12 -- 199:64-82
abbrev SequenceScaling := @exercise_4_1_15 -- 203:14-16
abbrev ScalingInfiniteLimits := @exercise_4_1_16 -- 203:17-19
abbrev SumAndDifference := @exercise_4_1_17 -- 203:20-26
abbrev ExtendedAddition := @exercise_4_1_18 -- 203:27-32
abbrev EventualRelativeSign := @exercise_4_1_19 -- 203:33-36
abbrev InvertRelativeError := @exercise_4_1_20 -- 203:37-46
abbrev ExtendedMultiplication := @exercise_4_1_21 -- 203:47-52
abbrev QuotientByFiniteOrEscapingDenominator := @exercise_4_1_22 -- 203:53-63
abbrev LowerEnvelopeProof := @exercise_4_1_23 -- 203:64-65
abbrev NonzeroMagnitudeRequiresStableSign := @exercise_4_1_26 -- 204:21-25
abbrev SingleTailDiameterBoundsSequence := @exercise_4_1_27 -- 204:26-28
abbrev NegatedUpperEnvelope := @exercise_4_1_28_a -- 204:29-34
abbrev NegatedLowerEnvelope := @exercise_4_1_28_b -- 204:35-37
abbrev UpperSequenceEnvelopeSum := @exercise_4_1_29_a -- 204:38-40
abbrev LowerSequenceEnvelopeSum := @exercise_4_1_29_b -- 204:41-43
abbrev NonnegativeProductExtremes := @exercise_4_1_30_a -- 204:44-48
abbrev MixedSignProductExtremes := @exercise_4_1_30_b -- 204:49-52
abbrev PositiveLimitTimesNonnegative := @exercise_4_1_31_a -- 204:53-58
abbrev NegativeLimitTimesNonnegative := @exercise_4_1_31_b -- 204:59-64
abbrev FiniteRangeStabilizes := @exercise_4_1_32 -- 204:65-67
abbrev TwoTermAverageCauchy := @exercise_4_1_33 -- 204:68-74
abbrev CesaroSequenceLimit := @exercise_4_1_34_a -- 204:75-80
abbrev AlternatingBinaryMeans := @exercise_4_1_34_b -- 204:81-82
abbrev DampedHarmonicProduct := @exercise_4_1_35_a -- 205:3-22
abbrev BinomialCoefficientsDecay := @exercise_4_1_35_b -- 205:23-39

end Trench.IntroductionToRealAnalysis.Chapter04

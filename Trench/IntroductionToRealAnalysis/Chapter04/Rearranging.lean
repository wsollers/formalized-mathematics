import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Theorem 4.3.26: interleave the positive and the nonpositive terms of a series.

The state of the construction is the finite set `U` of positive indices already
used, the finite set `V` of nonpositive indices already used, and whether the
last step went up. While the sum climbs its target depends only on `V`; while it
falls the target depends only on `U`. A target therefore stays fixed until the
sum crosses it. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.Rearranging
open Filter Finset
open scoped Topology Classical

abbrev pos (a : ℕ → ℝ) (n : ℕ) : ℝ := max (a n) 0
abbrev neg (a : ℕ → ℝ) (n : ℕ) : ℝ := max (-a n) 0
abbrev sums (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, a k

theorem diff (a : ℕ → ℝ) : (fun n => pos a n - neg a n) = a := by
  ext n; rcases le_total (a n) 0 with h|h <;> simp [pos,neg,h]

theorem infinitePart {b : ℕ → ℝ} {Q : ℕ → Prop} (h : ¬Summable b) (z : ∀ i, ¬Q i → b i = 0) :
    {i | Q i}.Infinite := fun f =>
  h (summable_of_hasFiniteSupport (f.subset fun i hi => by_contra fun k => hi (z i k)))

/-- The least index with property `Q` that is not yet used. -/
def next (Q : ℕ → Prop) (U : Finset ℕ) : ℕ := sInf {i | Q i ∧ i ∉ U}

variable {Q : ℕ → Prop} {a b : ℕ → ℝ}

theorem next_mem (h : {i | Q i}.Infinite) (U : Finset ℕ) : Q (next Q U) ∧ next Q U ∉ U :=
  Nat.sInf_mem (s := {i | Q i ∧ i ∉ U}) (h.exists_notMem_finset U)

theorem fill (h : {i | Q i}.Infinite) {U : ℕ → Finset ℕ} {c : ℕ → Prop} (m : Monotone U)
    (s : ∀ n, c n → U (n+1) = insert (next Q (U n)) (U n)) (k : ∀ N, ∃ n ≥ N, c n)
    {i : ℕ} (q : Q i) : ∀ᶠ n in atTop, i ∈ U n := by
  by_contra v
  have w (n) : i ∉ U n := fun e => v (eventually_atTop.mpr ⟨n,fun _ p => m p e⟩)
  have grow (t : ℕ) : ∃ n, t ≤ (U n ∩ range (i+1)).card := by
    induction t with
    | zero => exact ⟨0,zero_le⟩
    | succ t ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,p,e⟩ := k n
      have l : next Q (U j) ∈ range (i+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (Nat.sInf_le ⟨q,w j⟩))
      refine ⟨j+1,?_⟩
      rw [s j e,insert_inter_of_mem l,card_insert_of_notMem fun e =>
        (next_mem h _).2 (mem_inter.mp e).1]
      exact Nat.succ_le_succ (hn.trans (card_le_card (inter_subset_inter_right (m p))))
  obtain ⟨n,p⟩ := grow (i+2)
  have := p.trans (card_le_card inter_subset_right)
  simp at this

theorem escape (p : ∀ i, 0 ≤ b i) (h : ¬Summable b) (z : ∀ i, ¬Q i → b i = 0)
    {U : ℕ → Finset ℕ} (e : ∀ i, Q i → ∀ᶠ n in atTop, i ∈ U n) (C : ℝ) :
    ∃ᶠ n in atTop, C < ∑ i ∈ U n, b i := by
  intro k
  refine h (summable_of_sum_le (c := C) p fun T => ?_)
  obtain ⟨n,u,v⟩ := (k.and ((eventually_all_finset (T.filter Q)).mpr
    fun i hi => e i (mem_filter.mp hi).2)).exists
  rw [← sum_filter_of_ne (p := Q) fun i _ hi => by_contra fun q => hi (z i q)]
  exact (sum_le_sum_of_subset_of_nonneg v fun i _ _ => p i).trans (not_lt.mp u)

/-- An interleaving of `a`. `up n` says that the last of the first `n` steps went up. -/
structure Path (a : ℕ → ℝ) (u l : Finset ℕ → ℝ) where
  σ : Equiv.Perm ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  up : ℕ → Prop
  cardU : Tendsto (fun n => (U n).card) atTop atTop
  cardV : Tendsto (fun n => (V n).card) atTop atTop
  ups : ∀ N, ∃ n ≥ N, up (n+1)
  downs : ∀ N, ∃ n ≥ N, ¬up (n+1)
  total : ∀ n, sums (a ∘ σ) n ≤ ∑ i ∈ U n, a i
  rule : ∀ n, up (n+1) ↔ sums (a ∘ σ) n ≤ if up n then u (V n) else l (U n)
  climb : ∀ n, up (n+1) → 0 < a (σ n)
  fall : ∀ n, ¬up (n+1) → σ n = next (fun i => a i ≤ 0) (V n) ∧ a (σ n) ≤ 0

theorem path (hp : ¬Summable (pos a)) (hq : ¬Summable (neg a)) (u l : Finset ℕ → ℝ) :
    Nonempty (Path a u l) := by
  let P := fun i => 0 < a i
  let N := fun i => a i ≤ 0
  have zp (i) (h : ¬P i) : pos a i = 0 := max_eq_right (not_lt.mp h)
  have zn (i) (h : ¬N i) : neg a i = 0 := max_eq_right (neg_nonpos.mpr (not_le.mp h).le)
  have ip := infinitePart hp zp
  have iq := infinitePart hq zn
  let T := fun w : Finset ℕ × Finset ℕ × Prop => if w.2.2 then u w.2.1 else l w.1
  let good := fun w : Finset ℕ × Finset ℕ × Prop => ∑ i ∈ w.1, a i + ∑ i ∈ w.2.1, a i ≤ T w
  let step := fun w : Finset ℕ × Finset ℕ × Prop =>
    if good w then (insert (next P w.1) w.1,w.2.1,True) else (w.1,insert (next N w.2.1) w.2.1,False)
  let W : ℕ → Finset ℕ × Finset ℕ × Prop := fun n => step^[n] (∅,∅,True)
  have W1 (n) : W (n+1) = step (W n) := Function.iterate_succ_apply' step n _
  let U := fun n => (W n).1
  let V := fun n => (W n).2.1
  let d := fun n => (W n).2.2
  have rule (n) : d (n+1) ↔ good (W n) := by
    simp only [d,W1,step]; split <;> simp [*]
  have Uu (n) (h : d (n+1)) : U (n+1) = insert (next P (U n)) (U n) ∧ V (n+1) = V n := by
    simp only [U,V,W1,step,if_pos ((rule n).mp h),and_self]
  have Ud (n) (h : ¬d (n+1)) : V (n+1) = insert (next N (V n)) (V n) ∧ U (n+1) = U n := by
    simp only [U,V,W1,step,if_neg (mt (rule n).mpr h),and_self]
  have mU : Monotone U := monotone_nat_of_le_succ fun n => by
    by_cases h : d (n+1)
    · rw [(Uu n h).1]; exact subset_insert _ _
    · exact (Ud n h).2.ge
  have mV : Monotone V := monotone_nat_of_le_succ fun n => by
    by_cases h : d (n+1)
    · exact (Uu n h).2.ge
    · rw [(Ud n h).1]; exact subset_insert _ _
  have sU (n) : ∀ i ∈ U n, P i := by
    induction n with
    | zero => simp [U,W]
    | succ n ih =>
      by_cases h : d (n+1)
      · rw [(Uu n h).1]; simpa using ⟨(next_mem ip _).1,ih⟩
      · rwa [(Ud n h).2]
  have sV (n) : ∀ i ∈ V n, N i := by
    induction n with
    | zero => simp [V,W]
    | succ n ih =>
      by_cases h : d (n+1)
      · rwa [(Uu n h).2]
      · rw [(Ud n h).1]; simpa using ⟨(next_mem iq _).1,ih⟩
  have neg_sum (n) : ∑ i ∈ V n, neg a i = -∑ i ∈ V n, a i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => max_eq_left (neg_nonneg.mpr (sV n i hi))
  have pos_sum (n) : ∑ i ∈ U n, pos a i = ∑ i ∈ U n, a i :=
    sum_congr rfl fun i hi => max_eq_left (sU n i hi).le
  have ups (M : ℕ) : ∃ n ≥ M, d (n+1) := by
    by_contra! h
    have c (n) (k : M ≤ n) : U n = U M := by
      induction n, k using Nat.le_induction with
      | base => rfl
      | succ n k ih => rw [(Ud n (h n k)).2,ih]
    have f := fun i => fill (i := i) iq mV (fun n e => (Ud n e).1)
      fun K => ⟨max K M,le_max_left _ _,h _ (le_max_right _ _)⟩
    obtain ⟨n,k,g⟩ := ((escape (fun i => le_max_right _ _) hq zn f
      (∑ i ∈ U M, a i - l (U M))).and_eventually (eventually_gt_atTop M)).exists
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    have r := mt (rule (n+1)).mpr (h (n+1) (by omega))
    have e : T (W (n+1)) = l (U (n+1)) := if_neg (h n (by omega))
    simp only [good,e,not_le] at r
    change l (U (n+1)) < ∑ i ∈ U (n+1), a i + ∑ i ∈ V (n+1), a i at r
    rw [c _ (by omega)] at r
    rw [neg_sum] at k
    linarith
  have downs (M : ℕ) : ∃ n ≥ M, ¬d (n+1) := by
    by_contra! h
    have c (n) (k : M ≤ n) : V n = V M := by
      induction n, k using Nat.le_induction with
      | base => rfl
      | succ n k ih => rw [(Uu n (h n k)).2,ih]
    have f := fun i => fill (i := i) ip mU (fun n e => (Uu n e).1)
      fun K => ⟨max K M,le_max_left _ _,h _ (le_max_right _ _)⟩
    obtain ⟨n,k,g⟩ := ((escape (fun i => le_max_right _ _) hp zp f
      (u (V M) - ∑ i ∈ V M, a i)).and_eventually (eventually_gt_atTop M)).exists
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    have r := (rule (n+1)).mp (h (n+1) (by omega))
    have e : T (W (n+1)) = u (V (n+1)) := if_pos (h n (by omega))
    simp only [good,e] at r
    change ∑ i ∈ U (n+1), a i + ∑ i ∈ V (n+1), a i ≤ u (V (n+1)) at r
    rw [c _ (by omega)] at r
    rw [pos_sum] at k
    linarith
  have fU := fun i => fill (i := i) ip mU (fun n e => (Uu n e).1) ups
  have fV := fun i => fill (i := i) iq mV (fun n e => (Ud n e).1) downs
  let f := fun n => if d (n+1) then next P (U n) else next N (V n)
  have new (n) : f n ∉ U n ∧ f n ∉ V n := by
    by_cases h : d (n+1)
    · simp only [f,if_pos h]
      exact ⟨(next_mem ip _).2,fun e => not_le.mpr (next_mem ip _).1 (sV n _ e)⟩
    · simp only [f,if_neg h]
      exact ⟨fun e => not_lt.mpr (next_mem iq _).1 (sU n _ e),(next_mem iq _).2⟩
  have used (n) : ∀ i, i ∈ U n ∨ i ∈ V n ↔ ∃ k < n, f k = i := by
    induction n with
    | zero => simp [U,V,W]
    | succ n ih =>
      intro i
      rw [Nat.exists_lt_succ_right,← ih,eq_comm]
      by_cases h : d (n+1)
      · rw [(Uu n h).1,(Uu n h).2,mem_insert]; simp only [f,if_pos h]; tauto
      · rw [(Ud n h).1,(Ud n h).2,mem_insert]; simp only [f,if_neg h]; tauto
  have sum (n) : sums (a ∘ f) n = ∑ i ∈ U n, a i + ∑ i ∈ V n, a i := by
    induction n with
    | zero => simp [U,V,W,sums]
    | succ n ih =>
      rw [sums,sum_range_succ]
      change sums (a ∘ f) n + a (f n) = _
      rw [ih]
      by_cases h : d (n+1)
      · rw [(Uu n h).1,(Uu n h).2,sum_insert (next_mem ip _).2]; simp only [f,if_pos h]; ring
      · rw [(Ud n h).1,(Ud n h).2,sum_insert (next_mem iq _).2]; simp only [f,if_neg h]; ring
  have bij : Function.Bijective f := by
    refine ⟨Function.Injective.of_lt_imp_ne fun i j h e => ?_,fun i => ?_⟩
    · rcases (used j (f j)).mpr ⟨i,h,e⟩ with k|k
      · exact (new j).1 k
      · exact (new j).2 k
    · obtain ⟨n,h⟩ : ∃ n, i ∈ U n ∨ i ∈ V n := by
        rcases lt_or_ge 0 (a i) with h|h
        · exact (fU i h).exists.imp fun _ => .inl
        · exact (fV i h).exists.imp fun _ => .inr
      obtain ⟨k,_,e⟩ := (used n i).mp h
      exact ⟨k,e⟩
  have card {Q : ℕ → Prop} (h : {i | Q i}.Infinite) {X : ℕ → Finset ℕ}
      (e : ∀ i, Q i → ∀ᶠ n in atTop, i ∈ X n) : Tendsto (fun n => (X n).card) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    obtain ⟨t,s,c⟩ := h.exists_subset_card_eq k
    filter_upwards [(eventually_all_finset t).mpr fun i hi => e i (s hi)] with n hn
    exact c ▸ card_le_card hn
  exact ⟨⟨.ofBijective f bij,U,V,d,card ip fU,card iq fV,ups,downs,
    fun n => (sum n).trans_le (add_le_of_nonpos_right (sum_nonpos (sV n))),
    fun n => by
      change _ ↔ sums (a ∘ f) n ≤ T (W n)
      rw [sum,rule],
    fun n h => by
      change 0 < a (f n); simp only [f,if_pos h]; exact (next_mem ip _).1,
    fun n h => by
      change f n = _ ∧ a (f n) ≤ 0; simp only [f,if_neg h]; exact ⟨rfl,(next_mem iq _).1⟩⟩⟩

/-- A sequence that only falls to values above `c`, and does so infinitely often. -/
theorem stays {s : ℕ → ℝ} {D : ℕ → Prop} {c : ℝ} (k : ∀ N, ∃ n ≥ N, D n)
    (r : ∀ᶠ n in atTop, D n → c ≤ s (n+1)) (m : ∀ n, ¬D n → s n ≤ s (n+1)) :
    ∀ᶠ n in atTop, c ≤ s n := by
  obtain ⟨N,h⟩ := eventually_atTop.mp r
  obtain ⟨M,p,e⟩ := k N
  refine eventually_atTop.mpr ⟨M+1,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact h M p e
  | succ n hn ih =>
    by_cases q : D n
    · exact h n (by omega) q
    · exact ih.trans (m n q)

theorem toTop (hp : ¬Summable (pos a)) (hq : ¬Summable (neg a)) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (sums (a ∘ σ)) atTop atTop := by
  obtain ⟨w⟩ := path hp hq (fun V => V.card+|a (next (fun i => a i ≤ 0) V)|) (fun U => ∑ i ∈ U, a i)
  refine ⟨w.σ,tendsto_atTop.mpr fun c => stays w.downs ?_ fun n h => ?_⟩
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp w.cardV |>.eventually_ge_atTop c]
      with n hn h
    have r := mt (w.rule n).mpr h
    by_cases k : w.up n
    · rw [if_pos k,← (w.fall n h).1,not_le] at r
      change c ≤ ((w.V n).card : ℝ) at hn
      rw [sums,sum_range_succ,Function.comp_apply]
      unfold sums at r
      linarith [neg_abs_le (a (w.σ n))]
    · exact absurd (w.total n) (by rwa [if_neg k] at r)
  · exact (le_add_of_nonneg_right (w.climb n (not_not.mp h)).le).trans_eq (sum_range_succ _ _).symm

theorem approximate (x : EReal) : ∃ t : ℕ → ℝ, Tendsto (fun n => (t n : EReal)) atTop (𝓝 x) := by
  cases x with
  | bot => exact ⟨fun n => -(n : ℝ),EReal.tendsto_coe_nhds_bot_iff.mpr
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)⟩
  | coe x => exact ⟨fun _ => x,tendsto_const_nhds⟩
  | top => exact ⟨fun n => (n : ℝ),EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop⟩

theorem turns {d : ℕ → Prop} (u : ∀ N, ∃ n ≥ N, d (n+1)) (v : ∀ N, ∃ n ≥ N, ¬d (n+1)) :
    ∃ᶠ n in atTop, d n ∧ ¬d (n+1) := by
  refine frequently_atTop.mpr fun N => ?_
  by_contra! h
  obtain ⟨m,hm,e⟩ := u N
  obtain ⟨n,hn,c⟩ := v m
  clear v
  refine c ?_
  clear c
  induction n, hn using Nat.le_induction with
  | base => exact e
  | succ i hi ih => exact h (i+1) (by omega) ih

/-- Both extended extremes of the partial sums can be prescribed. -/
theorem prescribe (hp : ¬Summable (pos a)) (hq : ¬Summable (neg a)) (t : Tendsto a atTop (𝓝 0))
    {α β : EReal} (h : α ≤ β) : ∃ σ : Equiv.Perm ℕ,
      liminf (fun n => (sums (a ∘ σ) n : EReal)) atTop = α ∧
      limsup (fun n => (sums (a ∘ σ) n : EReal)) atTop = β := by
  obtain ⟨A,hA⟩ := approximate α
  obtain ⟨B,hB⟩ := approximate β
  obtain ⟨w⟩ := path hp hq (fun V => B V.card) (fun U => A U.card)
  have tA : Tendsto (fun n => (A (w.U n).card : EReal)) atTop (𝓝 α) := hA.comp w.cardU
  have tB : Tendsto (fun n => (B (w.V n).card : EReal)) atTop (𝓝 β) := hB.comp w.cardV
  have small : Tendsto (fun n => a (w.σ n)) atTop (𝓝 0) := t.comp w.σ.injective.nat_tendsto_atTop
  have step (n) : sums (a ∘ w.σ) (n+1) = sums (a ∘ w.σ) n+a (w.σ n) := sum_range_succ _ _
  refine ⟨w.σ,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.mp fun c hc => ?_
    refine liminf_le_of_frequently_le' (((turns (d := fun n => ¬w.up n) w.downs (by simpa using w.ups)).and_eventually
      (tA.eventually (gt_mem_nhds hc))).mono fun n ⟨⟨p,q⟩,e⟩ => ?_)
    have r := (w.rule n).mp (not_not.mp q)
    rw [if_neg p] at r
    exact (EReal.coe_le_coe r).trans e.le
  · refine EReal.ge_of_forall_gt_iff_ge.mp fun c hc => ?_
    obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    refine le_liminf_of_le (by isBoundedDefault) ((stays w.downs ?_ fun n e => ?_).mono
      fun n e => EReal.coe_le_coe e)
    · filter_upwards [tA.eventually (lt_mem_nhds hb'),tB.eventually (lt_mem_nhds (hb'.trans_le h)),
        small.eventually (lt_mem_nhds (sub_neg.mpr (EReal.coe_lt_coe_iff.mp hb)))] with n p q s e
      have r := not_le.mp (mt (w.rule n).mpr e)
      have p := EReal.coe_lt_coe_iff.mp p
      have q := EReal.coe_lt_coe_iff.mp q
      rw [step]; split at r <;> linarith
    · rw [step]; exact le_add_of_nonneg_right (w.climb n (not_not.mp e)).le
  · refine EReal.le_of_forall_lt_iff_le.mp fun c hc => ?_
    obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    refine limsup_le_of_le (by isBoundedDefault) ((stays (s := fun n => -sums (a ∘ w.σ) n) (c := -c)
      w.ups ?_ fun n e => ?_).mono fun n e => EReal.coe_le_coe (neg_le_neg_iff.mp e))
    · filter_upwards [tA.eventually (gt_mem_nhds (h.trans_lt hb)),tB.eventually (gt_mem_nhds hb),
        small.eventually (gt_mem_nhds (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb')))] with n p q s e
      have r := (w.rule n).mp e
      have p := EReal.coe_lt_coe_iff.mp p
      have q := EReal.coe_lt_coe_iff.mp q
      rw [step]; split at r <;> linarith
    · rw [step]; linarith [(w.fall n e).2]
  · refine EReal.ge_of_forall_gt_iff_ge.mp fun c hc => ?_
    refine le_limsup_of_frequently_le' (((turns w.ups w.downs).and_eventually
      (tB.eventually (lt_mem_nhds hc))).mono fun n ⟨⟨p,q⟩,e⟩ => ?_)
    have r := not_le.mp (mt (w.rule n).mpr q)
    rw [if_pos p] at r
    exact e.le.trans (EReal.coe_le_coe r.le)

end Trench.IntroductionToRealAnalysis.Chapter04.Rearranging

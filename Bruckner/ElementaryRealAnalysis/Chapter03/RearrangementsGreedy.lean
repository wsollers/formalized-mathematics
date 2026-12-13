import Bruckner.ElementaryRealAnalysis.Chapter03.Rearrangements
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity

/-! Two queues for §3.7.2. A threshold can depend on both queue positions
and on which queue was used last. Queue positions count terms already used. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03.Rearrange

open Filter Finset
open scoped Topology Classical

noncomputable abbrev upIndex (a : ℕ → ℝ) := Nat.nth (fun i => 0 < a i)
noncomputable abbrev downIndex (a : ℕ → ℝ) := Nat.nth (fun i => a i ≤ 0)

theorem enumerate {b : ℕ → ℝ} {D : ℕ → Prop} (h : ¬ Summable b)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, ¬ D i → b i = 0) :
    (setOf D).Infinite ∧ Tendsto (sums (b ∘ Nat.nth D)) atTop atTop := by
  have hi : (setOf D).Infinite := by
    intro hf
    exact h (summable_of_hasFiniteSupport (hf.subset fun i hi => by
      by_contra hc
      exact hi (hs i hc)))
  refine ⟨hi, (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => hb (Nat.nth D n))).1 ?_⟩
  intro hc
  apply h
  exact ((Nat.nth_injective hi).summable_iff (f := b) (by
    rw [Nat.range_nth_of_infinite hi]
    exact hs)).mp hc

private theorem counter {p : ℕ → ℕ} {D : ℕ → Prop} (h0 : p 0 = 0)
    (hs : ∀ n, D n → p (n + 1) = p n + 1) (stay : ∀ n, ¬D n → p (n + 1) = p n)
    (hm : ∀ N, ∃ n ≥ N, D n) :
    Monotone p ∧ Tendsto p atTop atTop ∧ ∀ k, ∃ n, D n ∧ p n = k := by
  have hmono : Monotone p := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hd : D n
    · rw [hs n hd]; exact Nat.le_succ _
    · exact (stay n hd).ge
  have hit (k : ℕ) : ∃ n, D n ∧ p n = k := by
    have advance (m : ℕ) : ∃ n, D n ∧ p n = p m := by
      have he : ∃ t, D (m + t) := by
        obtain ⟨n, hn, hd⟩ := hm m
        exact ⟨n - m, by rwa [Nat.add_sub_of_le hn]⟩
      refine ⟨m + Nat.find he, Nat.find_spec he, ?_⟩
      suffices ∀ t ≤ Nat.find he, p (m + t) = p m from this _ le_rfl
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        rw [Nat.add_succ, stay _ (Nat.find_min he ht), ih (by omega)]
    induction k with
    | zero => simpa only [h0] using advance 0
    | succ k ih =>
      obtain ⟨n, hn, hk⟩ := ih
      simpa only [hs n hn, hk] using advance (n + 1)
  refine ⟨hmono, tendsto_atTop_atTop_of_monotone hmono ?_, hit⟩
  intro k
  obtain ⟨n, _, hn⟩ := hit k
  exact ⟨n, hn.ge⟩

private theorem turns {d : ℕ → Prop} (hu : ∀ N, ∃ n ≥ N, d (n + 1))
    (hv : ∀ N, ∃ n ≥ N, ¬d (n + 1)) (N : ℕ) : ∃ n ≥ N, d n ∧ ¬d (n + 1) := by
  by_contra! h
  obtain ⟨m, hm, hd⟩ := hu N
  obtain ⟨n, hn, hc⟩ := hv m
  apply hc
  clear hc
  induction n, hn using Nat.le_induction with
  | base => exact hd
  | succ i hi ih => exact h (i + 1) (by omega) ih

structure Merge (a : ℕ → ℝ) (r : ℕ → ℕ → Prop → ℝ) where
  σ : Equiv.Perm ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  d : ℕ → Prop
  pt : Tendsto p atTop atTop
  qt : Tendsto q atTop atTop
  upper : ∀ N, ∃ n ≥ N, d n ∧ ¬d (n + 1)
  lower : ∀ N, ∃ n ≥ N, ¬d n ∧ d (n + 1)
  rule : ∀ n, d (n + 1) ↔ sums (a ∘ σ) n ≤ r (p n) (q n) (d n)
  up : ∀ n, d (n + 1) → 0 < a (σ n)
  down : ∀ n, ¬d (n + 1) → σ n = downIndex a (q n) ∧ a (σ n) ≤ 0
  ordered : ∀ i j, i < j → (d (i + 1) ↔ d (j + 1)) → σ i < σ j

theorem merge {a : ℕ → ℝ} (hp : ¬ Summable (pos a)) (hq : ¬ Summable (neg a))
    (r : ℕ → ℕ → Prop → ℝ)
    (high : ∀ j, ∃ b, ∀ i, r i j True ≤ b)
    (low : ∀ i, ∃ b, ∀ j, b ≤ r i j False) : Nonempty (Merge a r) := by
  obtain ⟨ipu, hu⟩ := enumerate (D := fun i => 0 < a i) hp (fun _ => le_max_right _ _)
    (fun i h => max_eq_right (le_of_not_gt h))
  obtain ⟨ipd, hv⟩ := enumerate (D := fun i => a i ≤ 0) hq (fun _ => le_max_right _ _)
    (fun i h => max_eq_right (neg_nonpos.mpr (lt_of_not_ge h).le))
  have pu (k : ℕ) : 0 < a (upIndex a k) := Nat.nth_mem_of_infinite ipu k
  have pd (k : ℕ) : a (downIndex a k) ≤ 0 := Nat.nth_mem_of_infinite ipd k
  let P := sums (pos a ∘ upIndex a)
  let Q := sums (neg a ∘ downIndex a)
  let step := fun w : ℕ × ℕ × Prop =>
    if P w.1 - Q w.2.1 ≤ r w.1 w.2.1 w.2.2 then (w.1 + 1, w.2.1, True)
    else (w.1, w.2.1 + 1, False)
  let W : ℕ → ℕ × ℕ × Prop := Nat.rec (motive := fun _ => ℕ × ℕ × Prop)
    (0, 0, True) (fun _ w => step w)
  let p := fun n => (W n).1
  let q := fun n => (W n).2.1
  let d := fun n => (W n).2.2
  have recW (n : ℕ) : W (n + 1) = step (W n) := rfl
  have rule (n : ℕ) : d (n + 1) ↔ P (p n) - Q (q n) ≤ r (p n) (q n) (d n) := by
    simp only [d, p, q, recW, step]
    split <;> simp [*]
  have ps (n : ℕ) : p (n + 1) = if d (n + 1) then p n + 1 else p n := by
    simp only [p, d, recW, step]
    split <;> simp
  have qs (n : ℕ) : q (n + 1) = if ¬ d (n + 1) then q n + 1 else q n := by
    simp only [q, d, recW, step]
    split <;> simp
  have moreP (N : ℕ) : ∃ n ≥ N, d (n + 1) := by
    by_contra! h
    have tail (k : ℕ) : p (N + k) = p N ∧ q (N + k) = q N + k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, ps, qs, if_neg (h (N + k) (by omega)), if_pos (h (N + k) (by omega)),
          ih.1, ih.2]
        exact ⟨rfl, rfl⟩
    obtain ⟨b, hb⟩ := low (p N)
    obtain ⟨k, hk, ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hv.eventually (eventually_gt_atTop (P (p N) - b)))).exists
    have hgt := lt_of_not_ge (mt (rule (N + k)).mpr (h _ (by omega)))
    have hd : ¬d (N + k) := by
      cases k with
      | zero => omega
      | succ k => exact h (N + k) (by omega)
    rw [(tail k).1, (tail k).2, eq_false hd] at hgt
    have hle : Q k ≤ Q (q N + k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => le_max_right _ _)
    change P (p N) - b < Q k at ht
    linarith [hb (q N + k)]
  have moreQ (N : ℕ) : ∃ n ≥ N, ¬d (n + 1) := by
    by_contra! h
    have tail (k : ℕ) : p (N + k) = p N + k ∧ q (N + k) = q N := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, ps, qs, if_pos (h (N + k) (by omega)),
          if_neg (not_not.mpr (h (N + k) (by omega))), ih.1, ih.2]
        exact ⟨rfl, rfl⟩
    obtain ⟨b, hb⟩ := high (q N)
    obtain ⟨k, hk, ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hu.eventually (eventually_gt_atTop (b + Q (q N))))).exists
    have hle := (rule (N + k)).mp (h _ (by omega))
    have hd : d (N + k) := by
      cases k with
      | zero => omega
      | succ k => exact h (N + k) (by omega)
    rw [(tail k).1, (tail k).2, eq_true hd] at hle
    have hge : P k ≤ P (p N + k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => le_max_right _ _)
    change b + Q (q N) < P k at ht
    linarith [hb (p N + k)]
  obtain ⟨pm, pt, ph⟩ := counter (p := p) (D := fun n => d (n + 1)) rfl
    (fun n hn => by rw [ps, if_pos hn]) (fun n hn => by rw [ps, if_neg hn]) moreP
  obtain ⟨qm, qt, qh⟩ := counter (p := q) (D := fun n => ¬d (n + 1)) rfl
    (fun n hn => by rw [qs, if_pos hn]) (fun n hn => by rw [qs, if_neg hn]) moreQ
  let f := fun n => if d (n + 1) then upIndex a (p n) else downIndex a (q n)
  have sign (n : ℕ) : d (n + 1) ↔ 0 < a (f n) := by
    dsimp [f]
    split
    · exact iff_of_true ‹_› (pu _)
    · exact iff_of_false ‹_› (not_lt.mpr (pd _))
  have ordered (i j : ℕ) (hij : i < j) (he : d (i + 1) ↔ d (j + 1)) : f i < f j := by
    by_cases hi : d (i + 1)
    · have h := pm (show i + 1 ≤ j from hij)
      rw [ps, if_pos hi] at h
      simp only [f, if_pos hi, if_pos (he.mp hi)]
      exact Nat.nth_strictMono ipu h
    · have h := qm (show i + 1 ≤ j from hij)
      rw [qs, if_pos hi] at h
      simp only [f, if_neg hi, if_neg (mt he.mpr hi)]
      exact Nat.nth_strictMono ipd h
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have hi : d (i + 1) ↔ d (j + 1) := by rw [sign, sign, he]
      rcases lt_trichotomy i j with h | h | h
      · exact ((ordered i j h hi).ne he).elim
      · exact h
      · exact ((ordered j i h hi.symm).ne he.symm).elim
    · intro i
      rcases lt_or_ge 0 (a i) with hi | hi
      · obtain ⟨k, hk⟩ : i ∈ Set.range (upIndex a) := Nat.subset_range_nth hi
        obtain ⟨n, hn, he⟩ := ph k
        exact ⟨n, by simp only [f, if_pos hn, he, hk]⟩
      · obtain ⟨k, hk⟩ : i ∈ Set.range (downIndex a) := Nat.subset_range_nth hi
        obtain ⟨n, hn, he⟩ := qh k
        exact ⟨n, by simp only [f, if_neg hn, he, hk]⟩
  have sum (n : ℕ) : sums (a ∘ f) n = P (p n) - Q (q n) := by
    induction n with
    | zero =>
      change sums (a ∘ f) 0 = P 0 - Q 0
      simp [P, Q, sums]
    | succ n ih =>
      rw [show sums (a ∘ f) (n + 1) = sums (a ∘ f) n + a (f n) from sum_range_succ _ _, ih, ps, qs]
      by_cases hd : d (n + 1)
      · rw [if_pos hd, if_neg (not_not.mpr hd)]
        have e : P (p n + 1) = P (p n) + a (upIndex a (p n)) := by
          simp only [P, sums, sum_range_succ, Function.comp_apply, pos, max_eq_left (pu (p n)).le]
        rw [e, show f n = upIndex a (p n) from if_pos hd]
        linarith
      · rw [if_neg hd, if_pos hd]
        have e : Q (q n + 1) = Q (q n) + -a (downIndex a (q n)) := by
          simp only [Q, sums, sum_range_succ, Function.comp_apply, neg,
            max_eq_left (neg_nonneg.mpr (pd (q n)))]
        rw [e, show f n = downIndex a (q n) from if_neg hd]
        linarith
  refine ⟨⟨Equiv.ofBijective f bij, p, q, d, pt, qt, turns moreP moreQ, ?_, ?_,
    fun n => (sign n).mp, ?_, ordered⟩⟩
  · intro N
    simpa only [not_not] using turns (d := fun n => ¬d n) moreQ
      (by simpa only [not_not] using moreP) N
  · intro n
    change d (n + 1) ↔ sums (a ∘ f) n ≤ _
    rw [sum, rule]
  · intro n hn
    change f n = _ ∧ a (f n) ≤ 0
    exact ⟨if_neg hn, le_of_not_gt (mt (sign n).mpr hn)⟩

/-- Leave room for the next subtraction even when its size is unbounded. -/
theorem toTop {a : ℕ → ℝ} (hp : ¬ Summable (pos a)) (hq : ¬ Summable (neg a)) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (sums (a ∘ σ)) atTop atTop := by
  let R := fun j : ℕ => (j : ℝ) + |a (downIndex a j)|
  obtain ⟨w⟩ := merge hp hq (fun _ j _ => R j) (fun j => ⟨R j, fun _ => le_rfl⟩)
    (fun _ => ⟨0, fun j => by dsimp [R]; positivity⟩)
  have reset (n : ℕ) (hd : ¬w.d (n + 1)) : (w.q n : ℝ) ≤ sums (a ∘ w.σ) (n + 1) := by
    have ht := lt_of_not_ge (mt (w.rule n).mpr hd)
    change (w.q n : ℝ) + |a (downIndex a (w.q n))| < sums (a ∘ w.σ) n at ht
    rw [← (w.down n hd).1] at ht
    unfold sums at *
    rw [sum_range_succ, Function.comp_apply]
    linarith [neg_le_abs (a (w.σ n))]
  refine ⟨w.σ, tendsto_atTop.2 fun b => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.comp w.qt).eventually
    (eventually_ge_atTop b))
  obtain ⟨m, hm, _, hd⟩ := w.upper N
  refine eventually_atTop.2 ⟨m + 1, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact le_trans (hN m hm) (reset m hd)
  | succ n hn ih =>
    by_cases he : w.d (n + 1)
    · unfold sums at *
      rw [sum_range_succ, Function.comp_apply]
      exact ih.trans (le_add_of_nonneg_right (w.up n he).le)
    · exact le_trans (hN n (by omega)) (reset n he)

end Bruckner.ElementaryRealAnalysis.Chapter03.Rearrange

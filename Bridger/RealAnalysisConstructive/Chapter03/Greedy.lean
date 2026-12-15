import Bridger.RealAnalysisConstructive.Chapter03.Rearrangements
import Mathlib.Data.Nat.Find

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset
open scoped Topology

def credit (s : SeqR) (i : ℕ) := max (s i) 0
def debt (s : SeqR) (i : ℕ) := max (-s i) 0

theorem appendix_ii_2 {s : SeqR} (h : Conditional s) :
    Tendsto (pref (credit s)) atTop atTop ∧ Tendsto (pref (debt s)) atTop atTop ∧
    Tendsto (pref (fun i => min (s i) 0)) atTop atBot := by
  have p : Tendsto (pref (credit s)) atTop atTop := by
    apply (escapesUp (fun _ => le_max_right _ _)).mp
    intro k
    apply h.2
    change Conv (fun i => |s i|)
    convert convCombine k h.1 2 (-1) using 1
    ext i
    unfold credit; cases le_total (s i) 0 with
    | inl l => rw [abs_of_nonpos l,max_eq_right l]; ring
    | inr l => rw [abs_of_nonneg l,max_eq_left l]; ring
  have t : Tendsto (pref (debt s)) atTop atTop := by
    apply (escapesUp (fun _ => le_max_right _ _)).mp
    intro k
    apply h.2
    change Conv (fun i => |s i|)
    convert convCombine k h.1 2 1 using 1
    ext i
    unfold debt; cases le_total (s i) 0 with
    | inl l => rw [abs_of_nonpos l,max_eq_left (neg_nonneg.mpr l)]; ring
    | inr l => rw [abs_of_nonneg l,max_eq_right (neg_nonpos.mpr l)]; ring
  refine ⟨p,t,?_⟩
  have e (i : ℕ) : min (s i) 0 = -debt s i := by
    unfold debt
    rcases le_total (s i) 0 with u|u
    · rw [min_eq_left u,max_eq_left (neg_nonneg.mpr u),neg_neg]
    · rw [min_eq_right u,max_eq_right (neg_nonpos.mpr u),neg_zero]
  simpa [Function.comp_def,pref,e] using tendsto_neg_atTop_atBot.comp t

lemma freshPositive {a : SeqR} (p : ∀ i, 0 ≤ a i) (u : Tendsto (pref a) atTop atTop)
    (D : Finset ℕ) : ∃ i ∉ D, 0 < a i := by
  obtain ⟨N,k⟩ := (u.eventually (eventually_gt_atTop (∑ i ∈ D, a i))).exists
  by_contra! h
  apply k.not_ge
  have e : pref a N = ∑ i ∈ range N ∩ D, a i := by
    symm
    exact sum_subset inter_subset_left (fun i l t =>
      le_antisymm (h i fun r => t (mem_inter.mpr ⟨l,r⟩)) (p i))
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => p i)

def asReal (q : ℕ → ℚ) (i : ℕ) : ℝ := q i
def balance (q : ℕ → ℚ) (D : Finset ℕ) := ∑ i ∈ D, q i
abbrev wanted (q : ℕ → ℚ) (P : ℚ) (D : Finset ℕ) (i : ℕ) :=
  i ∉ D ∧ (if balance q D ≤ P then 0 ≤ q i else q i < 0)

local instance (q : ℕ → ℚ) (P : ℚ) (D : Finset ℕ) : DecidablePred (wanted q P D) :=
  fun i => by
    unfold wanted
    split <;> infer_instance

variable (q : ℕ → ℚ) (P : ℚ) (h : Conditional (asReal q))

include h in
theorem p154_l26 (D : Finset ℕ) : ∃ i, wanted q P D i := by
  obtain ⟨u,v,_⟩ := appendix_ii_2 h
  by_cases k : balance q D ≤ P
  · obtain ⟨i,l,r⟩ := freshPositive (fun _ => le_max_right _ _) u D
    refine ⟨i,l,?_⟩
    rw [if_pos k]
    by_contra! t
    have w : asReal q i < 0 := by unfold asReal; exact_mod_cast t
    simp [credit,max_eq_right w.le] at r
  · obtain ⟨i,l,r⟩ := freshPositive (fun _ => le_max_right _ _) v D
    refine ⟨i,l,?_⟩
    rw [if_neg k]
    by_contra! t
    have w : 0 ≤ asReal q i := by unfold asReal; exact_mod_cast t
    simp [debt,max_eq_right (neg_nonpos.mpr w)] at r

def pick (D : Finset ℕ) := Nat.find (p154_l26 q P h D)
def used : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => let D := used n; insert (pick q P h D) D
def greedy (n : ℕ) := pick q P h (used q P h n)
def running (n : ℕ) := balance q (used q P h n)

lemma nextSpec (n : ℕ) : greedy q P h n ∉ used q P h n ∧
    (if running q P h n ≤ P then 0 ≤ q (greedy q P h n) else q (greedy q P h n) < 0) :=
  Nat.find_spec (p154_l26 q P h _)

lemma usedImage (n : ℕ) : used q P h n = (range n).image (greedy q P h) := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [range_add_one,image_insert,← ih]; rfl
lemma chosenBefore {n m : ℕ} (k : m < n) : greedy q P h m ∈ used q P h n := by
  rw [usedImage]; exact mem_image_of_mem _ (mem_range.mpr k)

theorem p154_l27 : Function.Injective (greedy q P h) := by
  intro i j e
  rcases lt_trichotomy i j with u|u|u
  · exact False.elim ((nextSpec q P h j).1 (e ▸ chosenBefore q P h u))
  · exact u
  · exact False.elim ((nextSpec q P h i).1 (e.symm ▸ chosenBefore q P h u))

lemma runningStep (n : ℕ) :
    running q P h (n+1) = q (greedy q P h n)+running q P h n :=
  sum_insert (nextSpec q P h n).1

lemma charged (n : ℕ) :
    (running q P h n:ℝ) =
      (∑ i ∈ used q P h n, credit (asReal q) i) - ∑ i ∈ used q P h n, debt (asReal q) i := by
  unfold running balance; push_cast; rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold credit debt asReal
  rcases le_total (q i:ℝ) 0 with l|l
  · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)]; ring
  · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l)]; ring

lemma enough (n : ℕ) {i : ℕ} (l : i < greedy q P h n)
    (t : if running q P h n ≤ P then 0 ≤ q i else q i < 0) : i ∈ used q P h n := by
  by_contra k
  exact (Nat.find_min (p154_l26 q P h _) l) ⟨k,t⟩

lemma alreadyCharged (a : SeqR) (p : ∀ i, 0 ≤ a i) {n M : ℕ} (l : M ≤ greedy q P h n)
    (k : ∀ i, 0 < a i → (if running q P h n ≤ P then 0 ≤ q i else q i < 0)) :
    pref a M ≤ ∑ i ∈ used q P h n, a i := by
  have e : pref a M = ∑ i ∈ range M ∩ used q P h n, a i := by
    symm
    apply sum_subset inter_subset_left
    intro i v t
    by_contra z
    exact t (mem_inter.mpr ⟨v,enough q P h n ((mem_range.mp v).trans_le l)
      (k i ((p i).lt_of_ne (Ne.symm z)))⟩)
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => p i)

lemma frozenSide (a : SeqR) (N : ℕ) (e : ∀ n ≥ N, a (greedy q P h n) = 0)
    (n : ℕ) (l : N ≤ n) :
    (∑ i ∈ used q P h n, a i) = ∑ i ∈ used q P h N, a i := by
  induction n,l using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    change (∑ i ∈ insert (greedy q P h n) (used q P h n), a i) = _
    rw [sum_insert (nextSpec q P h n).1,e n l,zero_add,ih]

theorem p154_l28 (N : ℕ) :
    (∃ i ≥ N, P < running q P h i) ∧ (∃ i ≥ N, running q P h i ≤ P) := by
  obtain ⟨u,v,_⟩ := appendix_ii_2 h
  have late := (p154_l27 q P h).nat_tendsto_atTop
  constructor
  · by_contra! k
    let D := ∑ i ∈ used q P h N, debt (asReal q) i
    obtain ⟨M,l⟩ := (u.eventually (eventually_gt_atTop ((P:ℝ)+D))).exists
    obtain ⟨i,r,t⟩ := ((eventually_ge_atTop N).and (late.eventually (eventually_ge_atTop M))).exists
    have z : ∀ n ≥ N, debt (asReal q) (greedy q P h n) = 0 := by
      intro n s
      have f := (nextSpec q P h n).2
      rw [if_pos (k n s)] at f
      have g : 0 ≤ asReal q (greedy q P h n) := by unfold asReal; exact_mod_cast f
      exact max_eq_right (neg_nonpos.mpr g)
    have w := charged q P h i
    rw [frozenSide q P h _ N z i r] at w
    have g : (running q P h i:ℝ) ≤ P := by exact_mod_cast k i r
    have b := alreadyCharged q P h (credit (asReal q)) (fun _ => le_max_right _ _) t (by
      intro j a; rw [if_pos (k i r)]
      have d : 0 < asReal q j := by simpa [credit,lt_max_iff] using a
      unfold asReal at d; exact_mod_cast d.le)
    unfold D at l; linarith
  · by_contra! k
    let C := ∑ i ∈ used q P h N, credit (asReal q) i
    obtain ⟨M,l⟩ := (v.eventually (eventually_gt_atTop (C-(P:ℝ)))).exists
    obtain ⟨i,r,t⟩ := ((eventually_ge_atTop N).and (late.eventually (eventually_ge_atTop M))).exists
    have z : ∀ n ≥ N, credit (asReal q) (greedy q P h n) = 0 := by
      intro n s
      have f := (nextSpec q P h n).2
      rw [if_neg (k n s).not_ge] at f
      have g : asReal q (greedy q P h n) < 0 := by unfold asReal; exact_mod_cast f
      exact max_eq_right g.le
    have w := charged q P h i
    rw [frozenSide q P h _ N z i r] at w
    have g : (P:ℝ) < running q P h i := by exact_mod_cast k i r
    have b := alreadyCharged q P h (debt (asReal q)) (fun _ => le_max_right _ _) t (by
      intro j a; rw [if_neg (k i r).not_ge]
      have d : asReal q j < 0 := by simpa [debt,lt_max_iff] using a
      unfold asReal at d; exact_mod_cast d)
    unfold C at l; linarith

theorem p154_l29 : Function.Surjective (greedy q P h) := by
  intro j
  obtain ⟨N,l⟩ := eventually_atTop.mp
    ((p154_l27 q P h).nat_tendsto_atTop.eventually (eventually_gt_atTop j))
  have k : ∃ n, j ∈ used q P h n := by
    rcases le_or_gt 0 (q j) with a|a
    · obtain ⟨i,r,t⟩ := (p154_l28 q P h N).2
      exact ⟨i,enough q P h i (l i r) (by rwa [if_pos t])⟩
    · obtain ⟨i,r,t⟩ := (p154_l28 q P h N).1
      exact ⟨i,enough q P h i (l i r) (by rwa [if_neg t.not_ge])⟩
  obtain ⟨n,w⟩ := k
  rw [usedImage] at w
  obtain ⟨i,_,e⟩ := mem_image.mp w
  exact ⟨i,e⟩

theorem p154_l30 : Lim (fun i => (running q P h i:ℝ)) P := by
  have v : Lim (asReal q ∘ greedy q P h) 0 :=
    (proposition_3_3_13 h.1).1.comp (p154_l27 q P h).nat_tendsto_atTop
  apply Metric.tendsto_atTop.mpr
  intro ε p
  obtain ⟨M,k⟩ := Metric.tendsto_atTop.mp v ε p
  obtain ⟨A,l,a⟩ := (p154_l28 q P h M).1
  obtain ⟨B,r,b⟩ := (p154_l28 q P h A).2
  have rule (i : ℕ) (t : M ≤ i) :
      let u := (running q P h i:ℝ)
      let w := (running q P h (i+1):ℝ)
      (u ≤ P → u ≤ w ∧ w < P+ε) ∧ (P < u → w ≤ u ∧ P-ε < w) := by
    have f := k i t
    rw [Real.dist_eq,sub_zero,abs_lt] at f
    simp only [Function.comp_apply,asReal] at f
    have g := (nextSpec q P h i).2
    dsimp only
    rw [runningStep,Rat.cast_add]
    constructor
    · intro c
      rw [if_pos (by exact_mod_cast c : running q P h i ≤ P)] at g
      have d : (0:ℝ) ≤ q (greedy q P h i) := by exact_mod_cast g
      constructor <;> linarith
    · intro c
      have d : P < running q P h i := by exact_mod_cast c
      rw [if_neg d.not_ge] at g
      have m : (q (greedy q P h i):ℝ) < 0 := by exact_mod_cast g
      constructor <;> linarith
  have lower (i : ℕ) (t : A ≤ i) : (P:ℝ)-ε < running q P h i := by
    induction i,t using Nat.le_induction with
    | base => exact (sub_lt_self _ p).trans (by exact_mod_cast a)
    | succ i t ih =>
      have w := rule i (l.trans t)
      rcases le_or_gt (running q P h i:ℝ) P with s|s
      · exact ih.trans_le (w.1 s).1
      · exact (w.2 s).2
  have upper (i : ℕ) (t : B ≤ i) : (running q P h i:ℝ) < P+ε := by
    induction i,t using Nat.le_induction with
    | base => exact lt_of_le_of_lt (by exact_mod_cast b : (running q P h B:ℝ) ≤ P) (by linarith)
    | succ i t ih =>
      have w := rule i (l.trans (r.trans t))
      rcases le_or_gt (running q P h i:ℝ) P with s|s
      · exact (w.1 s).2
      · exact (w.2 s).1.trans_lt ih
  refine ⟨B,fun i t => ?_⟩
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith [lower i (r.trans t),upper i t]

include h in
theorem appendix_ii_3 : ∃ σ : Equiv.Perm ℕ, SumTo (asReal q ∘ σ) P := by
  let σ := Equiv.ofBijective (greedy q P h) ⟨p154_l27 q P h,p154_l29 q P h⟩
  refine ⟨σ,(p154_l30 q P h).congr fun i => ?_⟩
  rw [running,balance,usedImage,sum_image (p154_l27 q P h).injOn]
  simp [pref,asReal,σ,Function.comp_def]

abbrev SignPartsEscape := @appendix_ii_2
abbrev PrescribedRationalSum := @appendix_ii_3
abbrev AvailableSignedTerm := @p154_l26
abbrev NeverRepeat := @p154_l27
abbrev RepeatedCrossings := @p154_l28
abbrev ExhaustIndices := @p154_l29
abbrev VanishingOvershoot := @p154_l30

end
end Bridger.RealAnalysisConstructive.Chapter03

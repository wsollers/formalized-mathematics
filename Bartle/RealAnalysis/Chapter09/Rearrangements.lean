import Bartle.RealAnalysis.Chapter09.Shuffles

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset
open scoped Classical
variable {x : SeqR}

theorem queueLimit {p : ℕ → Prop} (hp : {n | p n}.Infinite)
    {f : SeqR} (hf : ∀ n, 0 ≤ f n) (hz : ∀ n, ¬ p n → f n = 0) (d : divergent f) :
    Tendsto (total (f ∘ Nat.nth p)) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => hf _)).mp
  change ¬ Summable (f ∘ Nat.nth p)
  rw [(Nat.nth_injective hp).summable_iff (by rw [Nat.range_nth_of_infinite hp]; exact hz)]
  exact mt orderedOfSummable d

theorem countTop {p : ℕ → Prop} [DecidablePred p] (h : {i | p i}.Infinite) :
    Tendsto (Nat.count p) atTop atTop :=
  (Nat.count_monotone _).tendsto_atTop_atTop fun n =>
    ⟨_,(Nat.count_nth_of_infinite h n).ge⟩

def pos (x : SeqR) (n : ℕ) := 0 < terms x n
def credits (x : SeqR) := terms x ∘ Nat.nth (pos x)
def debits (x : SeqR) := fun n => -terms x (Nat.nth (fun i => ¬ pos x i) n)

theorem queues (h : Conditional x) :
    Tendsto (total (credits x)) atTop atTop ∧ Tendsto (total (debits x)) atTop atTop ∧
    Lim (credits x) 0 ∧ Lim (debits x) 0 ∧ (∀ n, 0 ≤ credits x n) ∧ (∀ n, 0 ≤ debits x n) := by
  have u : {i | pos x i}.Infinite := (p267_l38 h).1
  have v : {i | ¬ pos x i}.Infinite := (p267_l38 h).2.mono fun _ e => not_lt.mpr e.le
  have a (n) : 0 ≤ credits x n := (show 0 < terms x (Nat.nth (pos x) n) from Nat.nth_mem_of_infinite u n).le
  have b (n) : 0 ≤ debits x n := neg_nonneg.mpr (not_lt.mp (Nat.nth_mem_of_infinite v n))
  have t : Lim (terms x) 0 := (tendsto_add_atTop_iff_nat 1).mpr (theorem_3_7_3 h.1)
  have g {f : SeqR} (d : divergent f) (p : ∀ n, 0 ≤ f n) : divergent (terms f) := by
    rw [divergent,p101_l38,orderedNonneg (x := terms f) (fun n _ => p _)]
    change ¬ Summable (fun n => f (n+1))
    rw [summable_nat_add_iff]
    exact mt orderedOfSummable d
  refine ⟨?_,?_,t.comp (Nat.nth_strictMono u).tendsto_atTop,?_,a,b⟩
  · have e : credits x = terms (plus x) ∘ Nat.nth (pos x) :=
      funext fun n => (max_eq_left (a n)).symm
    rw [e]
    exact queueLimit u (fun n => le_max_right _ _) (fun n l => max_eq_right (not_lt.mp l))
      (g (exercise_9_1_2 h).1 fun _ => le_max_right _ _)
  · have e : debits x = terms (minus x) ∘ Nat.nth (fun i => ¬ pos x i) :=
      funext fun n => (max_eq_left (b n)).symm
    rw [e]
    exact queueLimit v (fun n => le_max_right _ _)
      (fun n l => max_eq_right (neg_nonpos.mpr (not_not.mp l).le))
      (g (exercise_9_1_2 h).2 fun _ => le_max_right _ _)
  · change Tendsto (fun n => -terms x (Nat.nth (fun i => ¬pos x i) n)) atTop (𝓝 0)
    simpa [Function.comp_def] using (t.comp (Nat.nth_strictMono v).tendsto_atTop).neg

-- 267:39-40 StrictSignSelections
theorem p267_l39 (h : Conditional x) :
    Tendsto (total (terms x ∘ Nat.nth (fun i => 0 < terms x i))) atTop atTop ∧
    Tendsto (total (terms x ∘ Nat.nth (fun i => terms x i < 0))) atTop atBot := by
  refine ⟨(queues h).1,?_⟩
  let p := fun i => terms x i < 0
  have u : {i | p i}.Infinite := (p267_l38 h).2
  have d : divergent (terms (minus x)) := by
    rw [divergent,p101_l38,orderedNonneg (x := terms (minus x)) (fun _ _ => le_max_right _ _)]
    change ¬ Summable (fun n => minus x (n+1))
    rw [summable_nat_add_iff]
    exact mt orderedOfSummable (exercise_9_1_2 h).2
  have t := queueLimit u (fun i => le_max_right _ _) (fun i l =>
    max_eq_right (neg_nonpos.mpr (not_lt.mp l))) d
  apply (tendsto_neg_atTop_atBot.comp t).congr'
  filter_upwards with n
  rw [Function.comp_apply,total,total,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    have v : terms x (Nat.nth p i) < 0 := Nat.nth_mem_of_infinite u i
    change -max (-(terms x (Nat.nth p i))) 0 = terms x (Nat.nth p i)
    rw [max_eq_left (neg_nonneg.mpr v.le),neg_neg]

theorem realize (h : Conditional x) (goal : SeqR) :
    let w := walk (credits x) (debits x) goal
    ∃ y, rearr x y ∧ ps y = balance (credits x) (debits x) ∘ w ∧
      Lim (fun i => credits x (w i).p) 0 ∧ Lim (fun i => debits x (w i).q) 0 := by
  intro w
  obtain ⟨ha,hb,ta,tb,_⟩ := queues h
  let p := fun i => (w i).up = true
  have i : {n | p n}.Infinite := infSteps fun N => (crossings (goal := goal) ha hb N).1
  have j : {n | ¬ p n}.Infinite := infSteps fun N => (crossings (goal := goal) ha hb N).2
  have u : {n | pos x n}.Infinite := (p267_l38 h).1
  have v : {n | ¬ pos x n}.Infinite := (p267_l38 h).2.mono fun _ e => not_lt.mpr e.le
  let e := shuffle i j u v
  have c (n) : (w n).p = Nat.count p n ∧ (w n).q = Nat.count (fun i => ¬ p i) n := counters n
  refine ⟨pad (terms x ∘ e),⟨e,terms_pad _⟩,?_,?_,?_⟩
  · ext n
    induction n with
    | zero => simp [ps,definition_3_7_1,w,walk,balance,total]
    | succ n ih =>
      rw [(p101_l26 _).2,ih]
      have eq : w (n+1) = step (credits x) (debits x) goal (w n) := rfl
      simp only [Function.comp_apply,eq,pad,Nat.add_sub_cancel,e,shuffle,weave,← (c n).1,
        ← (c n).2,step,p]
      split_ifs <;> simp_all [weave,p,balance,total,sum_range_succ,credits,debits] <;> ring <;> congr! <;> apply Subsingleton.elim
  · simp_rw [fun i => (c i).1]; exact ta.comp (countTop i)
  · simp_rw [fun i => (c i).2]; exact tb.comp (countTop j)

-- 267:33-43 RiemannRearrangement
theorem p267_l34 (h : Conditional x) (c : ℝ) : ∃ y, rearr x y ∧ sumsTo y c := by
  obtain ⟨y,r,e,t,u⟩ := realize h (fun _ => c)
  obtain ⟨ha,hb,_,_,a,b⟩ := queues h
  refine ⟨y,r,?_⟩
  rw [sumsTo,p101_l37,e]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,k⟩ := eventually_atTop.mp ((t.eventually (gt_mem_nhds hε)).and
    (u.eventually (gt_mem_nhds hε)))
  have g := corridor (goal := fun _ => c) (c := c-ε) (d := fun _ => c+ε)
    monotone_const monotone_const (Nat.succ_pos N)
    (fun i hi => by
      obtain ⟨s,l⟩ := k i (by omega)
      exact ⟨a _,b _,by linarith,by linarith⟩) ha hb
  filter_upwards [g] with i hi
  rw [Real.dist_eq,abs_lt,Function.comp_apply]
  constructor <;> linarith [hi.1,hi.2]

-- 385:43-44 RisingThresholds
theorem hint_9_1_3 (h : Conditional x) :
    Tendsto (fun i => (walk (credits x) (debits x) (fun k => k+1) i).stage) atTop atTop :=
  risingStages (queues h).1 (queues h).2.1

-- 268:18-19 RearrangementToInfinity
theorem exercise_9_1_3 (h : Conditional x) : ∃ y, rearr x y ∧ Tendsto (ps y) atTop atTop := by
  let goal : SeqR := fun k => k+1
  let w := walk (credits x) (debits x) goal
  obtain ⟨y,r,e,t,u⟩ := realize h goal
  obtain ⟨ha,hb,_,_,a,b⟩ := queues h
  have m : Monotone goal := by intro i j l; unfold goal; gcongr
  have s : Monotone (fun i => (w i).stage) := monotone_nat_of_le_succ fun i => by
    simp only [w,walk,step]; split_ifs <;> simp
  refine ⟨y,r,?_⟩
  rw [e]
  apply tendsto_atTop.2
  intro M
  have top : Tendsto (fun i => ((w i).stage:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hint_9_1_3 h)
  obtain ⟨N,k⟩ := eventually_atTop.mp ((top.eventually (eventually_gt_atTop M)).and
    ((t.eventually (gt_mem_nhds one_pos)).and (u.eventually (gt_mem_nhds one_pos))))
  have g := corridor (c := M) (d := fun i => goal (w i).stage+1) m
    ((m.comp s).add monotone_const) (Nat.succ_pos N)
    (fun i hi => by
      obtain ⟨z,l,q⟩ := k i (by omega)
      exact ⟨a _,b _,by change M + debits x (w i).q < ((w i).stage:ℝ)+1; linarith,
        add_lt_add_right l _⟩) ha hb
  exact g.mono fun _ l => l.1.le

abbrev StrictSignSelections := @p267_l39
abbrev RiemannRearrangement := @p267_l34
abbrev RisingThresholds := @hint_9_1_3
abbrev RearrangementToInfinity := @exercise_9_1_3

end
end Bartle.RealAnalysis.Chapter09

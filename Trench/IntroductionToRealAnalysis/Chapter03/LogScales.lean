import Trench.IntroductionToRealAnalysis.Chapter03.ImproperTransport
import Trench.IntroductionToRealAnalysis.Chapter03.Asymptotics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open Chapter02 (p106_l63)
open scoped Topology
variable {f g d : ℝ → ℝ} {a b L : ℝ} {s : Set ℝ}

theorem ends_congr (w : EqOn f g s) (h : a ∈ s) (o : s.OrdConnected) :
    EndsAt f s a L ↔ EndsAt g s a L := by
  have U {f g : ℝ → ℝ} (w : EqOn f g s) (T : EndsAt f s a L) : EndsAt g s a L := by
    obtain ⟨i,l,u,p,q,e⟩ := T
    have K {x y : ℝ} (X : x ∈ s) (Y : y ∈ s) (r : x ≤ y) :=
      p188_l43 (i _ X _ Y r) (w.mono (o.out X Y))
    have A {x y : ℝ} (X : x ∈ s) (Y : y ∈ s) : area g x y = area f x y := by
      rcases le_total x y with z|z
      · exact (K X Y z).2
      rw [(p188_l49 g x y).1,(p188_l49 f x y).1,(K Y X z).2]
    refine ⟨fun _ X _ Y z => (K X Y z).1,l,u,?_,?_,e⟩
    · intro ε z
      obtain ⟨c,hc,k⟩ := p ε z
      exact ⟨c,hc,fun _ hx r => by dsimp only; rw [A hx h]; exact k _ hx r⟩
    intro ε z
    obtain ⟨c,hc,k⟩ := q ε z
    exact ⟨c,hc,fun _ hx r => by rw [A h hx]; exact k _ hx r⟩
  exact ⟨U w,U w.symm⟩

theorem ray_change (i : LocalOn f (Ici (g a))) (D : DerivativesOn g d (Ici a))
    (j : LocalOn d (Ici a)) (m : MonotoneOn g (Ici a)) (T : Tendsto g atTop atTop) :
    (∃ L, EndsAt (fun x => f (g x)*|d x|) (Ici a) a L) ↔ Conv f (g a) atTop := by
  have B : SurjOn g (Ici a) (Ici (g a)) := by
    intro y hy
    obtain ⟨z,hz,k⟩ := ((eventually_ge_atTop a).and (T.eventually (eventually_ge_atTop y))).exists
    exact isPreconnected_Ici.intermediate_value (mem_Ici.mpr (le_refl a)) (mem_Ici.mpr hz)
      (fun x hx => (D x hx).continuousWithinAt) (show y ∈ Icc (g a) (g z) from ⟨hy,k⟩)
  apply exists_congr
  intro L
  rw [theorem_3_4_13 ordConnected_Ici i D j (.inl m) (fun x hx => m (mem_Ici.mpr le_rfl) hx hx) B (mem_Ici.mpr le_rfl),
    p174_l39 (infEnd (g a)),and_iff_right i]

theorem no_power (p : ℝ) : ¬ ∃ L, EndsAt (kernel p) (Ioi 0) 1 L := by
  rintro ⟨L,i,l,u,h,k,e⟩
  apply exercise_3_4_4_e p
  refine ⟨L,mem_Ioi.mpr zero_lt_one,i,l,u,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_,e⟩
  · intro ε t
    obtain ⟨c,hc,z⟩ := h ε t
    filter_upwards [Ioc_mem_nhdsGT (show 0 < c from hc)] with x hx
    rw [Real.dist_eq]; exact z _ hx.1 hx.2
  intro ε t
  obtain ⟨c,hc,z⟩ := k ε t
  filter_upwards [eventually_ge_atTop c] with x hx
  rw [Real.dist_eq]; exact z _ ((show 0 < c from hc).trans_le hx) hx

theorem exercise_3_4_9_e (p : ℝ) :
    ¬ ∃ L, EndsAt (fun x => 1/(x*log x^p)) (Ioi 1) (exp 1) L := by
  let f := fun x : ℝ => 1/(x*log x^p)
  have H : ContinuousOn f (Ioi 1) := by
    intro x hx
    have e := zero_lt_one.trans (mem_Ioi.mp hx)
    exact (continuousAt_const.div (continuousAt_id.mul
      ((continuousAt_log e.ne').rpow_const (.inl (log_pos hx).ne')))
      (mul_pos e (rpow_pos_of_pos (log_pos hx) p)).ne').continuousWithinAt
  have B : SurjOn exp (Ioi 0) (Ioi 1) :=
    fun x hx => ⟨log x,log_pos hx,exp_log (zero_lt_one.trans hx)⟩
  rintro ⟨L,t⟩
  have W := (theorem_3_4_13 ordConnected_Ioi (local_cont ordConnected_Ioi H)
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (local_cont ordConnected_Ioi continuous_exp.continuousOn)
    (.inl (fun _ _ _ _ e => exp_le_exp.mpr e)) (fun _ hx => one_lt_exp_iff.mpr hx) B
    (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)).mpr t
  refine no_power p ⟨L,(ends_congr (g := kernel p) ?_ zero_lt_one ordConnected_Ioi).mp W⟩
  intro x hx
  have h := exp_pos x
  simp only [f,log_exp,abs_of_pos h,kernel]
  field_simp
abbrev LogPowerHasIncompatibleEnds := exercise_3_4_9_e -- 177:25-29

theorem exercise_3_4_9_f (p : ℝ) :
    ¬ ∃ L, EndsAt (fun x => 1/(x*|log x|^p)) (Ioo 0 1) (exp (-1)) L := by
  let f := fun x : ℝ => 1/(x*|log x|^p)
  have H : ContinuousOn f (Ioo 0 1) := by
    intro x hx
    have h := abs_pos.mpr (log_neg hx.1 hx.2).ne
    exact (continuousAt_const.div (continuousAt_id.mul
      ((continuousAt_log hx.1.ne').abs.rpow_const (.inl h.ne')))
      (mul_pos hx.1 (rpow_pos_of_pos h p)).ne').continuousWithinAt
  have B : SurjOn (fun t => exp (-t)) (Ioi 0) (Ioo 0 1) :=
    fun x hx => ⟨-log x,neg_pos.mpr (log_neg hx.1 hx.2),by dsimp only; rw [neg_neg,exp_log hx.1]⟩
  have D : DerivativesOn (fun t => exp (-t)) (fun t => -exp (-t)) (Ioi 0) :=
    fun x _ => by simpa using (hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Ioi 0)
  rintro ⟨L,t⟩
  have W := (theorem_3_4_13 ordConnected_Ioi (local_cont ordConnected_Ioo H) D
    (local_cont ordConnected_Ioi (by fun_prop))
    (.inr (fun _ _ _ _ e => exp_le_exp.mpr (neg_le_neg e)))
    (fun _ hx => ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩) B
    (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)).mpr t
  refine no_power p ⟨L,(ends_congr (g := kernel p) ?_ zero_lt_one ordConnected_Ioi).mp W⟩
  intro x hx
  have h := exp_pos (-x)
  simp only [f,log_exp,abs_neg,abs_of_pos h,abs_of_pos (show 0 < x from hx),kernel]
  field_simp
abbrev ReflectedLogPowerHasIncompatibleEnds := exercise_3_4_9_f -- 177:30-34

def logProduct (n : ℕ) (x : ℝ) := ∏ j ∈ Finset.range n, p106_l63 j x

private theorem scales (n : ℕ) (h : ∀ x ≥ a, ∀ i ≤ n, 0 < p106_l63 i x) :
    (∀ x ≥ a, HasDerivAt (p106_l63 n) (1/logProduct n x) x) ∧
    ContinuousOn (logProduct n) (Ici a) ∧ Tendsto (p106_l63 n) atTop atTop := by
  induction n with
  | zero =>
    exact ⟨fun x _ => by simpa [logProduct,p106_l63] using! hasDerivAt_id' x,
      by unfold logProduct; simp [continuousOn_const],tendsto_id⟩
  | succ n ih =>
    obtain ⟨D,C,T⟩ := ih (fun x hx i hi => h x hx i (Nat.le_succ_of_le hi))
    have B : logProduct (n+1) = fun x => logProduct n x*p106_l63 n x :=
      funext fun _ => Finset.prod_range_succ ..
    have A : p106_l63 (n+1) = log ∘ p106_l63 n := Function.iterate_succ' ..
    rw [A,B]
    refine ⟨fun x hx => ?_,C.mul (fun x hx => (D x hx).continuousAt.continuousWithinAt),
      tendsto_log_atTop.comp T⟩
    simpa [Function.comp_def,div_div_eq_mul_div,div_mul_eq_div_div] using
      (D x hx).log (h x hx n (Nat.le_succ n)).ne'

private theorem logs_zero (n : ℕ) : p106_l63 n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [Chapter02.exercise_2_4_42_a,log_zero,h]

private theorem earlier_logs (n : ℕ) (H : ∀ x ≥ a, 0 < p106_l63 n x) :
    ∀ x ≥ a, ∀ i ≤ n, 0 < p106_l63 i x := by
  induction n generalizing a with
  | zero =>
    intro x hx i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact H x hx
  | succ n ih =>
    have A : 1 < a := by
      by_contra! k
      have w := H 1 k
      rw [Chapter02.exercise_2_4_42_a,log_one,logs_zero] at w
      exact (lt_irrefl _ w)
    have B : ∀ y ≥ log a, 0 < p106_l63 n y := by
      intro y hy
      have w := H (exp y) ((exp_log (zero_lt_one.trans A)).symm.le.trans (exp_le_exp.mpr hy))
      rwa [Chapter02.exercise_2_4_42_a,log_exp] at w
    intro x hx i hi
    cases i with
    | zero => exact (zero_lt_one.trans A).trans_le hx
    | succ i =>
      rw [Chapter02.exercise_2_4_42_a]
      exact ih B (log x) (log_le_log (zero_lt_one.trans A) hx) i (Nat.le_of_succ_le_succ hi)

theorem exercise_3_4_10 (k : ℕ) (p : ℝ)
    (H : ∀ x ≥ a, 0 < p106_l63 (k+1) x) :
    (∃ L, HasTail (fun t => 1/(logProduct (k+1) t*p106_l63 (k+1) t^p)) a L) ↔
      1 < p := by
  let G := p106_l63 (k+1)
  let V := logProduct (k+1)
  have h := earlier_logs _ H
  obtain ⟨D,C,T⟩ := scales (k+1) h
  have Z (x : ℝ) (hx : a ≤ x) : 0 < V x :=
    Finset.prod_pos fun i hi => h x hx _ (Finset.mem_range.mp hi).le
  have M : MonotoneOn G (Ici a) := by
    intro x hx y hy e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    obtain ⟨z,hz,_,w⟩ := Lebl.BasicAnalysis1.Chapter04.segmentIncrement ordConnected_Ici
      (fun t ht => (D t ht).hasDerivWithinAt) hx hy e
    exact sub_nonneg.mp (w.symm ▸ mul_nonneg (one_div_pos.mpr (Z _ (hx.trans hz.1.le))).le
      (sub_nonneg.mpr e.le))
  have P : 0 < G a := h a le_rfl _ le_rfl
  have I : LocalOn (kernel p) (Ici (G a)) :=
    fun _ X _ Y e => power_local p _ (P.trans_le X) _ (P.trans_le Y) e
  have K : LocalOn (fun t => 1/V t) (Ici a) := local_cont ordConnected_Ici
    (continuousOn_const.div C fun _ ht => (Z _ ht).ne')
  have U := ray_change I (fun x hx => (D _ hx).hasDerivWithinAt) K M T
  have B : Conv (kernel p) (G a) atTop ↔ Conv (kernel p) 1 atTop := by
    constructor
    · rintro ⟨L,t⟩
      exact ⟨_,(p215_l24 (power_local p) P (mem_Ioi.mpr zero_lt_one) (Ioi_mem_atTop 0)).1.mp t⟩
    rintro ⟨L,t⟩
    exact ⟨_,(p215_l24 (power_local p) (mem_Ioi.mpr zero_lt_one) P (Ioi_mem_atTop 0)).1.mp t⟩
  rw [← conv_power,← B,← U]
  apply exists_congr
  intro L
  let F := fun t => 1/(V t*G t^p)
  have W : LocalOn F (Ici a) := local_cont ordConnected_Ici
    (continuousOn_const.div (C.mul (fun x hx => ((D _ hx).continuousAt.rpow_const
      (.inl (h _ hx _ le_rfl).ne')).continuousWithinAt)) (fun x hx =>
        (mul_pos (Z x hx) (rpow_pos_of_pos (h _ hx _ le_rfl) p)).ne'))
  have R : EqOn F (fun t => kernel p (G t)*|1/V t|) (Ici a) := by
    intro x hx
    dsimp only; rw [abs_of_pos (one_div_pos.mpr (Z _ hx))]
    simp [F,kernel,div_eq_mul_inv,mul_comm]
  rw [← ends_congr R (mem_Ici.mpr le_rfl) ordConnected_Ici,p174_l39 (infEnd a)]
  exact ⟨fun t => ⟨W,t.2⟩,fun t => ⟨fun _ e => W _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr e) e,t.2⟩⟩
abbrev IteratedLogarithmThreshold := @exercise_3_4_10 -- 177:40-47

end Trench.IntroductionToRealAnalysis.Chapter03

import Bartle.RealAnalysis.Chapter10.Adjacent
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c d u v t e : ℝ} {f F B δ : ℝ → ℝ} {E : Set ℝ}

/-- A local error paid for by increments of a single increasing function. -/
def Controls (f F B : ℝ → ℝ) (a b : ℝ) := MonotoneOn B (Icc a b) ∧
  ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝[Icc a b] t, |F x-F t-(x-t)*f t| ≤ |B x-B t|

theorem p294_l15 (t₁ : u ≤ t) (t₂ : t ≤ v) (h : B u ≤ B t) (k : B t ≤ B v)
    (i : |F u-F t-(u-t)*f t| ≤ |B u-B t|) (j : |F v-F t-(v-t)*f t| ≤ |B v-B t|) :
    |f t*(v-u)-(F v-F u)| ≤ B v-B u := by
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at i; rw [abs_of_nonneg (sub_nonneg.mpr k)] at j
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp i,abs_le.mp j])

theorem p294_l19 {P} (p : Chain a b P) (F : ℝ → ℝ) :
    (P.map fun I => F I.r-F I.l).sum = F b-F a := by
  induction p with
  | single _ _ => simp
  | join _ _ l r => simp [l,r]

theorem payPanels {P} (p : Chain a b P)
    (h : ∀ I ∈ P, |f I.tag*(I.r-I.l)-(F I.r-F I.l)| ≤ B I.r-B I.l) :
    |S f P-(F b-F a)| ≤ B b-B a := by
  induction p with
  | single l t => rw [sOne]; exact h _ (by simp)
  | join _ _ i j =>
    rw [sAppend]
    have l := abs_le.mp (i fun _ m => h _ (List.mem_append_left _ m))
    have r := abs_le.mp (j fun _ m => h _ (List.mem_append_right _ m))
    exact abs_le.mpr (by constructor <;> linarith)

theorem localGauge {W : ℝ → ℝ → Prop} (h : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝[Icc a b] t, W t x) :
    ∃ δ, Gauge δ a b ∧ ∀ t ∈ Icc a b, ∀ x ∈ Icc a b, |x-t| ≤ δ t → W t x := by
  choose! r hr H using fun t ht => Metric.mem_nhdsWithin_iff.mp (h t ht)
  exact ⟨fun t => r t/2,fun t ht => half_pos (hr t ht),fun t ht x hx i =>
    H t ht ⟨by rw [Metric.mem_ball,Real.dist_eq]; exact i.trans_lt (half_lt_self (hr t ht)),hx⟩⟩

theorem byControl (l : a < b) (h : ∀ e : ℝ, 0 < e → ∃ B, Controls f F B a b ∧ B b-B a < e) :
    HasG f a b (F b-F a) := by
  apply (strictG l).mpr; intro e he
  obtain ⟨B,⟨m,H⟩,z⟩ := h e he
  obtain ⟨δ,d,D⟩ := localGauge H
  refine ⟨δ,d,fun P p i => lt_of_le_of_lt (payPanels (B := B) p ?_) z⟩
  intro I j
  obtain ⟨w,t,s⟩ := panelIn p I j
  have k := D _ (s t)
  have u := left_mem_Icc.mpr w.le; have v := right_mem_Icc.mpr w.le
  exact p294_l15 t.1 t.2 (m (s u) (s t) t.1) (m (s t) (s v) t.2)
    (k _ (s u) (inWindow.mp (i I j u))) (k _ (s v) (inWindow.mp (i I j v)))

def jump (y x : ℝ) := if x < y then (0:ℝ) else if x = y then 1 else 2

theorem jumpBounds (y x : ℝ) : 0 ≤ jump y x ∧ jump y x ≤ 2 := by unfold jump; split_ifs <;> norm_num

theorem smallJumps (h : E.Countable) (he : 0 < e) : ∃ A : ℝ → ℝ, Monotone A ∧ A b-A a ≤ e ∧
    ∀ t ∈ E, ∃ r > 0, ∀ x : ℝ, x ≠ t → r ≤ |A x-A t| := by
  obtain ⟨w,p,c,H,k⟩ := h.exists_pos_hasSum_le (show 0 < e/2 by positivity)
  let q (x : ℝ) (i : E) := w i*jump i x
  have s (x) : Summable (q x) := (H.summable.mul_right 2).of_nonneg_of_le
    (fun i => mul_nonneg (p _).le (jumpBounds i x).1)
    (fun i => mul_le_mul_of_nonneg_left (jumpBounds i x).2 (p _).le)
  have m {x y} (l : x ≤ y) (i : E) : q x i ≤ q y i := by
    apply mul_le_mul_of_nonneg_left _ (p _).le; unfold jump; split_ifs <;> grind
  let A x := ∑' i, q x i
  have M : Monotone A := fun _ _ l => (s _).tsum_le_tsum (m l) (s _)
  refine ⟨A,M,?_,fun t ht => ⟨w t,p _,fun x hx => ?_⟩⟩
  · have L : 0 ≤ A a := tsum_nonneg fun i => mul_nonneg (p _).le (jumpBounds i a).1
    have U : A b ≤ c*2 := hasSum_le (f := q b) (g := fun i : E => w i * 2) (fun i => mul_le_mul_of_nonneg_left (jumpBounds i b).2 (p _).le)
      (s b).hasSum (H.mul_right 2)
    linarith
  have grow {u v} (l : u ≤ v) (k : jump t u + 1 ≤ jump t v) : w t ≤ A v-A u := by
    unfold A; rw [← (s v).tsum_sub (s u)]
    refine le_trans ?_ (((s v).sub (s u)).le_tsum ⟨t,ht⟩ fun i _ => sub_nonneg.mpr (m l i))
    change w t ≤ w t * jump t v - w t * jump t u; nlinarith [p t]
  rcases hx.lt_or_gt with h|h
  · rw [abs_sub_comm]; exact (grow h.le (by simp [jump,h])).trans (le_abs_self _)
  exact (grow h.le (by norm_num [jump,h.ne',h.not_gt])).trans (le_abs_self _)

theorem theorem_10_1_9 (l : a < b) (h : E.Countable) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x) : HasG f a b (F b-F a) := by
  apply byControl l; intro ε he
  obtain ⟨A,m,k,H⟩ := smallJumps (a := a) (b := b) h (half_pos he)
  let r := ε/4/(b-a)
  have w : 0 < b-a := sub_pos.mpr l
  have p : 0 < r := by unfold r; positivity
  let B x := A x + r*x
  have M : Monotone B := m.add (monotone_id.const_mul p.le)
  refine ⟨B,⟨M.monotoneOn _,fun t ht => ?_⟩,?_⟩
  · have step (x) : |A x-A t| + r*|x-t| = |B x-B t| := by
      rcases le_total x t with h|h
      · simp only [abs_of_nonpos (sub_nonpos.mpr (m h)),abs_of_nonpos (sub_nonpos.mpr h),
          abs_of_nonpos (sub_nonpos.mpr (M h))]; unfold B; ring
      simp only [abs_of_nonneg (sub_nonneg.mpr (m h)),abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (M h))]; unfold B; ring
    by_cases i : t ∈ E
    · obtain ⟨z,hz,Z⟩ := H t i
      have T : Tendsto (fun x => |F x-F t-(x-t)*f t|) (𝓝[Icc a b] t) (𝓝 0) := by
        simpa using (((C t ht).tendsto.sub_const (F t)).sub
          ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t |>.mul_const (f t))).abs
      filter_upwards [T.eventually (gt_mem_nhds hz)] with x hx
      rw [← step]; by_cases e : x = t
      · simp [e]
      exact (hx.le.trans (Z x e)).trans (le_add_of_nonneg_right (by positivity))
    filter_upwards [(D t ht i).isLittleO.bound p] with x hx
    rw [← step]; exact le_trans (by simpa [Real.norm_eq_abs,smul_eq_mul] using hx :
      |F x-F t-(x-t)*f t| ≤ r*|x-t|) (le_add_of_nonneg_left (abs_nonneg _))
  unfold B; have eq : r*(b-a) = ε/4 := div_mul_cancel₀ _ w.ne'; linarith

theorem countableG (h : E.Countable) (l : a < b) (z : ∀ t ∈ Icc a b, t ∉ E → f t = 0) : HasG f a b 0 := by
  simpa using theorem_10_1_9 (F := fun _ => (0:ℝ)) (f := f) l h continuousOn_const
    (fun x hx i => by rw [z x hx i]; exact hasDerivWithinAt_const _ _ _)

theorem example_10_1_4_a : HasG dirichlet 0 1 0 ∧ ¬ R dirichlet 0 1 :=
  ⟨countableG (countable_range (fun q : ℚ => (q:ℝ))) zero_lt_one
    fun t _ i => if_pos (show Irrational t from i),exercise_7_1_12⟩

theorem example_10_1_4_b : HasG tall 0 1 0 ∧ ¬ Bnd tall 0 1 ∧ ¬ R tall 0 1 := by
  refine ⟨countableG (countable_range (fun n : ℕ => 1/(n:ℝ))) zero_lt_one
    (fun t _ i => if_neg fun ⟨n,_,e⟩ => i ⟨n,e.symm⟩),?_,exercise_7_2_3⟩
  rintro ⟨M,h,H⟩; obtain ⟨n,hn⟩ := exists_nat_gt (M+1)
  have p : (1:ℝ) < n := by linarith
  have A := H (1/n) ⟨by positivity,one_div_le_one_div_of_le zero_lt_one p.le |>.trans (by norm_num)⟩
  rw [tall,if_pos ⟨n,by exact_mod_cast (show (0:ℝ) < n by linarith),rfl⟩] at A
  simp [one_div] at A; linarith

theorem exercise_10_1_11 : HasG dirichlet 0 1 0 := example_10_1_4_a.1

theorem exercise_10_1_14_a (C : ContinuousOn F (Icc a b)) (he : 0 < e) (t) (ht : t ∈ Icc a b) (k : ℕ) :
    ∃ d > 0, ∀ x ∈ Icc a b, |x-t| ≤ d → |F x-F t| < e/2^(k+2) := by
  obtain ⟨d,p,D⟩ := Metric.continuousWithinAt_iff.mp (C t ht) (e/2^(k+2)) (by positivity)
  refine ⟨d/2,half_pos p,fun x hx i => ?_⟩
  exact D hx (show dist x t < d from i.trans_lt (half_lt_self p))

theorem exercise_10_1_14_b (k : ℕ) (z : f t = 0) (p : |F u-F t| < e/2^(k+2))
    (q : |F v-F t| < e/2^(k+2)) : |F v-F u-f t*(v-u)| < e/2^(k+1) := by
  rw [z,zero_mul,sub_zero]; rw [pow_succ,← div_div] at p q
  linarith [abs_sub_le (F v) (F t) (F u),abs_sub_comm (F u) (F t)]

theorem exercise_10_1_14_c (l : a < b) (h : E.Countable) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x) (z : ∀ x ∈ E, f x = 0)
    (he : 0 < e) (label : ℝ → ℕ) : ∃ δ, Gauge δ a b ∧ ∀ P, Chain a b P → Fine δ P →
      |S f P-(F b-F a)| < e*(b-a+1) ∧ ∀ I ∈ P, I.tag ∈ E →
        |F I.r-F I.l-f I.tag*(I.r-I.l)| < e/2^(label I.tag+1) := by
  obtain ⟨γ,g,K⟩ := (strictG l).mp (theorem_10_1_9 l h C D) (e*(b-a+1)) (mul_pos he (by linarith))
  choose! r R H using fun t i => exercise_10_1_14_a C he t i (label t)
  obtain ⟨d,J⟩ := example_5_5_4_b g (show Gauge r a b from R)
  refine ⟨_,d,fun P p i => ⟨K P p (J P p i).1,fun I j u => ?_⟩⟩
  obtain ⟨w,t,s⟩ := panelIn p I j
  have A := (J P p i).2 I j
  have L := left_mem_Icc.mpr w.le; have U := right_mem_Icc.mpr w.le
  exact exercise_10_1_14_b _ (z _ u) (H _ (s t) _ (s L) (inWindow.mp (A L)))
    (H _ (s t) _ (s U) (inWindow.mp (A U)))

abbrev DirichletGaugeZero := @example_10_1_4_a
abbrev TallGaugeZero := @example_10_1_4_b
abbrev GaugeFirstFundamental := @theorem_10_1_9
abbrev TwoSidedPanelError := @p294_l15
abbrev PrimitiveTelescope := @p294_l19
abbrev ZeroPrimitiveDirichlet := @exercise_10_1_11
abbrev ExceptionalRadius := @exercise_10_1_14_a
abbrev ExceptionalPanel := @exercise_10_1_14_b
abbrev ExceptionalTotal := @exercise_10_1_14_c

end
end Bartle.RealAnalysis.Chapter10

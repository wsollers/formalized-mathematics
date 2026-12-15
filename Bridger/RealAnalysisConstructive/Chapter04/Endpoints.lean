import Bridger.RealAnalysisConstructive.Chapter04.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter
open scoped Topology

variable {a b x y L d e q : ℝ} {f : ℝ → ℝ}

theorem p171_l19 (t : 0 < d) (s : |y-x| < d/4) :
    (b-d/2 ≤ x → b-d < x ∧ b-d < y) ∧
    (x ≤ b-d/2 → x ≤ b-d/4 ∧ y ≤ b-d/4) := by
  obtain ⟨u,v⟩ := abs_lt.mp s
  constructor <;> intro h <;> constructor <;> linarith

theorem p171_l12 (o : a < b) (h : ∀ u v, a ≤ u → u ≤ v → v < b → UC f (Icc u v))
    (l : Tendsto f (𝓝[<] b) (𝓝 L)) : UC f (Ico a b) := by
  intro e p
  obtain ⟨r,t,m⟩ := Metric.tendsto_nhdsWithin_nhds.mp l _ (half_pos p)
  let d := min r (b-a)
  have q : 0 < d := lt_min t (sub_pos.mpr o)
  have z : d ≤ b-a := min_le_right _ _
  have k (x : ℝ) (u : x < b) (v : b-d < x) : |f x-L| < e/2 := by
    rw [← Real.dist_eq]
    apply m u
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [show d ≤ r from min_le_left _ _],by linarith⟩
  obtain ⟨s,w,j⟩ := h a (b-d/4) le_rfl (by linarith) (by linarith) e p
  refine ⟨min s (d/4),lt_min w (by positivity),fun x i y u v => ?_⟩
  obtain ⟨c,g⟩ := lt_min_iff.mp v
  have r' := p171_l19 (b := b) q (show |y-x| < d/4 by rwa [abs_sub_comm])
  rcases le_total (b-d/2) x with t'|t'
  · obtain ⟨l₁,l₂⟩ := r'.1 t'
    have w' := k y u.2 l₂
    rw [abs_sub_comm] at w'
    linarith [abs_sub_le (f x) L (f y),k x i.2 l₁]
  · exact j x ⟨i.1,(r'.2 t').1⟩ y ⟨u.1,(r'.2 t').2⟩ c

theorem lemma_4_2_24 (o : a < b) (h : ∀ u v, a ≤ u → u ≤ v → v < b → UC f (Icc u v))
    (l : Tendsto f (𝓝[<] b) (𝓝 L)) : UC f (Ico a b) ∧ Extension f (Ico a b) (Icc a b) :=
  let k := p171_l12 o h l
  ⟨k,corollary_4_2_13_right o k⟩

theorem p171_l06_counterexample :
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v < 0 → UC (fun _ => 0) (Icc u v)) ∧
    Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[<] 0) (𝓝 0) ∧
    ¬ Extension (fun _ => 0) (Ico 0 0) (Icc 0 0) := by
  refine ⟨fun _ _ _ _ _ => constantUC _ _,tendsto_const_nhds,?_⟩
  simpa only [Ico_self] using (corollary_4_2_16_counterexample (f := fun _ => 0)).2

lemma reflectUC {S T : Set ℝ} (h : UC f S) (k : ∀ x ∈ T, -x ∈ S) :
    UC (fun x => f (-x)) T := by
  intro e p
  obtain ⟨d,q,r⟩ := h e p
  exact ⟨d,q,fun x i y j t => r _ (k x i) _ (k y j) (by rw [neg_sub_neg,abs_sub_comm]; exact t)⟩

theorem p171_l37 (o : a < b) (h : ∀ u v, a < u → u ≤ v → v ≤ b → UC f (Icc u v))
    (l : Tendsto f (𝓝[>] a) (𝓝 L)) : UC f (Ioc a b) ∧ Extension f (Ioc a b) (Icc a b) := by
  have k : Tendsto (fun x => f (-x)) (𝓝[<] (-a)) (𝓝 L) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro e p
    obtain ⟨d,q,t⟩ := Metric.tendsto_nhdsWithin_nhds.mp l e p
    refine ⟨d,q,fun x (i : x < -a) u => t (show a < -x by linarith) ?_⟩
    rw [Real.dist_eq] at u ⊢
    rwa [show -x-a = -(x- -a) by ring,abs_neg]
  have w := p171_l12 (neg_lt_neg o) (fun u v i j t =>
    reflectUC (h (-v) (-u) (by linarith) (neg_le_neg j) (by linarith))
      (fun _ m => ⟨neg_le_neg m.2,neg_le_neg m.1⟩)) k
  have r : UC f (Ioc a b) := by
    simpa only [neg_neg] using reflectUC (T := Ioc a b) w
      (fun _ i => ⟨neg_le_neg i.2,neg_lt_neg i.1⟩)
  exact ⟨r,corollary_4_2_13_left o r⟩

theorem exercise_4_2_4 (h : ∀ u v, a ≤ u → u ≤ v → UC f (Icc u v))
    (l : Tendsto f atTop (𝓝 L)) : UC f (Ici a) :=
  (exercise_4_1_10_local (fun b p => h a b le_rfl p) l).2

theorem p171_l48 : Tendsto (fun x : ℝ => (Real.exp x-1)/x) (𝓝[>] 0) (𝓝 1) := by
  have k : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ (Real.exp x-1)/x ∧ (Real.exp x-1)/x ≤ Real.exp x := by
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    rw [le_div_iff₀ p,div_le_iff₀ p]
    have u := Real.add_one_le_exp (-x)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at u
    exact ⟨by linarith [Real.add_one_le_exp x],by linarith⟩
  have r : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (k.mono fun _ t => t.1) (k.mono fun _ t => t.2)

theorem example_4_2_25 :
    UC (fun x : ℝ => (Real.exp x-1)/x) (Ioc 0 1) ∧
    Extension (fun x => (Real.exp x-1)/x) (Ioc 0 1) (Icc 0 1) := by
  apply p171_l37 one_pos _ p171_l48
  intro u v i _ _
  have r := proposition_4_1_15_2 (example_4_1_10_id (Icc u v))
    ⟨u/2,half_pos i,fun x t => by linarith [le_abs_self x,t.1]⟩
  simpa only [div_eq_mul_inv,one_mul] using exercise_4_1_7_closed
    (exercise_4_1_2_difference (compactUC Real.continuous_exp u v) (constantUC 1 _)) r

theorem p172_l10 (p : 0 < q) (u : 0 < e) {N : ℕ} (n : -Real.log e/q < N)
    (i : 0 < x) (j : x < Real.exp (-(N:ℝ))) : x^q < e := by
  rw [Real.rpow_def_of_pos i,← Real.log_lt_log_iff (Real.exp_pos _) u,Real.log_exp]
  have v := Real.log_lt_log i j
  rw [Real.log_exp] at v
  nlinarith [(div_lt_iff₀ p).mp n]

theorem p172_l07 (p : 0 < q) : Tendsto (fun x : ℝ => x^q) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro e u
  obtain ⟨N,n⟩ := exists_nat_gt (-Real.log e/q)
  refine ⟨_,Real.exp_pos (-(N:ℝ)),fun x (i : 0 < x) j => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos i] at j
  rw [Real.dist_eq,sub_zero,abs_of_pos (Real.rpow_pos_of_pos i _)]
  exact p172_l10 p u n i j

theorem proposition_4_2_26 (p : 0 < q) (o : 0 < b) :
    UC (fun x => x^q) (Ioc 0 b) ∧ Extension (fun x => x^q) (Ioc 0 b) (Icc 0 b) ∧
    UC (fun x => x^q) (Icc 0 b) ∧ (0:ℝ)^q = 0 := by
  have r := compactUC (Real.continuous_rpow_const p.le)
  have k := p171_l37 o (fun u v _ _ _ => r u v) (p172_l07 p)
  exact ⟨k.1,k.2,r _ _,Real.zero_rpow p.ne'⟩

theorem exercise_4_2_6_a (a : ℝ) : UC (fun x => Real.exp (-x)) (Ici a) :=
  exercise_4_2_4 (fun u v _ _ => compactUC (Real.continuous_exp.comp continuous_neg) u v)
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem exercise_4_2_6_b : UC (fun x => Real.exp (-1/x)) (Ioi 0) := by
  let g := fun x : ℝ => Real.exp (-1/x)
  have l : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g,Function.comp_def,div_eq_mul_inv] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))))
  have k (a : ℝ) (p : 0 < a) : UC g (Ici a) := by
    have v := proposition_4_1_15_2 (example_4_1_10_id (Ici a))
      ⟨a/2,half_pos p,fun x (i : a ≤ x) => by linarith [le_abs_self x]⟩
    have m : MapsTo (fun x : ℝ => 1/x) (Ici a) (Ici 0) :=
      fun x i => (one_div_pos.mpr (p.trans_le i)).le
    simpa [Function.comp_def,g,div_eq_mul_inv] using proposition_4_1_12_corrected (exercise_4_2_6_a 0) v m
  obtain ⟨F,v,u,_,_⟩ := (p171_l37 one_pos
    (fun a _ i _ _ => restrictUC (k a i) (fun _ t => t.1)) l).2
  intro e p
  obtain ⟨d,q,r⟩ := v e p
  obtain ⟨s,t,z⟩ := k (1/2) (by norm_num) e p
  refine ⟨min d (min s (1/2)),by positivity,fun x (i : 0 < x) y (j : 0 < y) w => ?_⟩
  obtain ⟨m,n⟩ := lt_min_iff.mp w
  obtain ⟨v,b⟩ := lt_min_iff.mp n
  obtain ⟨c,a⟩ := abs_lt.mp b
  rcases le_total (1/2:ℝ) (min x y) with h|h
  · exact z _ (le_min_iff.mp h).1 _ (le_min_iff.mp h).2 v
  · have hx : x ≤ 1 := by rcases min_le_iff.mp h with h|h <;> linarith
    have hy : y ≤ 1 := by rcases min_le_iff.mp h with h|h <;> linarith
    have a' := r x ⟨i.le,hx⟩ y ⟨j.le,hy⟩ m
    rwa [u ⟨i,hx⟩,u ⟨j,hy⟩] at a'

abbrev EndpointOverlap := @p171_l19
abbrev QuarterRadius := @p171_l12
abbrev CloseRightEndpoint := @lemma_4_2_24
abbrev DegenerateEndpointFailure := @p171_l06_counterexample
abbrev CloseLeftEndpoint := @p171_l37
abbrev EndpointAtInfinity := @exercise_4_2_4
abbrev ExponentialSecantLimit := @p171_l48
abbrev ExtendExponentialSecant := @example_4_2_25
abbrev PositivePowerCutoff := @p172_l10
abbrev VanishAtOrigin := @p172_l07
abbrev ExtendPositivePower := @proposition_4_2_26
abbrev ExponentialDecay := @exercise_4_2_6_a
abbrev FlatExponential := @exercise_4_2_6_b
end
end Bridger.RealAnalysisConstructive.Chapter04

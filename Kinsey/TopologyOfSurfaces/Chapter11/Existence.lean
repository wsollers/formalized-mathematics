import Kinsey.TopologyOfSurfaces.Chapter11.Fields
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
Kinsey, §11.1, printed page 222: integral curves of continuous fields.
Euler polygons for a bounded continuous field are uniformly Lipschitz, so a
subsequence converges, and the limit solves the integral equation.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter11

open Set Filter Topology MeasureTheory BoundedContinuousFunction
noncomputable section

variable {n : ℕ}

private def node (w : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) (h : ℝ) : ℕ → Fin n → ℝ
  | 0 => p
  | k+1 => node w p h k + h • w (node w p h k)

private def slope (w : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) (h s : ℝ) : Fin n → ℝ :=
  w (node w p h (⌈s/h⌉₊-1))

private def polygon (w : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) (h t : ℝ) : Fin n → ℝ :=
  p + ∫ s in (0 : ℝ)..t, slope w p h s

variable {w : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {h M : ℝ}

private theorem slope_measurable : Measurable (slope w p h) :=
  (measurable_from_top (f := fun k : ℕ => w (node w p h (k-1)))).comp
    (measurable_id.div_const h).nat_ceil

private theorem slope_integrable (hM : ∀ x, ‖w x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable (slope w p h) volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun slope_measurable.aestronglyMeasurable
    (Eventually.of_forall fun _ => (hM _).trans (le_abs_self M))

private theorem polygon_sub (hM : ∀ x, ‖w x‖ ≤ M) (a b : ℝ) :
    polygon w p h b - polygon w p h a = ∫ s in a..b, slope w p h s := by
  unfold polygon
  rw [add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (slope_integrable hM _ _) (slope_integrable hM _ _)]

private theorem polygon_lipschitz (hM : ∀ x, ‖w x‖ ≤ M) (a b : ℝ) :
    dist (polygon w p h b) (polygon w p h a) ≤ M*|b-a| := by
  rw [dist_eq_norm,polygon_sub hM]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => hM _

private theorem polygon_node (hM : ∀ x, ‖w x‖ ≤ M) (hh : 0 < h) (k : ℕ) :
    polygon w p h (k*h) = node w p h k := by
  induction k with
  | zero => simp [polygon,node]
  | succ k ih =>
    have e : ∫ s in (k*h)..((k+1 : ℕ)*h), slope w p h s = h • w (node w p h k) := by
      have l : (k : ℝ)*h ≤ (k+1 : ℕ)*h := by gcongr; simp
      rw [intervalIntegral.integral_of_le l,
        setIntegral_congr_fun (g := fun _ => w (node w p h k)) measurableSet_Ioc ?_]
      · rw [setIntegral_const]
        congr 1
        rw [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr l)]
        push_cast; ring
      · intro s hs
        have c : ⌈s/h⌉₊ = k+1 := by
          rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
          constructor
          · rw [lt_div_iff₀ hh]; simpa using hs.1
          · rw [div_le_iff₀ hh]; exact hs.2
        simp only [slope,c,Nat.add_sub_cancel]
    rw [← sub_add_cancel (polygon w p h ((k+1 : ℕ)*h)) (polygon w p h (k*h)),polygon_sub hM,e,ih,
      node,add_comm]

private theorem polygon_near (hM : ∀ x, ‖w x‖ ≤ M) (hh : 0 < h) {s : ℝ} (hs : 0 < s) :
    dist (node w p h (⌈s/h⌉₊-1)) (polygon w p h s) ≤ M*h := by
  rw [← polygon_node hM hh]
  refine (polygon_lipschitz hM _ _).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p)
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have c₀ : 0 < ⌈s/h⌉₊ := Nat.ceil_pos.mpr (div_pos hs hh)
  have c₁ := (div_le_iff₀ hh).mp (Nat.le_ceil (s/h))
  have c₂ := Nat.ceil_lt_add_one (div_pos hs hh).le
  have c₃ : (⌈s/h⌉₊ : ℝ)*h < s+h := by
    calc _ < (s/h+1)*h := by gcongr
      _ = s+h := by field_simp
  rw [Nat.cast_sub c₀,abs_le]
  push_cast
  constructor <;> nlinarith

private theorem forward (hw : Continuous w) (hM : ∀ x, ‖w x‖ ≤ M) (p : Fin n → ℝ) :
    ∃ a : ℝ → Fin n → ℝ, Continuous a ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a t = p + ∫ s in (0 : ℝ)..t, w (a s) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p)
  let d : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hd : ∀ k, 0 < d k := fun _ => Nat.one_div_pos_of_nat
  let F : ℕ → Icc (0 : ℝ) 1 →ᵇ (Fin n → ℝ) := fun k =>
    mkOfCompact ⟨fun t => polygon w p (d k) t,
      (LipschitzWith.of_dist_le_mul (K := ⟨M,hM0⟩) fun x y => by
        exact polygon_lipschitz (p := p) (h := d k) hM y x).continuous⟩
  let A : Set (Icc (0 : ℝ) 1 →ᵇ (Fin n → ℝ)) := {f | ∀ x y, dist (f x) (f y) ≤ M*dist x y}
  have hA : IsClosed A := by
    simp only [A,setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  let B : Set (Icc (0 : ℝ) 1 →ᵇ (Fin n → ℝ)) := A ∩ {f | ∀ x, f x ∈ Metric.closedBall p M}
  have hB : IsCompact B := by
    refine arzela_ascoli₂ (Metric.closedBall p M) (isCompact_closedBall p M) B ?_
      (fun f x hf => hf.2 x) ?_
    · refine hA.inter ?_
      simp only [setOf_forall]
      exact isClosed_iInter fun x => Metric.isClosed_closedBall.preimage (continuous_eval_const x)
    · refine Metric.equicontinuous_of_continuity_modulus (fun x => M*x) ?_ _
        (fun x y f => f.2.1 x y)
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M
  have hF : ∀ k, F k ∈ B := by
    intro k
    constructor
    · intro x y
      exact (polygon_lipschitz hM _ _).trans_eq (by rw [Subtype.dist_eq,Real.dist_eq])
    · intro x
      have z := polygon_lipschitz (p := p) (h := d k) hM 0 (x : ℝ)
      have o : polygon w p (d k) 0 = p := by simp [polygon]
      rw [o,sub_zero,abs_of_nonneg x.2.1] at z
      exact z.trans (mul_le_of_le_one_right hM0 x.2.2)
  obtain ⟨f,-,φ,hφ,hf⟩ := hB.tendsto_subseq hF
  have point : ∀ x : Icc (0 : ℝ) 1, Tendsto (fun k => polygon w p (d (φ k)) x) atTop (𝓝 (f x)) := fun x =>
    ((continuous_eval_const x).tendsto f).comp hf
  have small : Tendsto (fun k => M*d (φ k)) atTop (𝓝 0) := by
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul M
  refine ⟨IccExtend zero_le_one f,f.continuous.Icc_extend',fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ ht]
  refine tendsto_nhds_unique (point ⟨t,ht⟩) ?_
  refine Tendsto.const_add p ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun _ => slope_measurable.aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => hM _)
    intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le ht.1] at hs
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [IccExtend_of_mem _ _ hs1]
  refine (hw.tendsto _).comp ((point ⟨s,hs1⟩).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) small
  rw [dist_comm]
  exact polygon_near hM (hd _) hs.1

private theorem bounded_case (hw : Continuous w) (hM : ∀ x, ‖w x‖ ≤ M) (p : Fin n → ℝ) :
    ∃ c : ℝ → Fin n → ℝ, Continuous c ∧ c 0 = p ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt c (w (c t)) t := by
  obtain ⟨a,ha,ea⟩ := forward hw hM p
  obtain ⟨b,hb,eb⟩ := forward (w := fun x => -w x) hw.neg (by simpa using hM) p
  have a0 : a 0 = p := by simpa using ea 0 (by simp)
  have b0 : b 0 = p := by simpa using eb 0 (by simp)
  let c : ℝ → Fin n → ℝ := fun t => if 0 ≤ t then a t else b (-t)
  have hc : Continuous c := by
    refine Continuous.if_le ha (hb.comp continuous_neg) continuous_const continuous_id ?_
    intro t ht; subst ht; simp [a0,b0]
  have ec : ∀ t ∈ Icc (-1 : ℝ) 1, c t = p + ∫ s in (0 : ℝ)..t, w (c s) := by
    intro t ht
    rcases le_total 0 t with h | h
    · rw [show c t = a t from if_pos h,ea t ⟨h,ht.2⟩]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h] at hs
      simp only [c,if_pos hs.1]
    · have v : ∀ s ≤ 0, c s = b (-s) := by
        intro s hs
        rcases hs.eq_or_lt with rfl | hs
        · simp [c,a0,b0]
        · exact if_neg (not_le.mpr hs)
      rw [v t h,eb (-t) ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩]
      congr 1
      have q := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun s => w (b s))
      rw [intervalIntegral.integral_neg,← intervalIntegral.integral_symm]
      rw [neg_zero] at q
      rw [← q]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_ge h] at hs
      simp only [v s hs.2]
  refine ⟨c,hc,by simp [c,a0],fun t ht => ?_⟩
  have d := ((hw.comp hc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add p
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact ec s (Ioo_subset_Icc_self hs)

theorem p228_l19 (v : (Fin n → ℝ) → Fin n → ℝ) (hv : Continuous v) (p : Fin n → ℝ) :
    ∃ e > (0 : ℝ), ∃ c : ℝ → Fin n → ℝ, c 0 = p ∧
      ∀ t ∈ Ioo (-e) e, HasDerivAt c (v (c t)) t := by
  let r : (Fin n → ℝ) → Fin n → ℝ := fun x => p + (max 1 ‖x-p‖)⁻¹ • (x-p)
  have m : ∀ x, 0 < max 1 ‖x-p‖ := fun _ => lt_max_of_lt_left one_pos
  have hr : Continuous r := by
    have : Continuous fun x : Fin n → ℝ => (max 1 ‖x-p‖)⁻¹ :=
      (continuous_const.max (continuous_id.sub continuous_const).norm).inv₀ fun x => (m x).ne'
    exact continuous_const.add (this.smul (continuous_id.sub continuous_const))
  have br : ∀ x, r x ∈ Metric.closedBall p 1 := by
    intro x
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [r,add_sub_cancel_left]
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (m x).le,inv_mul_le_iff₀ (m x),mul_one]
    exact le_max_right _ _
  have ir : ∀ x ∈ Metric.ball p 1, r x = x := by
    intro x hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    simp [r,max_eq_left hx.le]
  obtain ⟨M,hM⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨c,hc,c0,dc⟩ := bounded_case (w := v ∘ r) (hv.comp hr) (fun x => hM _ (br x)) p
  have near : c ⁻¹' Metric.ball p 1 ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by rw [c0]; exact Metric.ball_mem_nhds p one_pos)
  obtain ⟨e,he,se⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min e 1,lt_min he one_pos,c,c0,fun t ht => ?_⟩
  have ht1 : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1,min_le_right e 1],ht.2.trans_le (min_le_right _ _)⟩
  have hte : c t ∈ Metric.ball p 1 := se (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [ht.1,min_le_left e 1],ht.2.trans_le (min_le_left _ _)⟩)
  have z := dc t ht1
  rwa [Function.comp_apply,ir _ hte] at z
abbrev ContinuousFieldLocalExistence := @p228_l19

end
end Kinsey.TopologyOfSurfaces.Chapter11

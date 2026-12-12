import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.VectorMeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_5_1 (h : ∀ x y, |f x-f y| ≤ (x-y)^2) : ∀ x y, f x = f y := by
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε he
    refine ⟨ε,he,fun z hz ht => ?_⟩
    rw [Real.dist_eq] at ht
    rw [Real.dist_eq,sub_zero,slope_def_field,abs_div]
    have hp : 0 < |z-t| := abs_pos.mpr (sub_ne_zero.mpr hz)
    rw [div_lt_iff₀ hp]
    exact (h z t).trans_lt (by nlinarith [sq_abs (z-t),mul_lt_mul_of_pos_right ht hp])
  have H := fun x => (hd x).differentiableAt
  have d : ∀ x, deriv f x = 0 := fun x => (hd x).deriv
  have u := monotone_of_deriv_nonneg H (fun x => (d x).ge)
  have v := antitone_of_deriv_nonpos H (fun x => (d x).le)
  intro x y
  rcases le_total x y with e|e
  · exact le_antisymm (u e) (v e)
  exact le_antisymm (v e) (u e)
noncomputable abbrev QuadraticModulusForcesConstancy := @exercise_5_1

theorem exercise_5_2 (h : ∀ t ∈ Ioo a b, 0 < deriv f t) :
    StrictMonoOn f (Ioo a b) ∧ ∀ g : ℝ → ℝ, (∀ t ∈ Ioo a b, g (f t) = t) →
    ∀ x ∈ Ioo a b, HasDerivAt g (1/deriv f x) (f x) := by
  have hd t ht := differentiableAt_of_deriv_ne_zero (h t ht).ne'
  have hc : ContinuousOn f (Ioo a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have H := strictMonoOn_of_deriv_pos (convex_Ioo a b) hc (fun t ht => h t (interior_subset ht))
  refine ⟨H,fun g hg x hx => ?_⟩
  have K (ε : ℝ) (he : 0 < ε) : ∀ᶠ y in 𝓝 (f x), f (g y) = y ∧ dist (g y) x < ε := by
    obtain ⟨l,hl,hlx⟩ := exists_between (max_lt hx.1 (show x-ε < x by linarith))
    obtain ⟨r,hxr,hr⟩ := exists_between (lt_min hx.2 (show x < x+ε by linarith))
    have hs : Icc l r ⊆ Ioo a b := fun t ht =>
      ⟨(max_lt_iff.mp hl).1.trans_le ht.1,ht.2.trans_lt (lt_min_iff.mp hr).1⟩
    have hlr := hlx.trans hxr
    filter_upwards [Icc_mem_nhds (H (hs (left_mem_Icc.mpr hlr.le)) hx hlx)
      (H hx (hs (right_mem_Icc.mpr hlr.le)) hxr)] with y hy
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hlr.le (hc.mono hs) hy
    rw [hg t (hs ht),Real.dist_eq,abs_lt]
    exact ⟨rfl,by constructor <;> linarith [ht.1,ht.2,(max_lt_iff.mp hl).2,(lt_min_iff.mp hr).2]⟩
  have cg : ContinuousAt g (f x) := by
    apply Metric.tendsto_nhds.mpr
    rw [hg x hx]
    exact fun ε he => (K ε he).mono fun _ hk => hk.2
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse cg (by rw [hg x hx]; exact (hd x hx).hasDerivAt)
    (h x hx).ne' ((K 1 one_pos).mono fun _ hk => hk.1)
noncomputable abbrev PositiveDerivativeAndDifferentiableInverse := @exercise_5_2

theorem exercise_5_3 (hg : Differentiable ℝ g) (hb : ∀ x, |deriv g x| ≤ m)
    {ε : ℝ} (he : 0 < ε) (hm : ε*m < 1) : Function.Injective (fun x => x+ε*g x) := by
  apply StrictMono.injective
  apply strictMono_of_deriv_pos
  intro x
  rw [((hasDerivAt_id' x).fun_add ((hg x).hasDerivAt.const_mul ε)).deriv]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hb x)).1 he.le]
noncomputable abbrev InjectiveSmallPerturbation := @exercise_5_3

theorem exercise_5_4 (n : ℕ) (c : ℕ → ℝ)
    (h : ∑ i ∈ Finset.range (n+1), c i / (i+1 : ℝ) = 0) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∑ i ∈ Finset.range (n+1), c i*x^i = 0 := by
  let u := fun t : ℝ => ∑ i ∈ Finset.range (n+1), c i/(i+1:ℝ)*t^(i+1)
  have H (t : ℝ) : HasDerivAt u (∑ i ∈ Finset.range (n+1), c i*t^i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    convert! (hasDerivAt_pow (i+1) t).const_mul (c i/(i+1:ℝ)) using 1
    push_cast
    field_simp
  exact exists_hasDerivAt_eq_zero zero_lt_one (fun t _ => (H t).continuousAt.continuousWithinAt)
    (by simp [u,h]) (fun t _ => H t)
noncomputable abbrev PolynomialRootFromIntegratedCoefficients := @exercise_5_4

theorem exercise_5_5 (hf : ∀ x > 0, HasDerivAt f (F x) x) (h : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun x => f (x+1)-f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,ha⟩ := Metric.tendsto_atTop.mp h ε he
  filter_upwards [eventually_gt_atTop (max 0 a)] with t ht
  obtain ⟨u,hu,k⟩ := theorem_5_10 (f := f) (F := F) (show t < t+1 by linarith)
    (fun z hz => (hf z ((max_lt_iff.mp ht).1.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hf z ((max_lt_iff.mp ht).1.trans hz.1))
  rw [k,add_sub_cancel_left,one_mul]
  exact ha u ((max_lt_iff.mp ht).2.trans hu.1).le
noncomputable abbrev VanishingUnitIncrement := @exercise_5_5

theorem exercise_5_6 (hc : ContinuousOn f (Ici 0)) (hd : ∀ t > 0, HasDerivAt f (F t) t)
    (h : f 0 = 0) (hm : MonotoneOn F (Ioi 0)) : MonotoneOn (fun x => f x/x) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|e
  · exact le_rfl
  obtain ⟨u,hu,k⟩ := theorem_5_10 (F := F) hx (hc.mono Icc_subset_Ici_self) (fun t ht => hd t ht.1)
  obtain ⟨v,hv,l⟩ := theorem_5_10 (F := F) e (hc.mono (fun t ht => le_trans hx.le ht.1))
    (fun t ht => hd t (lt_trans hx ht.1))
  rw [h,sub_zero,sub_zero] at k
  rw [div_le_div_iff₀ hx hy]
  have H := hm hu.1 (lt_trans hx hv.1) (hu.2.trans hv.1).le
  have h₁ : 0 < x := hx
  have h₂ : 0 < y := hy
  rw [show f y = (y-x)*F v + f x by linarith,k]
  linarith [mul_le_mul_of_nonneg_left H (mul_nonneg h₁.le (sub_nonneg.mpr e.le))]
noncomputable abbrev IncreasingSecantRatioFromOrigin := @exercise_5_6

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05

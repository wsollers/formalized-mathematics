import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Degenerate

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {s : Set (E n)} {g : E n → ℝ} {x : E n}
variable {H : (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
local notation "T" => exercise_9_30_polynomial 2

theorem helper_stationary_polynomial (o : IsOpen s) (h : x ∈ s)
    (c : ContDiffOn ℝ 3 g s) (z : fderiv ℝ g x = 0) (v : E n) :
    T g x v = g x + fderiv ℝ (fderiv ℝ g) x v v / 2 := by
  have p (k : ℕ) (a : k ≤ 3) := exercise_9_30_expansion (k := k) o h
    (c.of_le (by exact_mod_cast a)) v
  unfold exercise_9_30_polynomial
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ← p 0 (by decide), ← p 1 (by decide), ← p 2 (by decide),
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, z]
  norm_num [Nat.factorial]
  ring
noncomputable abbrev StationaryTaylorPolynomial := @helper_stationary_polynomial

theorem helper_strict_form (sym : ∀ v w, H v w = H w v) (inj : Function.Injective H)
    (nonneg : ∀ v, 0 ≤ H v v) (v : E n) (hv : v ≠ 0) : 0 < H v v := by
  refine lt_of_le_of_ne (nonneg v) (fun eq => hv (inj ?_))
  have m : IsLocalMin (fun u => H u u) v :=
    Filter.Eventually.of_forall (fun u => eq.symm.le.trans (nonneg u))
  have d := (H.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) v)
  ext w
  have j := congrArg (fun L : (E n) →L[ℝ] ℝ => L w) (d.fderiv.symm.trans m.fderiv_eq_zero)
  simp [sym w v] at j
  simp
  linarith
noncomputable abbrev NonsingularSemidefiniteIsDefinite := @helper_strict_form

theorem helper_form_margin (pos : ∀ v, v ≠ 0 → 0 < H v v) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, b * ‖v‖^2 ≤ H v v := by
  have aux : ∃ b : ℝ, 0 < b ∧ ∀ v ∈ sphere (0:E n) 1, b ≤ H v v := by
    rcases (sphere (0:E n) 1).eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    have cont : Continuous (fun v => H v v) := H.continuous.clm_apply continuous_id
    obtain ⟨w,hw,a⟩ := (isCompact_sphere _ _).exists_isMinOn ne cont.continuousOn
    exact ⟨_,pos w (by intro e; simp [e] at hw),fun v hv => a hv⟩
  obtain ⟨b,hb,a⟩ := aux
  refine ⟨b,hb,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have q := a (‖v‖⁻¹ • v) (by simp [norm_smul,hp.ne'])
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at q
  field_simp at q
  nlinarith
noncomputable abbrev PositiveQuadraticMargin := @helper_form_margin

theorem helper_min_form (sym : ∀ v w, H v w = H w v) (inj : Function.Injective H)
    (lim : Tendsto (fun v => (g (x+v) - (g x + H v v / 2)) / ‖v‖^2)
      (𝓝[≠] (0:E n)) (𝓝 0)) :
    IsLocalMin g x ↔ ∀ v, v ≠ 0 → 0 < H v v := by
  constructor
  · intro m
    apply helper_strict_form sym inj
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hp := norm_pos_iff.mpr hv
    have ht : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝[≠] (0:E n)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using! ((continuous_id.smul (continuous_const (y := v))).tendsto
          (0:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact smul_ne_zero (show 0 < r from hr).ne' hv
    have ht' : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_nhdsWithin_iff.mp ht).1.const_add x
    by_contra! neg
    have ev := (lim.comp ht).eventually
      (gt_mem_nhds (show 0 < -(H v v) / (2*‖v‖^2) from div_pos (by linarith) (by positivity)))
    obtain ⟨r,hr,hm,q⟩ := (eventually_mem_nhdsWithin.and ((ht'.eventually m).and ev)).exists
    have h0 : 0 < r := hr
    change g x ≤ g (x+r • v) at hm
    change (g (x+r • v) - (g x + H (r • v) (r • v) / 2)) / ‖r • v‖^2 < _ at q
    rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      norm_smul,Real.norm_eq_abs,abs_of_pos h0] at q
    field_simp at q
    linarith
  · intro pos
    obtain ⟨b,hb,a⟩ := helper_form_margin pos
    have ev := lim.eventually (lt_mem_nhds (show -(b/2) < 0 by linarith))
    obtain ⟨δ,hd,j⟩ := Metric.mem_nhdsWithin_iff.mp ev
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    by_cases h : y = x
    · exact le_of_eq (congrArg g h.symm)
    have ne : y-x ≠ 0 := sub_ne_zero.mpr h
    have q := j (show y-x ∈ ball (0:E n) δ ∩ {0}ᶜ from
      ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hy,ne⟩)
    change -(b/2) < (g (x+(y-x)) - (g x + H (y-x) (y-x)/2)) / ‖y-x‖^2 at q
    rw [add_sub_cancel, lt_div_iff₀ (pow_pos (norm_pos_iff.mpr ne) _)] at q
    change g x ≤ g y
    linarith [a (y-x)]
noncomputable abbrev MinimumByNonsingularQuadratic := @helper_min_form

theorem helper_corrected_9_31 (o : IsOpen s) (h : x ∈ s) (c : ContDiffOn ℝ 3 g s)
    (z : fderiv ℝ g x = 0) (inj : Function.Injective (fderiv ℝ (fderiv ℝ g) x)) :
    (IsLocalMin g x ↔ ∀ v, v ≠ 0 → g x < T g x v) ∧
    (IsLocalMax g x ↔ ∀ v, v ≠ 0 → T g x v < g x) ∧
    (¬ IsLocalExtr g x ↔ (∃ v, T g x v < g x) ∧ (∃ v, g x < T g x v)) := by
  let L := fderiv ℝ (fderiv ℝ g) x
  have sym : ∀ v w, L v w = L w v :=
    (show ContDiffAt ℝ 2 g x from (c.contDiffAt (o.mem_nhds h)).of_le (by decide)).isSymmSndFDerivAt (by simp)
  have form : ∀ v, T g x v = g x + L v v / 2 := helper_stationary_polynomial o h c z
  have lim := exercise_9_30_limit (m := 2) o h (show ContDiffOn ℝ ((2:ℕ)+1 : ℕ) g s from c)
  simp only [form] at lim
  have mi := helper_min_form sym inj lim
  have ns : ∀ v w, (-L) v w = (-L) w v := by intro v w; simp [sym v w]
  have ni : Function.Injective (-L) := fun v w e => inj (neg_injective e)
  have ml : Tendsto (fun v => (-g (x+v) - (-g x + (-L) v v / 2)) / ‖v‖^2)
      (𝓝[≠] (0:E n)) (𝓝 0) := by
    have q := lim.neg
    rw [neg_zero] at q
    apply q.congr'
    filter_upwards with v
    simp only [ContinuousLinearMap.neg_apply]
    ring
  have ma : IsLocalMax g x ↔ ∀ v, v ≠ 0 → L v v < 0 := by
    have tt := helper_min_form (g := fun y => -g y) (x := x) ns ni ml
    simp only [ContinuousLinearMap.neg_apply,neg_pos] at tt
    exact (show IsLocalMax g x ↔ IsLocalMin (fun y => -g y) x from
      ⟨fun m => m.neg,fun m => by simpa using m.neg⟩).trans tt
  have semi : (¬ IsLocalMin g x ↔ ∃ v, L v v < 0) := by
    constructor
    · intro bad
      by_contra! k
      exact bad (mi.mpr (helper_strict_form sym inj k))
    · rintro ⟨v,hv⟩ m
      exact (mi.mp m v (by intro e; simp [e] at hv)).not_gt hv
  have sema : (¬ IsLocalMax g x ↔ ∃ v, 0 < L v v) := by
    constructor
    · intro bad
      by_contra! k
      have u := helper_strict_form ns ni (fun v => by simpa using k v)
      exact bad (ma.mpr (by simpa using u))
    · rintro ⟨v,hv⟩ m
      exact (ma.mp m v (by intro e; simp [e] at hv)).not_gt hv
  have gt (v) : g x < T g x v ↔ 0 < L v v := by rw [form]; constructor <;> intro j <;> linarith
  have lt (v) : T g x v < g x ↔ L v v < 0 := by rw [form]; constructor <;> intro j <;> linarith
  simp only [gt,lt]
  refine ⟨mi,ma,?_⟩
  change ¬ (IsLocalMin g x ∨ IsLocalMax g x) ↔ _
  rw [not_or,semi,sema]
noncomputable abbrev ExtremaFromNonsingularTaylorPolynomial := @helper_corrected_9_31

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09

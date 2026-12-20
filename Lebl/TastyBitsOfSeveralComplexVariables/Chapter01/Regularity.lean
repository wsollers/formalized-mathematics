import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Coordinates
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Filter Function Complex Metric Set
open scoped Topology ContDiff
variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ} {x y : Space n}
  {r M : ℝ} {i j : Fin n}

lemma replace_mem (hr : 0 < r) (hy : y ∈ ball x r) {w : ℂ} (hw : w ∈ ball (x i) r) :
    update y i w ∈ ball x r := by
  refine (dist_pi_lt_iff hr).mpr fun j => ?_
  by_cases h : j = i
  · subst j; simpa using hw
  · rw [update_of_ne h]; exact (dist_pi_lt_iff hr).mp hy j

lemma in_box (ho : IsOpen U) (hf : definition_1_1_2 U f) (hx : x ∈ U) :
    ∃ r M : ℝ, 0 < r ∧ ball x r ⊆ U ∧ ∀ y ∈ ball x r, ‖f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.1 x hx
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hM)
  exact ⟨r, M, hr, fun _ h => (hs h).1, fun _ h => (hs h).2⟩

lemma sliced (hf : definition_1_1_2 U f) (hr : 0 < r) (hs : ball x r ⊆ U)
    (hy : y ∈ ball x r) (i : Fin n) :
    DifferentiableOn ℂ (slice f y i) (ball (x i) r) :=
  fun _ hw => (slice_at hf (hs (replace_mem hr hy hw))).differentiableWithinAt

private lemma twice {g : ℂ → ℂ} {a : ℂ} (hr : 0 < r)
    (h : ∀ t ∈ ball a r, ‖g t‖ ≤ M) :
    MapsTo g (ball a r) (closedBall (g a) (M + M)) :=
  fun w hw => mem_closedBall.mpr (by
    rw [dist_eq_norm_sub]; exact norm_sub_le_of_le (h w hw) (h a (mem_ball_self hr)))

private def cut (x y : Space n) (s : Finset (Fin n)) (j : Fin n) :=
  if j ∈ s then y j else x j

@[simp] private lemma cut_empty (x y : Space n) : cut x y ∅ = x := by funext j; simp [cut]
@[simp] private lemma cut_univ (x y : Space n) : cut x y Finset.univ = y := by funext j; simp [cut]
@[simp] private lemma slice_same (f : Space n → ℂ) (y : Space n) (i : Fin n) (t : ℂ) :
    slice f (update y i t) i = slice f y i := by funext w; simp [slice]

private lemma cut_insert (x y : Space n) (s : Finset (Fin n)) (i : Fin n) :
    cut x y (insert i s) = update (cut x y s) i (y i) := by
  funext j
  by_cases e : j = i <;> simp [e, cut, update_of_ne]

-- The Hölder constant is not needed. At each insertion the same Schwarz bound works.
theorem p015_l90 (ho : IsOpen U) (hf : definition_1_1_2 U f) : ContinuousOn f U := by
  intro x hx
  obtain ⟨r, M, hr, hs, hb⟩ := in_box ho hf hx
  have h (s : Finset (Fin n)) : Tendsto (fun y => f (cut x y s)) (𝓝 x) (𝓝 (f x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x := f x) (f := 𝓝 x))
    | @insert i s hi ih =>
      rw [tendsto_iff_dist_tendsto_zero]
      have ht : Tendsto (fun y : Space n => (M + M) / r * dist (y i) (x i) +
          dist (f (cut x y s)) (f x)) (𝓝 x) (𝓝 0) := by
        simpa using (((continuous_apply i).continuousAt (x := x)).dist
          (continuousAt_const (y := x i)) |>.const_mul ((M + M) / r)).add
          (tendsto_iff_dist_tendsto_zero.mp ih)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [ball_mem_nhds x hr] with y hy
      have hcut : cut x y s ∈ ball x r := (dist_pi_lt_iff hr).mpr fun j => by
        by_cases hj : j ∈ s
        · simpa [cut, hj] using (dist_pi_lt_iff hr).mp hy j
        · simp [cut, hj, hr]
      have hd := sliced hf hr hs hcut i
      have hw : y i ∈ ball (x i) r := (dist_pi_lt_iff hr).mp hy i
      have he : update (cut x y s) i (x i) = cut x y s := by
        simpa [show cut x y s i = x i by simp [cut, hi]] using update_eq_self i (cut x y s)
      refine (dist_triangle _ (f (cut x y s)) _).trans (add_le_add_left ?_ _)
      simpa only [slice, cut_insert, he] using dist_le_div_mul_dist_of_mapsTo_ball hd
        (twice hr fun w hw => hb _ (replace_mem hr hcut hw)) hw
  exact (show ContinuousAt f x by simpa [ContinuousAt] using h Finset.univ).continuousWithinAt
abbrev JointContinuity := @p015_l90

private def quotient (x : Space n) (i : Fin n) (f : Space n → ℂ) (y : Space n) :=
  dslope (slice f y i) (x i) (y i)

-- A second application of Schwarz makes the convergence at the removable pole
-- uniform in the other coordinates. No joint derivative is used at this point.
private lemma quotient_box (hf : definition_1_1_2 U f) (hr : 0 < r)
    (hs : ball x r ⊆ U) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) (i : Fin n) :
    definition_1_1_2 (ball x r) (quotient x i f) := by
  let B := (M + M) / r
  have hq (y) (hy : y ∈ ball x r) :
      DifferentiableOn ℂ (dslope (slice f y i) (x i)) (ball (x i) r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr (sliced hf hr hs hy i)
  have bound (y) (hy : y ∈ ball x r) (t) (ht : t ∈ ball (x i) r) :
      ‖dslope (slice f y i) (x i) t‖ ≤ B :=
    norm_dslope_le_div_of_mapsTo_ball (sliced hf hr hs hy i)
      (twice hr fun w hw => hb _ (replace_mem hr hy hw)) ht
  refine ⟨fun y hy => ⟨B, ?_⟩, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact bound z hz _ ((dist_pi_lt_iff hr).mp hz i)
  intro y hy j
  have hyj : y j ∈ ball (x j) r := (dist_pi_lt_iff hr).mp hy j
  by_cases hij : i = j
  · subst j
    have e : slice (quotient x i f) y i = dslope (slice f y i) (x i) := by
      funext w; simp [slice, quotient]
    rw [e]
    exact (hq y hy).differentiableAt (isOpen_ball.mem_nhds hyj)
  let F (t w : ℂ) := dslope (slice f (update y j w) i) (x i) t
  have hd (t : ℂ) (ht : t ∈ ball (x i) r) (hne : t ≠ x i) :
      DifferentiableOn ℂ (F t) (ball (x j) r) := by
    have h₁ := sliced hf hr hs (replace_mem hr hy ht) j
    have h₂ := sliced hf hr hs (replace_mem hr hy (mem_ball_self (x := x i) hr)) j
    unfold slice at h₁ h₂
    simpa only [F, dslope_of_ne _ hne, slope_def_module, slice, update_comm hij,
      Pi.smul_def, Pi.sub_def] using! (h₁.sub h₂).const_smul (t - x i)⁻¹
  have he : slice (quotient x i f) y j = F (y i) := by
    funext w; simp [slice, quotient, F, update_of_ne hij]
  rw [he]
  by_cases e : y i = x i
  · rw [e]
    have hl : TendstoUniformlyOn F (F (x i)) (𝓝[≠] (x i)) (ball (x j) r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun t => (B + B) / r * dist t (x i)) (𝓝[≠] (x i)) (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
          (s := {x i}ᶜ) (tendsto_id (α := ℂ) (x := 𝓝 (x i)))).dist
          (tendsto_const_nhds (x := x i))).const_mul ((B + B) / r)
      filter_upwards [ht.eventually (gt_mem_nhds hε),
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x i) hr)] with t htε htr
      intro w hw
      have hw' := replace_mem hr hy hw
      rw [dist_comm]
      exact (dist_le_div_mul_dist_of_mapsTo_ball (hq _ hw')
        (twice hr (bound _ hw')) htr).trans_lt htε
    exact (hl.tendstoLocallyUniformlyOn.differentiableOn
      (by filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),
            self_mem_nhdsWithin] with t ht hne using hd t ht hne) isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hyj)
  · exact (hd _ ((dist_pi_lt_iff hr).mp hy i) e).differentiableAt (isOpen_ball.mem_nhds hyj)

private lemma first_order (g : Space n → ℂ) (hg : ContinuousAt g x) (i : Fin n) :
    HasFDerivAt (fun y => (y i - x i) * g y)
      ((ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).smulRight (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hg.eventually (ball_mem_nhds _ hε)] with y hy
  have h : ‖g y - g x‖ < ε := mem_ball_iff_norm.mp hy
  simp only [sub_self, zero_mul, sub_zero, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, ← mul_sub, norm_mul]
  rw [mul_comm]
  exact mul_le_mul h.le (norm_le_pi_norm (y - x) i) (norm_nonneg _) hε.le

def differential (f : Space n → ℂ) (x : Space n) : Space n →L[ℂ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).smulRight (p015_l05 i f x)

theorem total (ho : IsOpen U) (hf : definition_1_1_2 U f) (hx : x ∈ U) :
    HasFDerivAt f (differential f x) x := by
  obtain ⟨r, M, hr, hs, hb⟩ := in_box ho hf hx
  have h (s : Finset (Fin n)) :
      HasFDerivAt (fun y => f (cut x y s))
        (∑ i ∈ s, (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).smulRight (p015_l05 i f x)) x := by
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (𝕜 := ℂ) (f x) x
    | @insert i s hi ih =>
      let g := fun y => quotient x i f (cut x y (insert i s))
      have hc : ContinuousAt g x := by
        have hq := (p015_l90 isOpen_ball (quotient_box hf hr hs hb i)).continuousAt
          (ball_mem_nhds x hr)
        have e : cut x x (insert i s) = x := by ext j; simp [cut]
        exact (show ContinuousAt (quotient x i f) (cut x x (insert i s)) by
          simpa only [e] using hq).comp (f := fun y => cut x y (insert i s)) (by
            refine continuousAt_pi.mpr fun j => ?_
            by_cases hj : j ∈ insert i s <;> simp [cut, hj] <;> first | exact continuousAt_const | exact (show Continuous (fun y : Space n => y j) from continuous_apply _).continuousAt)
      have he : g x = p015_l05 i f x := by
        simp [g, quotient, show cut x x (insert i s) = x by funext j; simp [cut],
          dslope_same, (p015_l36 hf hx i).1]
      rw [Finset.sum_insert hi, ← he]
      convert! (first_order g hc i).add ih using 1
      funext y
      have hxi : update (cut x y s) i (x i) = cut x y s := by
        simpa [show cut x y s i = x i by simp [cut, hi]] using update_eq_self i (cut x y s)
      have hd := sub_smul_dslope (slice f (cut x y s) i) (x i) (y i)
      simp only [smul_eq_mul, slice, hxi] at hd
      simp only [Pi.add_apply, g, quotient, cut_insert, update_self, slice_same]
      rw [hd]
      ring
  simpa [differential] using h Finset.univ

lemma joint (ho : IsOpen U) (hf : definition_1_1_2 U f) : DifferentiableOn ℂ f U :=
  fun _ hx => (total ho hf hx).differentiableAt.differentiableWithinAt

lemma partial_holo (ho : IsOpen U) (hf : definition_1_1_2 U f) (i : Fin n) :
    definition_1_1_2 U (p015_l05 i f) := by
  apply of_joint ho
  intro x hx
  obtain ⟨r, M, hr, hs, hb⟩ := in_box ho hf hx
  have hbound (y) (hy : y ∈ ball x (r / 2)) : ‖p015_l05 i f y‖ ≤ (M + M) / (r / 2) := by
    have hr' : 0 < r / 2 := half_pos hr
    have hy' := ball_subset_ball (half_le_self hr.le) hy
    have e : ball (y i) (r / 2) ⊆ ball (x i) r := by
      intro t ht
      exact (dist_triangle t (y i) (x i)).trans_lt
        (by linarith [mem_ball.mp ht, (dist_pi_lt_iff hr').mp hy i])
    rw [(p015_l36 hf (hs hy') i).1, ← dslope_same]
    exact norm_dslope_le_div_of_mapsTo_ball ((sliced hf hr hs hy' i).mono e)
      (twice hr' fun t ht => hb _ (replace_mem hr hy' (e ht))) (mem_ball_self hr')
  have hloc : definition_1_1_2 (ball x (r / 2)) (p015_l05 i f) := by
    refine ⟨fun y hy => ⟨_, (eventually_mem_set.mpr (isOpen_ball.mem_nhds hy)).mono hbound⟩,
      fun y hy j => ?_⟩
    have hy' := ball_subset_ball (half_le_self hr.le) hy
    by_cases e : i = j
    · subst j
      refine (((sliced hf hr hs hy' i).deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds ((dist_pi_lt_iff hr).mp hy' i))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds ((dist_pi_lt_iff hr).mp hy' i)] with t ht
      simpa using! (p015_l36 hf (hs (replace_mem hr hy' ht)) i).1
    · have hr' := half_pos hr
      have e' : ball y (r / 2) ⊆ ball x r := by
        intro w hw; exact (dist_triangle w y x).trans_lt (by linarith [mem_ball.mp hy, mem_ball.mp hw])
      refine ((quotient_box hf hr' (e'.trans hs) (fun _ hw => hb _ (e' hw)) i).2
        y (mem_ball_self hr') j).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (y j) hr'] with t ht
      simpa [slice, quotient, update_of_ne e, dslope_same] using
        (p015_l36 hf (hs (e' (replace_mem hr' (mem_ball_self hr') ht))) i).1
  exact (total isOpen_ball hloc (mem_ball_self (half_pos hr))).differentiableAt.differentiableWithinAt

lemma complex_smooth (ho : IsOpen U) (hf : definition_1_1_2 U f) :
    ContDiffOn ℂ ∞ f U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr (p015_l90 ho hf)
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨joint ho hf, by simp, contDiffOn_clm_apply.mpr fun v => ?_⟩
    refine (ContDiffOn.sum (s := Finset.univ) (fun i _ =>
      (contDiffOn_const (c := v i)).mul (ih (partial_holo ho hf i)))).congr ?_
    intro z hz
    simp [(total ho hf hz).fderiv, differential, ContinuousLinearMap.sum_apply]

theorem proposition_1_1_3 (ho : IsOpen U) (hf : definition_1_1_2 U f) :
    ContDiffOn ℝ ∞ f U ∧ ∀ i, definition_1_1_2 U (p015_l05 i f) :=
  ⟨(complex_smooth ho hf).restrict_scalars ℝ, partial_holo ho hf⟩
abbrev SmoothAndHolomorphicPartials := @proposition_1_1_3

theorem exercise_1_1_6 (ho : IsOpen U) :
    definition_1_1_2 U f ↔ p014_l43 U f ∧ ∀ a b : Space n,
      DifferentiableOn ℂ (fun t : ℂ => f (t • a + b)) {t | t • a + b ∈ U} := by
  constructor
  · exact fun hf => ⟨hf.1, fun a b => (joint ho hf).comp
      (show Differentiable ℂ (fun t : ℂ => t • a + b) by fun_prop).differentiableOn
      (fun _ h => h)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun x hx i => ?_⟩
    let a : Space n := Pi.single i 1
    let b := update x i 0
    have e : (fun t : ℂ => t • a + b) = fun t => update x i t := by
      funext t j
      by_cases he : j = i <;> simp [he, a, b, Pi.single_apply, update_of_ne]
    have hd := h a b
    change DifferentiableOn ℂ (f ∘ (fun t : ℂ => t • a + b)) ((fun t : ℂ => t • a + b) ⁻¹' U) at hd
    rw [e] at hd
    exact hd.differentiableAt ((ho.preimage (update_diff x i).continuous).mem_nhds (by simpa))
abbrev AffineLineTest := @exercise_1_1_6

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

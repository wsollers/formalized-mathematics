import Trench.IntroductionToRealAnalysis.Chapter03.Comparison

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {s : Set ℝ} {a M L : ℝ} {r : Filter ℝ} [r.NeBot] {u v f g d : ℝ → ℝ}

theorem bounded_zero (h : ∀ᶠ x in r, |f x| ≤ M) (k : Tendsto g r (𝓝 0)) :
    Tendsto (fun x => f x*g x) r (𝓝 0) := by
  apply p202_l118
  intro ε e
  have t := k.abs.const_mul M
  rw [abs_zero,mul_zero] at t
  filter_upwards [h,t.eventually (gt_mem_nhds e)] with x hx i
  rw [sub_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (le_of_lt i)

theorem bounded_primitive (E : RightEnd a s r) (i : LocalOn f s) (k : Conv f a r) :
    ∃ M, ∀ x ∈ s, |area f a x| ≤ M := by
  obtain ⟨L,t⟩ := k
  obtain ⟨c,hc,e,w⟩ := E.base _ (t.abs.eventually (gt_mem_nhds (lt_add_one |L|)))
  obtain ⟨M,m⟩ := isCompact_Icc.bddAbove_image (theorem_5_3_3 (i a E.start c hc e.le)).1.abs
  refine ⟨max M (|L|+1),fun x hx => ?_⟩
  rcases le_total x c with z|z
  · exact le_max_of_le_left (m ⟨x,⟨E.lower x hx,z⟩,rfl⟩)
  exact le_max_of_le_right (le_of_lt (w x hx z))

theorem p173_l14 (E : RightEnd a s r) (h : ContinuousOn f s) (j : DerivativesOn g d s)
    (k : LocalOn d s) (x : ℝ) (hx : x ∈ s) :
    area (fun t => f t*g t) a x = area f a x*g x-area (fun t => d t*area f a t) a x := by
  have S := E.segment.out E.start hx
  have l := E.lower _ hx
  have w := theorem_3_3_15 (fun t ht => (j t (S ht)).mono S)
    (exercise_5_3_4 (h.mono S) (left_mem_Icc.mpr l)) (k _ E.start x hx l)
    (lemma_5_2_7 l (h.mono S))
  rw [show (fun t => f t*g t) = (fun t => g t*f t) from funext fun _ => mul_comm _ _,
    show (fun t => d t*area f a t) = (fun t => area f a t*d t) from funext fun _ => mul_comm _ _,
    w,(point f a).2]; ring
abbrev TruncatedPartsAtRegularBase := @p173_l14 -- 173:14-22

theorem primitive_local (E : RightEnd a s r) (h : LocalOn f s) : LocalOn (area f a) s :=
  fun x hx y hy e => lemma_5_2_7 e ((theorem_5_3_3 (h a E.start y hy (E.lower _ hy))).1.mono
    (Icc_subset_Icc (E.lower _ hx) le_rfl))

theorem parts_limit (E : RightEnd a s r) (h : ContinuousOn f s) (j : DerivativesOn g d s)
    (k : Absolute d a s r) (m : ∀ x ∈ s, |area f a x| ≤ M)
    (t : Tendsto (fun x => area f a x*g x) r (𝓝 L)) :
    Absolute (fun t => d t*area f a t) a s r ∧
    ∃ K, Tendsto (area (fun t => d t*area f a t) a) r (𝓝 K) ∧
      Tendsto (area (fun t => f t*g t) a) r (𝓝 (L-K)) := by
  have i := bounded_factor E k (primitive_local E (local_cont E.segment h)) m
  obtain ⟨K,z⟩ := theorem_3_4_9 E i
  exact ⟨i,K,z,(t.sub z).congr' (by
    filter_upwards [E.mem] with x hx using (p173_l14 E h j k.1 x hx).symm)⟩

theorem theorem_3_4_10 (E : RightEnd a s r) (h : ContinuousOn f s) (j : DerivativesOn g d s)
    (k : Absolute d a s r) (m : ∀ x ∈ s, |area f a x| ≤ M) (l : Tendsto g r (𝓝 0)) :
    Absolute (fun t => d t*area f a t) a s r ∧
    ∃ K, Tendsto (area (fun t => d t*area f a t) a) r (𝓝 K) ∧
      Tendsto (area (fun t => f t*g t) a) r (𝓝 (-K)) := by
  have w : ∀ᶠ x in r, |area f a x| ≤ M := by filter_upwards [E.mem] with x hx using m x hx
  simpa using parts_limit E h j k m (bounded_zero w l)
abbrev DirichletWithCompanionIntegral := @theorem_3_4_10 -- 173:3-34

theorem exercise_3_4_17_b (E : RightEnd a s r) (j : DerivativesOn g d s)
    (k : LocalOn d s) (m : MonotoneOn g s ∨ AntitoneOn g s) (t : Tendsto g r (𝓝 0)) :
    Absolute d a s r := by
  have S : Nonoscillatory d r := by
    rcases m with m|m
    · left
      filter_upwards [E.mem,E.late a E.start] with x hx e
      have A := E.segment.out E.start hx
      have B := right_mem_Icc.mpr e.le
      have z := (m.mono A).derivWithin_nonneg (x := x)
      rwa [((j _ hx).mono A).derivWithin (uniqueDiffOn_Icc e _ B)] at z
    right
    filter_upwards [E.mem,E.late a E.start] with x hx e
    have A := E.segment.out E.start hx
    have B := right_mem_Icc.mpr e.le
    have z := (m.mono A).derivWithin_nonpos (x := x)
    rwa [((j _ hx).mono A).derivWithin (uniqueDiffOn_Icc e _ B)] at z
  refine (exercise_3_4_16 E k S).mp ⟨_,(t.sub_const (g a)).congr' ?_⟩
  filter_upwards [E.mem] with x hx
  have A := E.segment.out E.start hx
  exact (corollary_3_3_13 (fun z hz => (j z (A hz)).mono A) (k a E.start x hx (E.lower _ hx))).symm
abbrev VanishingMonotoneWeightHasIntegrableAbsoluteDerivative := @exercise_3_4_17_b -- 178:18-20

theorem exercise_3_4_29 (E : RightEnd a s r) (F : ContinuousOn f s) (U : ContinuousOn u s)
    (G : ContinuousOn g s) (p : ∀ x ∈ s, 0 < f x)
    (j : DerivativesOn (fun x => u x/f x) d s) (k : Absolute d a s r)
    (t : Conv (fun x => f x*g x) a r) : Conv (fun x => u x*g x) a r := by
  have h := F.mul G
  have i := local_cont E.segment h
  obtain ⟨M,m⟩ := bounded_primitive E i t
  obtain ⟨L,l⟩ := t
  obtain ⟨K,w⟩ := theorem_3_4_9 E k
  have T : Tendsto (fun x => u x/f x) r (𝓝 (K+u a/f a)) := by
    apply (w.add_const _).congr'
    filter_upwards [E.mem] with x hx
    have A := E.segment.out E.start hx
    rw [corollary_3_3_13 (fun z hz => (j z (A hz)).mono A)
      (k.1 a E.start x hx (E.lower _ hx)),sub_add_cancel]
  obtain ⟨_,_,_,B⟩ := parts_limit E h j k m (l.mul T)
  refine ⟨_,B.congr' ?_⟩
  filter_upwards [E.mem] with x hx
  have A := E.segment.out E.start hx
  exact (p188_l43 (lemma_5_2_7 (E.lower x hx) ((U.mul G).mono A))
    (fun z hz => by simp only [Pi.mul_apply]; field_simp [(p _ (A hz)).ne'] <;> ring)).2
abbrev IntegrableDerivativeOfRatioPreservesConvergence := @exercise_3_4_29 -- 181:25-31

theorem theorem_3_4_11 (E : RightEnd a s r) (h : ContinuousOn u s) (w : ¬ Conv u a r)
    (p : ∀ x ∈ s, 0 < v x) (j : DerivativesOn v d s) (t : Tendsto v r atTop)
    (k : Absolute (fun x => d x/v x^2) a s r) : ¬ Conv (fun x => u x*v x) a r := by
  intro z
  have F : ContinuousOn v s := fun x hx => (j _ hx).continuousWithinAt
  have N : Absolute (fun x => -(d x/v x^2)) a s r :=
    ⟨fun x hx y hy e => (exercise_5_2_1 (k.1 x hx y hy e)).1,by simpa using k.2⟩
  have D : DerivativesOn (fun x => 1/v x) (fun x => -(d x/v x^2)) s := by
    intro x hx
    simpa [neg_div,Pi.div_def] using! (hasDerivWithinAt_const x s (1:ℝ)).div (j x hx) (p _ hx).ne'
  have l : Conv (fun x => v x*u x) a r := by simpa only [mul_comm] using z
  simpa using w (by simpa using exercise_3_4_29 E F continuousOn_const h p D N l)
abbrev ContrapositiveReciprocalWeight := @theorem_3_4_11 -- 174:5-17

theorem p174_l15_corrected (t : Tendsto v r atTop) :
    Tendsto (fun x => 1/v x) r (𝓝 0) := by
  simpa [one_div] using! t.inv_tendsto_atTop
abbrev ReciprocalVanishesAtTheGivenEnd := @p174_l15_corrected -- 174:11-17

theorem p174_l15_counterexample :
    ∃ v : ℝ → ℝ, (∀ x ∈ Ico (0:ℝ) 1, 0 < v x) ∧ Tendsto v (𝓝[<] 1) atTop ∧
      ¬ Tendsto (fun x => 1/v x) atTop (𝓝 0) := by
  let v := fun x : ℝ => if x < 1 then (1-x)⁻¹ else 1
  refine ⟨v,fun x hx => by simp [v,hx.2,sub_pos.mpr hx.2],?_,?_⟩
  · have L : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
      have T : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using T.const_sub 1,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hx))
    apply (tendsto_inv_nhdsGT_zero.comp L).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (if_pos (show x < 1 from hx)).symm
  intro k
  have H : Tendsto (fun x => 1/v x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp [v,not_lt.mpr hx]
  exact zero_ne_one (tendsto_nhds_unique k H)
abbrev FiniteEndSaysNothingAboutInfinity := p174_l15_counterexample -- 174:11-17

theorem exercise_3_4_20_a {c b : ℝ} (h : ContinuousOn f (Ici 0)) (e : c < b)
    (k : Absolute (fun x => exp (-c*x)*f x) 0 (Ici 0) atTop) :
    Absolute (fun x => exp (-b*x)*f x) 0 (Ici 0) atTop := by
  have A := local_cont ordConnected_Ici (s := Ici 0) (f := fun x => exp (-(b-c)*x))
    (by fun_prop)
  have B := bounded_factor (infEnd 0) k A (M := 1) (fun x hx => by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr e.le)) hx)
  rw [show (fun x => exp (-b*x)*f x) = (fun x => exp (-c*x)*f x*exp (-(b-c)*x)) from by
    ext x; rw [mul_right_comm,← exp_add]; ring_nf]
  exact B
abbrev LaplaceAbsoluteHalfLine := @exercise_3_4_20_a -- 178:62-68

theorem exercise_3_4_20_b {c b : ℝ} (h : ContinuousOn f (Ici 0)) (e : c < b)
    (k : Conv (fun x => exp (-c*x)*f x) 0 atTop) :
    Conv (fun x => exp (-b*x)*f x) 0 atTop := by
  let g := fun x : ℝ => exp (-(b-c)*x)
  have D : DerivativesOn g (fun x => g x * -(b-c)) (Ici 0) :=
    fun x _ => by simpa [g] using (((hasDerivAt_id' x).const_mul (-(b-c))).exp.hasDerivWithinAt
      (s := Ici 0))
  have H : ContinuousOn (fun x => exp (-c*x)*f x) (Ici 0) := ContinuousOn.mul (by fun_prop) h
  have K : LocalOn (fun x => g x * -(b-c)) (Ici 0) := local_cont ordConnected_Ici (by
    unfold g; fun_prop)
  have M : AntitoneOn g (Ici 0) := fun _ _ _ _ l => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left l (neg_nonpos.mpr (sub_nonneg.mpr e.le)))
  have T : Tendsto g atTop (𝓝 0) := by
    unfold g
    have t := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr e))
    simpa only [Function.comp_def,neg_mul,id_eq] using t
  obtain ⟨_,W⟩ := bounded_primitive (infEnd 0) (local_cont ordConnected_Ici H) k
  obtain ⟨_,_,_,B⟩ := theorem_3_4_10 (infEnd 0) H D
    (exercise_3_4_17_b (infEnd 0) D K (.inr M) T) W T
  rw [show (fun x => exp (-b*x)*f x) = (fun x => exp (-c*x)*f x*g x) from by
    ext x; unfold g; rw [mul_right_comm,← exp_add]; ring_nf]
  exact ⟨_,B⟩
abbrev LaplaceConvergenceHalfLine := @exercise_3_4_20_b -- 178:69-72

end Trench.IntroductionToRealAnalysis.Chapter03

import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Stars
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Reflection
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Complex Filter Set Metric Chapter01 Chapter02 Chapter03 Chapter05
open scoped Topology ComplexConjugate Interval
variable {U V W : Set ℂ} {f g h : ℂ → ℂ} {p : ℂ}

theorem p220_l05 (u : IsOpen U) (n : U.Nonempty) (w : PlaneDomain W)
    (s : U ⊆ W) (d : Holomorphic g W) (e : Holomorphic h W)
    (a : EqOn g f U) (b : EqOn h f U) : EqOn g h W := by
  obtain ⟨z,hz⟩ := n
  exact (analytic w.1 d).eqOn_of_preconnected_of_eventuallyEq (analytic w.1 e)
    w.2.2 (s hz) ((a.trans b.symm).eventuallyEq_of_mem (u.mem_nhds hz))
abbrev UniquenessOnLargerDomain := @p220_l05

theorem p220_l08 : Holomorphic (fun z : ℂ => 1/z) {0}ᶜ ∧
    ¬ ∃ g, Differentiable ℂ g ∧ EqOn g (fun z : ℂ => 1/z) {0}ᶜ := by
  refine ⟨fun z hz => (differentiableAt_const (1:ℂ)).div differentiableAt_fun_id (show z ≠ 0 from hz),?_⟩
  rintro ⟨g,d,e⟩
  have t : Tendsto (fun z : ℂ => z*g z) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using! ((continuousAt_id.mul (d 0).continuousAt).continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
  have k : (fun z : ℂ => z*g z) =ᶠ[𝓝[≠] 0] fun _ => (1:ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [e hz,show z ≠ 0 from hz]
  exact zero_ne_one (tendsto_nhds_unique (t.congr' k) tendsto_const_nhds)
abbrev ReciprocalDoesNotExtend := p220_l08

abbrev p220_l12 := @Chapter07.theorem_7_3_3
abbrev HarmonicReflectionPrecedent := @p220_l12

-- Cut the vertical sides at zero. The two horizontal edges on the seam cancel.
theorem p221_l13 (o : IsOpen U) (c : ContinuousOn f U)
    (d : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) : Holomorphic f U := by
  apply (p027_l15 o).mpr
  apply exercise_3_3_16 o c
  intro x y a b S
  have side (u v : ℂ) (m : Rectangle u v ⊆ U) (l : u.im ≤ v.im)
      (j : v.im ≤ 0 ∨ 0 ≤ u.im) :
      wedgeIntegral u v f + wedgeIntegral v u f = 0 := by
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f u v (c.mono m)
    intro z hz
    have t : z.im ∈ Ioo u.im v.im := by
      simpa only [min_eq_left l,max_eq_right l] using! hz.2
    exact (d z (m ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)
      (j.elim (fun h => (t.2.trans_le h).ne) (fun h => (h.trans_lt t.1).ne'))).differentiableWithinAt
  by_cases j : y.im ≤ 0 ∨ 0 ≤ x.im
  · exact side x y S b.le j
  push_neg at j
  have L := side x ⟨y.re,0⟩ (by
    intro z hz
    apply S
    exact ⟨hz.1, (uIcc_of_le b.le).symm ▸
      (Icc_subset_Icc_right j.1.le (show z.im ∈ Icc x.im 0 by
        simpa only [uIcc_of_le j.2.le] using! hz.2))⟩) j.2.le (.inl le_rfl)
  have R := side ⟨x.re,0⟩ y (by
    intro z hz
    apply S
    exact ⟨hz.1, (uIcc_of_le b.le).symm ▸
      (Icc_subset_Icc_left j.2.le (show z.im ∈ Icc 0 y.im by
        simpa only [uIcc_of_le j.1.le] using! hz.2))⟩) j.1.le (.inr le_rfl)
  have split (r : ℝ) (hr : r ∈ [[x.re,y.re]]) :
      (∫ t : ℝ in x.im..0, f (r+t*I)) + (∫ t : ℝ in 0..y.im, f (r+t*I)) =
      (∫ t : ℝ in x.im..y.im, f (r+t*I)) := by
    have k : ContinuousOn (fun t : ℝ => f (r+t*I)) (Icc x.im y.im) := by
      apply c.comp (by fun_prop)
      intro t ht
      apply S
      rw [Rectangle,uIcc_of_le b.le]; constructor <;> simp [hr,ht]
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le j.2.le]; exact k.mono (Icc_subset_Icc_right j.1.le)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le j.1.le]; exact k.mono (Icc_subset_Icc_left j.2.le)
  rw [wedgeIntegral_add_wedgeIntegral_eq] at L R ⊢
  dsimp only at L R
  rw [← split y.re right_mem_uIcc,← split x.re left_mem_uIcc,smul_add,smul_add]
  linear_combination L + R
abbrev HolomorphicAcrossRealSeam := @p221_l13

theorem p221_l21 {x y z : ℂ} (o : IsOpen U) (c : ContinuousOn f U)
    (d : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (h : Triangle x y z ⊆ U) (a : ∀ w ∈ Triangle x y z, 0 ≤ w.im) :
    (∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), (∀ w ∈ Triangle x y z, w+(t:ℂ)*I ∈ U ∧ 0 < (w+(t:ℂ)*I).im) ∧
      Around (x+t*I) (y+t*I) (z+t*I) f = Around x y z (fun w => f (w+t*I)) ∧
      Around x y z (fun w => f (w+t*I)) = 0) ∧
    TendstoUniformlyOn (fun (t : ℝ) w => f (w+t*I)) f (𝓝[>] 0) (Triangle x y z) ∧
    Around x y z f = 0 := by
  have K : IsCompact (Triangle x y z) :=
    (show ({x,y,z} : Set ℂ).Finite by simp).isCompact_convexHull ℝ
  obtain ⟨r,l,m⟩ := K.exists_cthickening_subset_open o h
  have distShift (w : ℂ) (t : ℝ) (p : 0 < t) : dist (w+t*I) w = t := by
    simp [dist_eq_norm,norm_mul,Real.norm_eq_abs,abs_of_pos p]
  have A (t : ℝ) (p : 0 < t) (q : t < r) (w) (hw : w ∈ Triangle x y z) :
      w+t*I ∈ cthickening r (Triangle x y z) :=
    closedBall_subset_cthickening hw r (mem_closedBall.mpr ((distShift w t p).trans_le q.le))
  refine ⟨?_,?_,theorem_3_2_9 o (p221_l13 o c d) h⟩
  · filter_upwards [Ioo_mem_nhdsGT l] with t ht
    have M (w) (hw : w ∈ Triangle x y z) : w+(t:ℂ)*I ∈ U ∧ 0 < (w+(t:ℂ)*I).im :=
      ⟨m (A t ht.1 ht.2 w hw),by simpa using add_pos_of_nonneg_of_pos (a _ hw) ht.1⟩
    have S (u v : ℂ) : side (u+t*I) (v+t*I) f = side u v (fun w => f (w+t*I)) := by
      unfold side Line definition_3_1_3
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [(edgeD _ _ _).deriv,(edgeD _ _ _).deriv]
      congr 1
      · congr 1; unfold Edge definition_3_1_12; ring
      ring
    refine ⟨M,by simp only [Around,p063_l15,S],?_⟩
    let T := (fun w : ℂ => w+t*I) ⁻¹' (U ∩ {w | 0 < w.im})
    have B : IsOpen T := (o.inter (isOpen_lt continuous_const continuous_im)).preimage (by fun_prop)
    exact theorem_3_2_9 B (fun w hw => (d _ hw.1 (ne_of_gt hw.2)).comp w
      (differentiableAt_id.add_const _)) (fun _ hw => M _ hw)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  obtain ⟨δ,j,s⟩ := Metric.uniformContinuousOn_iff.mp
    (K.cthickening.uniformContinuousOn_of_continuous (c.mono m)) ε e
  filter_upwards [Ioo_mem_nhdsGT (lt_min l j)] with t ht w hw
  exact s _ (self_subset_cthickening _ hw) _ (A t ht.1 (lt_min_iff.mp ht.2).1 _ hw)
    (by rw [dist_comm,distShift _ _ ht.1]; exact (lt_min_iff.mp ht.2).2)
abbrev TranslateUpperTriangle := @p221_l21

def p220_l26 (f : ℂ → ℂ) (z : ℂ) := if 0 ≤ z.im then f z else conj (f (conj z))
abbrev Mirror := p220_l26

theorem p220_l31 (d : DifferentiableAt ℂ f (conj p)) (l : p.im < 0) :
    DifferentiableAt ℂ (Mirror f) p := by
  have H : DifferentiableAt ℂ (conj ∘ f ∘ conj) p := by
    simpa only [conj_conj] using d.conj_conj
  apply H.congr_of_eventuallyEq
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with z hz
  exact if_neg (not_le.mpr hz)
abbrev ReflectedLowerDerivative := @p220_l31

theorem p221_l06 (d : DifferentiableAt ℂ f (conj p)) (l : p.im < 0) :
    Dbar (Mirror f) p = 0 ∧ Dz conj p = 0 ∧ Dbar f (conj p) = 0 :=
  ⟨(p033_l03 (p220_l31 d l)).2.1,(p032_l32 p).2.2.1,(p033_l03 d).2.1⟩
abbrev ReflectedWirtingerEquation := @p221_l06

theorem theorem_10_1_1 (o : IsOpen U) (s : MapsTo conj U U)
    (c : ContinuousOn f (U ∩ {z | 0 ≤ z.im})) (d : Holomorphic f (U ∩ {z | 0 < z.im}))
    (r : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    Holomorphic (Mirror f) U ∧ EqOn (Mirror f) f (U ∩ {z | 0 ≤ z.im}) := by
  refine ⟨p221_l13 o ?_ ?_,fun _ hz => if_pos hz.2⟩
  · apply ContinuousOn.if
    · rintro z ⟨hz,h⟩
      have e : z.im = 0 := (frontier_le_subset_eq continuous_const continuous_im h).symm
      simp [conj_eq_iff_im.mpr e,conj_eq_iff_im.mpr (r z hz e)]
    · simpa [(isClosed_le continuous_const continuous_im).closure_eq] using c
    · apply continuous_conj.comp_continuousOn
      apply c.comp continuous_conj.continuousOn
      rintro z ⟨hz,h⟩
      have e : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const
        (by simpa only [not_le] using h)
      exact ⟨s hz,by simpa⟩
  intro z hz n
  rcases lt_or_gt_of_ne n with a|a
  · exact p220_l31 (d _ ⟨s hz,by simpa⟩) a
  apply (d z ⟨hz,a⟩).congr_of_eventuallyEq
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds a)] with w hw
  exact if_pos (le_of_lt hw)
abbrev SchwarzRealReflection := @theorem_10_1_1

theorem exercise_10_1_5 (d : Differentiable ℂ f)
    (a : ∀ z : ℂ, z.re = 0 → (f z).im = 0)
    (b : ∀ z : ℂ, z.re = 1 → (f z).im = 0) : ∀ z, f (z+2) = f z := by
  have h := Chapter07.exercise_7_3_11 (f := fun z => I * f z) (by fun_prop)
    (fun y => by simp [a _ (show ((y:ℂ)*I).re = 0 by simp)])
    (fun y => by simp [b _ (show (1+(y:ℂ)*I).re = 1 by simp)])
  exact fun z => mul_left_cancel₀ I_ne_zero (h z)
abbrev TwoVerticalRealTraces := @exercise_10_1_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10

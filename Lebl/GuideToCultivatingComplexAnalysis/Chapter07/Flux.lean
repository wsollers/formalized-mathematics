import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Traces

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02 Chapter03 Chapter05
open scoped Real
open Real (circleAverage)
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {u g : ℂ → ℝ} {p : ℂ} {r C : ℝ}

theorem p184_l19 :
    let u := fun z : ℂ => (exp (1/z)).re
    Harmonic u {0}ᶜ ∧ ∀ r : ℝ, 0 < r → Dense (u '' (ball 0 r \ {0})) := by
  intro u
  refine ⟨(p166_l60 isOpen_compl_singleton (F := fun z => exp (1/z))
    (fun z hz => ((differentiableAt_const _).div differentiableAt_id hz).cexp)).1,?_⟩
  intro r a
  apply Metric.dense_iff.mpr
  intro x ε b
  obtain ⟨_,j,⟨z,hz,rfl⟩⟩ := Metric.dense_iff.mp (theorem_5_2_7 p128_l11 a) (x:ℂ) ε b
  refine ⟨_,?_,mem_image_of_mem u hz⟩
  rw [mem_ball,dist_comm,Real.dist_eq]
  simpa [u,dist_eq_norm] using (abs_re_le_norm ((x:ℂ)-exp (1/z))).trans_lt
    (show ‖(x:ℂ)-exp (1/z)‖ < ε by rwa [mem_ball,dist_comm,dist_eq_norm] at j)
abbrev DenseEssentialRealPart := p184_l19

theorem p184_l20 (h : Removable f p ∨ Pole f p) (n : ¬∀ᶠ z in 𝓝[≠] p, f z = 0) :
    ∃ j : ℤ, ∃ v : ℂ → ℝ, HarmonicAt v p ∧
      (∀ᶠ z in 𝓝[≠] p, Real.log ‖f z‖ = v z + j * poleLog p z) ∧
      meromorphicOrderAt f p = j := by
  obtain ⟨j,G,d,b,k,l⟩ := p126_l42 h n
  refine ⟨j,_,d.harmonicAt_log_norm b,?_,l⟩
  filter_upwards [k,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (d.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds b))] with z e m t
  rw [e,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero _ (sub_ne_zero.mpr m)))
    (norm_ne_zero_iff.mpr t),norm_zpow,Real.log_zpow,add_comm]
  rfl
abbrev LogarithmicOrderSplitting := @p184_l20

theorem p184_l37 (h : Harmonic u U) :
    Holomorphic (slope u) U ∧
      ∀ z ∈ U, ∀ F : ℂ → ℂ, DifferentiableAt ℂ F z →
        (re ∘ F) =ᶠ[𝓝 z] u → deriv F z = slope u z :=
  ⟨fun z hz => HarmonicAt.differentiableAt_complex_partial (h z hz),
    fun _ _ _ d e => realSlope d e⟩
abbrev SharedLiftDerivative := @p184_l37

lemma logRadialSlope {z : ℂ} (hz : z ≠ 0) :
    slope (poleLog 0) z = z⁻¹ := by
  let F := fun w : ℂ => log (w/z) + (Real.log ‖z‖ : ℂ)
  have d : HasDerivAt F z⁻¹ z := by
    simpa [F,div_self hz] using (((hasDerivAt_id' z).div_const z).clog
      (by simpa [div_self hz] using one_mem_slitPlane)).add_const (Real.log ‖z‖ : ℂ)
  have e : re ∘ F =ᶠ[𝓝 z] poleLog 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    simp [poleLog,F,log_re,norm_div,Real.log_div
      (norm_ne_zero_iff.mpr (show w ≠ 0 from hw)) (norm_ne_zero_iff.mpr hz)]
  exact (realSlope d.differentiableAt e).symm.trans d.deriv

theorem exercise_7_3_4 (h : Harmonic g (ball 0 1))
    (e : ∀ z ∈ ball (0:ℂ) 1 \ {0}, u z = g z - C*Real.log ‖z‖)
    (a : 0 < r) (b : r < 1) :
    C = -r/(2*π) * ∫ t in (0:ℝ)..2*π,
      (Real.cos t * fderiv ℝ u (circleMap 0 r t) 1 +
        Real.sin t * fderiv ℝ u (circleMap 0 r t) I) := by
  let F := fun z => z*slope g z - (C:ℂ)
  have d : Holomorphic F (ball 0 1) := fun z hz =>
    (differentiableAt_id.mul ((p184_l37 h).1 z hz)).sub_const _
  have S : closedBall (0:ℂ) |r| ⊆ ball 0 1 := closedBall_subset_ball (by rwa [abs_of_pos a])
  have m := HarmonicOnNhd.circleAverage_eq ((p166_l60 isOpen_ball d).1.mono S)
  have t (z) (hz : z ∈ sphere (0:ℂ) r) : F z = z*slope u z := by
    have j : z ∈ ball (0:ℂ) 1 := mem_ball.mpr ((mem_sphere.mp hz).trans_lt b)
    have n : z ≠ 0 := offCenter a hz
    have E : u =ᶠ[𝓝 z] g-C • poleLog 0 := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (show z ∈ ball (0:ℂ) 1 \ {0} from ⟨j,n⟩)] with w hw
      simpa [poleLog] using e w hw
    have P : slope u z = slope g z - (C:ℂ)*slope (poleLog 0) z := by
      have L := ((h z j).1.differentiableAt two_ne_zero).hasFDerivAt
      have T := (((logH 0 z n).1.differentiableAt two_ne_zero).hasFDerivAt).const_smul C
      unfold slope
      rw [E.fderiv_eq,(L.sub T).fderiv]
      simp; ring
    rw [P,logRadialSlope n]
    unfold F; field_simp <;> ring
  have A (t₀ : ℝ) : (re ∘ F) (circleMap 0 r t₀) =
      r * (Real.cos t₀ * fderiv ℝ u (circleMap 0 r t₀) 1 +
        Real.sin t₀ * fderiv ℝ u (circleMap 0 r t₀) I) := by
    rw [Function.comp_apply,t _ (circleMap_mem_sphere 0 a.le t₀),mul_re,
      circleMap_zero_re,circleMap_zero_im]
    simp [slope]; ring
  rw [Real.circleAverage_def,smul_eq_mul] at m
  simp_rw [A] at m
  rw [intervalIntegral.integral_const_mul,Function.comp_apply,
    show F 0 = -(C:ℂ) by simp [F],neg_re,ofReal_re] at m
  rw [div_eq_mul_inv]
  linarith only [m]
abbrev BocherFlux := @exercise_7_3_4

theorem exercise_7_3_9_hint (k : ContinuousOn u {z | 0 ≤ z.im})
    (h : Harmonic u {z | 0 < z.im}) (b : ∀ z : ℂ, z.im = 0 → u z = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z : ℂ, 0 ≤ z.im → (F z).im = u z := by
  obtain ⟨H,e⟩ := theorem_7_3_3 isOpen_univ (mapsTo_univ _ _)
    (k.mono inter_subset_right) (h.mono inter_subset_right) (fun z _ => b z)
  obtain ⟨F,d,j⟩ := H.exists_analyticOnNhd_univ_re_eq
  exact ⟨fun z => I*F z,fun z => (d z trivial).differentiableAt.const_mul _,
    fun z hz => by simpa [← j] using e (show z ∈ univ ∩ {z : ℂ | 0 ≤ z.im} from ⟨trivial,hz⟩)⟩
abbrev EntireImaginaryLift := @exercise_7_3_9_hint

private def westSide : Set ℂ := {z | z.re < 0}
private lemma westOpen : IsOpen westSide := isOpen_lt continuous_re continuous_const
private lemma westConvex : Convex ℝ westSide := convex_halfSpace_lt reCLM.toLinearMap.isLinear _

private lemma mirrorWest (d : Holomorphic f westSide)
    (a : ∀ x : ℝ, x < 0 → (f x).re = 0) (z : ℂ) (hz : z ∈ westSide) :
    f (conj z) = -conj (f z) := by
  let G : ℂ → ℂ := fun w => -conj (f (conj w))
  have k : Holomorphic G westSide := fun w hw => by
    have l : conj w ∈ westSide := by simpa [westSide] using hw
    simpa only [conj_conj] using! (d _ l).conj_conj.neg
  have m : (-1:ℂ) ∈ closure ({w | f w = G w} \ {-1}) := by
    apply mem_closure_iff_nhds.mpr
    intro V hv
    have t : Tendsto (ofReal : ℝ → ℂ) (𝓝[≠] (-1)) (𝓝 (-1)) := by
      simpa using (continuous_ofReal.tendsto (-1)).mono_left
        (nhdsWithin_le_nhds (s := {(-1:ℝ)}ᶜ))
    obtain ⟨x,j,l,b⟩ := ((t.eventually (eventually_mem_set.mpr hv)).and
      (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num)) : ∀ᶠ x in 𝓝[≠] (-1:ℝ), x < 0))).exists
    refine ⟨_,j,?_,by change (x:ℂ) ≠ -1; exact_mod_cast (show x ≠ -1 from l)⟩
    change f x = G x
    apply Complex.ext <;> simp [G,a x b]
  have e := (((p027_l15 westOpen).mp d).analyticOnNhd westOpen).eqOn_of_preconnected_of_mem_closure (((p027_l15 westOpen).mp k).analyticOnNhd westOpen)
      westConvex.isPreconnected (show (-1:ℂ) ∈ westSide by simp [westSide]) m
  simpa [G] using e (show conj z ∈ westSide by simpa [westSide] using hz)

private lemma descendWest {F : ℂ → ℂ} (D : Holomorphic F westSide)
    (P : ∀ z ∈ westSide, F (z+2*π*I) = F z) :
    Holomorphic (F ∘ log) (ball 0 1 \ {0}) := by
  let V := ball (0:ℂ) 1 \ {0}
  have o : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have w (z : ℂ) (hz : z ∈ westSide) (t : ℝ) : z + t*I ∈ westSide := by
    simpa [westSide] using hz
  have Q (z : ℂ) (hz : z ∈ westSide) (n : ℤ) : F (z+n*(2*π*I)) = F z := by
    have K : Function.Periodic (fun t : ℝ => F (z+t*I)) (2*π) := by
      intro t
      simpa [add_mul,add_assoc] using P _ (w z hz t)
    simpa [mul_assoc] using K.int_mul_eq n
  have L (z) (hz : z ∈ V) : log z ∈ westSide := by
    simpa [westSide,log_re] using Real.log_neg (norm_pos_iff.mpr hz.2) (mem_ball_zero_iff.mp hz.1)
  have H : Holomorphic (F ∘ log) V := by
    intro z hz
    have n : z ≠ 0 := hz.2
    let B := fun y : ℂ => log z + log (y/z)
    have Bz : B z = log z := by simp [B,div_self n]
    have T : DifferentiableAt ℂ B z :=
      ((differentiableAt_id.div_const z).clog
        (by simpa [div_self n] using one_mem_slitPlane)).const_add _
    apply ((D _ (Bz.symm ▸ L _ hz : B z ∈ westSide)).comp z T).congr_of_eventuallyEq
    filter_upwards [o.mem_nhds hz] with y hy
    have E : exp (B y) = exp (log y) := by
      have a : y ≠ 0 := hy.2
      simp [B,exp_add,exp_log n,exp_log a,exp_log (div_ne_zero a n),mul_div_cancel₀ _ n]
    obtain ⟨i,r⟩ := exp_eq_exp_iff_exists_int.mp E
    simp only [Function.comp_apply,r,Q _ (L _ hy)]
  exact H

theorem p185_l14 (h : Harmonic u (ball 0 1 \ {0})) :
    ∃ A : ℝ, ∃ ψ : ℂ → ℂ, Holomorphic ψ (ball 0 1 \ {0}) ∧
      ∀ z ∈ ball (0:ℂ) 1 \ {0}, u z = A * Real.log ‖z‖ + (ψ z).re := by
  let T : ℂ := 2*π*I
  have m : MapsTo exp westSide (ball 0 1 \ {0}) := fun w hw =>
    ⟨by simpa [mem_ball,norm_exp,westSide] using hw,exp_ne_zero _⟩
  have k := exercise_7_1_4_a westOpen (fun z _ => differentiableAt_exp) m h
  have b : (-1:ℂ) ∈ westSide := by simp [westSide]
  obtain ⟨G,d⟩ := exercise_3_2_21 westOpen ⟨_,b,westConvex.starConvex b⟩ (p184_l37 k).1
  obtain ⟨F,D,j⟩ := liftFromPrimitive westOpen westConvex.isPreconnected
    (k.contDiffOn.differentiableOn two_ne_zero) d
  have w (z) (hz : z ∈ westSide) : z+T ∈ westSide := by simpa [T,westSide] using hz
  have e (z) (hz : z ∈ westSide) : (F (z+T)).re = (F z).re := by
    have l := j (w _ hz)
    simpa [Function.comp_apply,T,exp_add,exp_two_pi_mul_I] using l.trans
      (show (u ∘ exp) (z+T) = (F z).re by
        simpa [T,exp_add,exp_two_pi_mul_I] using (j hz).symm)
  obtain ⟨a,L⟩ := exercise_2_1_5 westOpen westConvex.isPreconnected
    (f := fun z => (F (z+T)-F z)/I) (fun z hz =>
      (((D _ (w z hz)).comp z (differentiableAt_id.add_const _)).sub (D z hz)).div_const _)
    (fun z hz => by simp [div_im,e _ hz])
  let A := a / (2*π)
  let H := fun z => F z - (A:ℂ)*z
  have P (z) (hz : z ∈ westSide) : H (z+T) = H z := by
    have J : (A:ℂ)*T = (a:ℂ)*I := by
      unfold A T
      push_cast
      field_simp
    unfold H
    rw [mul_add,J,← (div_eq_iff I_ne_zero).mp (L z hz)]
    ring
  refine ⟨A,H ∘ log,descendWest (fun z hz =>
    (D z hz).sub (differentiableAt_id.const_mul _)) P,fun z hz => ?_⟩
  have t : log z ∈ westSide :=
    by simpa [westSide,log_re] using Real.log_neg (norm_pos_iff.mpr hz.2) (mem_ball_zero_iff.mp hz.1)
  have J : (F (log z)).re = u z := by simpa [exp_log (show z ≠ 0 from hz.2)] using j t
  simp [H,J,log_re]
abbrev PuncturedDiscRealLogSplit := @p185_l14

theorem exercise_7_3_8_a (h : Harmonic u (ball 0 1 \ {0}))
    (e : ∀ z ∈ ball (0:ℂ) 1 \ {0}, z.im = 0 → u z = 0) :
    ∃ v, HarmonicConjugate u v (ball 0 1 \ {0}) := by
  let V := ball (0:ℂ) 1 \ {0}
  have o : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have m : MapsTo exp westSide V := fun z hz =>
    ⟨by simpa [mem_ball,norm_exp,westSide] using hz,exp_ne_zero _⟩
  have k := exercise_7_1_4_a westOpen (fun z _ => differentiableAt_exp) m h
  have b : (-1:ℂ) ∈ westSide := by simp [westSide]
  obtain ⟨G,d⟩ := exercise_3_2_21 westOpen ⟨_,b,westConvex.starConvex b⟩ (p184_l37 k).1
  obtain ⟨F,D,j⟩ := liftFromPrimitive westOpen westConvex.isPreconnected
    (k.contDiffOn.differentiableOn two_ne_zero) d
  have w (z : ℂ) (hz : z ∈ westSide) (t : ℝ) : z + t*I ∈ westSide := by
    simpa [westSide] using hz
  have M (t : ℝ) (a : (exp (t*I)).im = 0) (z : ℂ) (hz : z ∈ westSide) :
      F (conj z+t*I) = -conj (F (z+t*I)) := by
    apply mirrorWest (f := fun x => F (x+t*I))
      (fun x hx => (D _ (w _ hx t)).comp x (differentiableAt_id.add_const _)) _ z hz
    intro x hx
    have y := w x (by simpa [westSide]) t
    exact (j y).trans (e _ (m y) (by simp [exp_add,mul_im,a]))
  have P (z : ℂ) (hz : z ∈ westSide) : F (z+2*π*I) = F z := by
    have t := M π (by simp [exp_pi_mul_I]) (conj z-π*I) (by simpa [westSide] using hz)
    have s : F (conj z) = -conj (F z) := by simpa using M 0 (by simp) z hz
    rw [show conj (conj z-π*I)+π*I = z+2*π*I by simp; ring,sub_add_cancel,s] at t
    simpa using t
  have H := descendWest D P
  have L (z) (hz : z ∈ V) : log z ∈ westSide :=
    by simpa [westSide,log_re] using Real.log_neg (norm_pos_iff.mpr hz.2) (mem_ball_zero_iff.mp hz.1)
  refine ⟨im ∘ F ∘ log,ofPair o fun z hz => (H _ hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [o.mem_nhds hz] with w hw
  have A : (F (log w)).re = u w := by simpa [exp_log (show w ≠ 0 from hw.2)] using j (L w hw)
  simp [pair,← A]
abbrev PuncturedAxisConjugate := @exercise_7_3_8_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

import Lebl.BasicAnalysis2.Chapter10.Regions
import Lebl.BasicAnalysis2.Chapter10.Discs
import Lebl.BasicAnalysis2.Chapter09.Leibniz

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Metric Real Filter InnerProductSpace Laplacian Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

variable {f : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {r : ℝ}

theorem p132_l85 (h : HarmonicPlane f U) (d : 0 ≤ r) (k : closedBall z r ⊆ U) :
    Has (fun t => f (circleMap z r t)) 0 (2*π) (2*π*f z) := by
  have c := (HarmonicOnNhd.continuousOn h).comp (continuous_circleMap z r).continuousOn
    (s := Icc 0 (2*π)) (fun t _ => k (circleMap_mem_closedBall z d t))
  refine ⟨lemma_5_2_7 two_pi_pos.le c,?_⟩
  have v : circleAverage f z r = f z :=
    HarmonicOnNhd.circleAverage_eq (fun x hx => h x (k (by rwa [abs_of_nonneg d] at hx)))
  rw [circleAverage_def,smul_eq_mul] at v
  simp only [Function.comp_def] at c
  rw [continuousBridge two_pi_pos.le c,← v,mul_inv_cancel_left₀ two_pi_pos.ne']
abbrev ProperCircularMean := @p132_l85 -- 132:77-133:5 The angular integral exists in the one-dimensional Darboux sense and equals the center value times a full turn, also at radius zero.

theorem p132_l56 (o : IsOpen U) (h : HarmonicPlane f U) (d : 0 < r)
    (k : closedBall z r ⊆ U) :
    Has (fun t => fderiv ℝ f (circleMap z r t) (circleMap 0 1 t)) 0 (2*π) 0 := by
  let S := Icc 0 (2*π) ×ˢ Icc 0 r
  let C := fun p : ℝ × ℝ => circleMap z p.2 p.1
  let F := fun t y => f (circleMap z y t)
  let G := fun t y => fderiv ℝ f (circleMap z y t) (circleMap 0 1 t)
  have v : MapsTo C S U := fun p hp => k ((closedBall_subset_closedBall hp.2.2)
    (circleMap_mem_closedBall z hp.2.1 p.1))
  have c : ContinuousOn C S := by unfold C circleMap; fun_prop
  have w : ContinuousOn (Function.uncurry G) S :=
    (((HarmonicOnNhd.contDiffOn h).continuousOn_fderiv_of_isOpen o (by norm_num)).comp c v).clm_apply
      ((continuous_circleMap 0 1).comp continuous_fst).continuousOn
  have der (t) (ht : t ∈ Icc 0 (2*π)) (y) (hy : y ∈ Icc 0 r) :
      HasDerivWithinAt (F t) (G t y) (Icc 0 r) y := by
    have b : HasDerivAt (fun u => circleMap z u t) (circleMap 0 1 t) y := by
      simpa [circleMap,Complex.real_smul] using
        ((hasDerivAt_id' y).smul_const (circleMap 0 1 t)).const_add z
    have a := ((h (C (t,y)) (v ⟨ht,hy⟩)).1.differentiableAt (by norm_num)).hasFDerivAt
    exact (a.comp_hasDerivAt y b).hasDerivWithinAt
  have a := Chapter09.theorem_9_1_1 two_pi_pos.le
    (show ContinuousOn (Function.uncurry F) S from (HarmonicOnNhd.continuousOn h).comp c v) der w
  have hr := right_mem_Icc.mpr d.le
  have b : HasDerivWithinAt (Chapter09.SliceIntegral 0 (2*π) F) 0 (Icc 0 r) r :=
    (hasDerivAt_const r (2*π*f z)).hasDerivWithinAt.congr_of_mem
      (fun _ hy => (p132_l85 h hy.1 ((closedBall_subset_closedBall hy.2).trans k)).2) hr
  have m := uniqueDiffOn_Icc d r hr
  refine ⟨lemma_5_2_7 two_pi_pos.le ?_,((a.1 r hr).derivWithin m).symm.trans (b.derivWithin m)⟩
  exact w.comp (f := fun t => (t,r)) (by fun_prop) (fun _ ht => ⟨ht,hr⟩)
abbrev RadialDerivativeIntegral := @p132_l56 -- 132:43-76 Differentiate the proper angular integral on the closed radius interval. Uniqueness of the inward derivative at the chosen radius gives zero integral of the radial derivative.

-- Multiplication by -i rotates velocity toward the exterior of the disk.
theorem p132_l32 (o : IsOpen U) (h : HarmonicPlane f U) (d : 0 < r)
    (k : closedBall z r ⊆ U) :
    Has (fun t => fderiv ℝ f (circleMap z r t) (-Complex.I * deriv (circleMap z r) t))
      0 (2*π) 0 := by
  have eq (t : ℝ) : -Complex.I * deriv (circleMap z r) t = r • circleMap 0 1 t := by
    rw [deriv_circleMap,circleMap_zero,circleMap_zero,Complex.real_smul,Complex.ofReal_one]
    linear_combination -(r:ℂ) * Complex.exp (t*Complex.I) * Complex.I_sq
  simp_rw [eq,map_smul,smul_eq_mul]
  have v := p132_l56 o h d k
  simpa only [v.2,mul_zero] using v.1.scale r
abbrev HarmonicBoundaryFlux := @p132_l32 -- 132:32-55 Rotating the positive circular velocity clockwise gives radius times the unit radial vector. The rotated gradient form therefore has zero boundary work.

theorem p132_l23 (h : HarmonicPlane f U) (d : 0 < r) (k : closedBall z r ⊆ U) :
    let D := disc ![z.re,z.im] r
    let L := fun x : Plane => (Δ f) (⟨x 0,x 1⟩ : ℂ)
    OnRegion D L ∧ RegionInt D L = 0 := by
  intro D L
  have j : Jordan D := by
    obtain ⟨a,b,l,u,p,c,e,q⟩ := discStrip ![z.re,z.im] d
    rw [show D = _ from q]
    exact exercise_10_5_3_a p.le c e
  have w (x) (hx : x ∈ D) : L x = 0 := by
    have m : (⟨x 0,x 1⟩ : ℂ) ∈ closedBall z r := by
      rw [mem_closedBall,dist_eq_norm]
      apply le_of_sq_le_sq _ d.le
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      change (x 0-z.re)*(x 0-z.re)+(x 1-z.im)*(x 1-z.im) ≤ r^2
      simpa only [disc,D,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,pow_two] using
        (show (x 0-z.re)^2+(x 1-z.im)^2 ≤ r^2 from le_of_lt hx)
    exact (h _ (k m)).2.eq_of_nhds
  have q : OnRegion D L := proposition_10_5_5 j
    ⟨0,le_rfl,fun x hx => by simp [w x hx]⟩ (continuousOn_const.congr w)
  exact ⟨q,(proposition_10_5_6 j q q 1).1 (Eventually.of_forall w)⟩
abbrev HarmonicAreaFlux := @p132_l23 -- 132:19-32 In real coordinates the Laplacian vanishes everywhere on the open disc, giving a proper Jordan integral of zero.

end Lebl.BasicAnalysis2.Chapter10

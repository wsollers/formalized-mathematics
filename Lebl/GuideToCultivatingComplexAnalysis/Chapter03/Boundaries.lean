import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Parameters
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric Filter Bornology MeasureTheory Chapter02
open scoped Topology Polynomial ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ}

private lemma sideContinuous (c : Continuous f) (a b : ℝ → ℂ) (l : Continuous a)
    (r : Continuous b) : Continuous fun t => side (a t) (b t) f := by
  unfold side Line definition_3_1_3
  simp_rw [(edgeD _ _ _).deriv]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry Edge definition_3_1_12
  fun_prop

theorem exercise_3_2_7 {y z : ℂ} (h : (interior (Triangle x y z)).Nonempty)
    (k : ContinuousOn f (Triangle x y z))
    (d : DifferentiableOn ℂ f (interior (Triangle x y z))) : Around x y z f = 0 := by
  let T := Triangle x y z
  obtain ⟨p,hp⟩ := h
  have j := (p063_l07 x y z).1
  have l : IsClosed T := ((show ({x,y,z} : Set ℂ).Finite by simp).isCompact_convexHull ℝ).isClosed
  obtain ⟨g,c,e⟩ := p059_l15 _ l k
  have D : DifferentiableOn ℂ g (interior T) := d.congr (e.mono interior_subset)
  let a := fun (w : ℂ) (t : ℝ) => t • p + (1-t) • w
  have A (w) : Continuous (a w) := by unfold a; fun_prop
  have C : Continuous (fun t => Around (a x t) (a y t) (a z t) g) :=
    ((sideContinuous c _ _ (A x) (A y)).add (sideContinuous c _ _ (A y) (A z))).add
      (sideContinuous c _ _ (A z) (A x))
  have V : Around x y z g = 0 := by
    have v : Tendsto (fun t => Around (a x t) (a y t) (a z t) g) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have m (w) (hw : w ∈ T) : a w t ∈ interior T :=
        j.1.combo_interior_self_mem_interior hp hw ht.1 (sub_nonneg.mpr ht.2.le) (by ring)
      exact (theorem_3_2_9 isOpen_interior ((p027_l15 isOpen_interior).mpr D)
        ((p063_l07 _ _ _).2 ⟨j.1.interior,m x j.2.1,m y j.2.2.1,m z j.2.2.2⟩)).symm
    simpa [a] using tendsto_nhds_unique (C.continuousWithinAt (x := 0) (s := Ioi 0)) v
  have H (b w : ℂ) (hb : b ∈ T) (hw : w ∈ T) : side b w g = side b w f := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [e (j.1.segment_subset hb hw (edgeMem ht))]
  unfold Around p063_l15 at V
  rwa [H x y j.2.1 j.2.2.1,H y z j.2.2.1 j.2.2.2,H z x j.2.2.2 j.2.1] at V
abbrev ContinuousBoundaryTriangle := @exercise_3_2_7

theorem exercise_3_2_11 (h : Convex ℝ U) (hx : x ∈ frontier U) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ z ∈ U, (x*conj w).re ≤ (z*conj w).re := by
  have e : x ∉ interior (closure U) := by
    intro m
    have A := h.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x,m⟩
    have T : affineSpan ℝ (closure U) ≤ affineSpan ℝ U :=
      affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ U)
        (affineSpan ℝ U).closed_of_finiteDimensional)
    have J := h.interior_nonempty_iff_affineSpan_eq_top.mpr (top_unique (A ▸ T))
    rw [h.interior_closure_eq_interior_of_nonempty_interior J] at m
    exact hx.2 m
  obtain ⟨a,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (closure U)ᶜ by rwa [closure_compl])
  have K (i : ℕ) : ∃ w ∈ sphere (0:ℂ) 1, ∀ z ∈ U,
      (a i * conj w).re ≤ (z*conj w).re := by
    obtain ⟨g,r,H,J⟩ := RCLike.geometric_hahn_banach_point_closed
      (𝕜 := ℂ) h.closure isClosed_closure (m i)
    have v (y : ℂ) : g y = y * g 1 := by simpa using g.map_smul y (1:ℂ)
    have l (z) (hz : z ∈ closure U) : (a i*g 1).re < (z*g 1).re := by
      rw [← v,← v]; exact H.trans (J _ hz)
    have n : g 1 ≠ 0 := by intro q; simpa [q] using l x hx.1
    have p := norm_pos_iff.mpr n
    refine ⟨conj (g 1 / ‖g 1‖),by simp [mem_sphere,norm_div,abs_of_pos p,p.ne'],?_⟩
    intro z hz
    simp only [conj_conj,← mul_div_assoc,div_ofReal_re]
    exact div_le_div_of_nonneg_right (l z (subset_closure hz)).le p.le
  choose w mw L using K
  obtain ⟨y,hy,φ,b,q⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq mw
  refine ⟨y,by rintro rfl; simp at hy,fun z hz => ?_⟩
  have c := continuous_conj.continuousAt.tendsto.comp q
  exact le_of_tendsto_of_tendsto
    (continuous_re.continuousAt.tendsto.comp ((t.comp b.tendsto_atTop).mul c))
    (continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul c))
    (Eventually.of_forall fun i => L (φ i) z hz)
abbrev SupportingLine := @exercise_3_2_11

theorem exercise_3_3_6 (o : IsOpen U) (c : IsPreconnected U)
    (s : closedBall 0 1 ⊆ U) (d : DifferentiableOn ℂ f U)
    (h : ∀ n : ℕ, 0 < n → (∮ w in C(0,1), f w * conj w ^ n) = 0) : EqOn f 0 U := by
  have z := mem_ball_self (x := (0:ℂ)) zero_lt_one
  have v (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    rw [theorem_3_3_4 (d.mono s) n z]
    have j : (∮ w in C(0,1), f w / (w-0)^(n+1)) = 0 := by
      conv_rhs => rw [← h (n+1) (Nat.succ_pos _)]
      apply circleIntegral.integral_congr zero_le_one
      intro w hw
      have k : ‖w‖ = 1 := by simpa [mem_sphere] using hw
      have e : conj w = w⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [Complex.conj_mul',k]; simp
      simp [e,inv_pow,div_eq_mul_inv]
    rw [j,mul_zero]
  apply p049_l48 o c ((corollary_3_3_2 o).mp ((p027_l15 o).mpr d))
    (s (ball_subset_closedBall z))
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
  have j := (theorem_3_3_1 (d.mono (ball_subset_closedBall.trans s))).1 w hw
  simpa [taylor,v] using j.tsum_eq.symm
abbrev CircleMomentsDetermineFunction := @exercise_3_3_6

theorem exercise_3_3_13 (k : Continuous f) (d : Holomorphic f {z | z.im ≠ 0}) :
    Differentiable ℂ f := by
  let X := fun (a b y : ℝ) => ∫ t in a..b, f (t + y*I)
  let Y := fun (a b x : ℝ) => I • (∫ t in a..b, f (x + t*I))
  have E (a b y : ℝ) : X a b 0 - X a b y + Y 0 y b - Y 0 y a = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f a (b+y*I) k.continuousOn (by
        intro z hz
        apply (d z _).differentiableWithinAt
        change z.im ≠ 0
        have v := hz.2
        simp only [ofReal_im,add_im,mul_I_im,ofReal_re,zero_add,mem_Ioo] at v
        rcases le_total 0 y with t|t
        · rw [min_eq_left t] at v; exact v.1.ne'
        rw [max_eq_left t] at v; exact v.2.ne)
    simpa [X,Y] using h
  have S (a b x : ℝ) : Y a b x = Y 0 b x - Y 0 a x := by
    have j : Continuous (fun t : ℝ => f (x+t*I)) := by fun_prop
    unfold Y
    rw [← smul_sub]
    congr 1
    rw [eq_comm,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (j.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  apply differentiableOn_univ.mp
  apply allRectangles isOpen_univ k.continuousOn
  intro z w _
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  change X z.re w.re z.im - X z.re w.re w.im + Y z.im w.im w.re - Y z.im w.im z.re = 0
  rw [S _ _ w.re,S _ _ z.re]
  linear_combination E z.re w.re w.im - E z.re w.re z.im
abbrev RemoveRealLine := @exercise_3_3_13

theorem exercise_3_3_22 {P : ℂ[X]} (h : 0 < P.degree) {r : ℝ} (p : 0 < r)
    (u : ‖P.eval x‖ < r) : ∃ z ∈ connectedComponentIn {w | ‖P.eval w‖ < r} x,
    P.eval z = 0 := by
  let S := {w | ‖P.eval w‖ < r}
  let A := connectedComponentIn S x
  have o : IsOpen S := isOpen_lt P.differentiable.continuous.norm continuous_const
  have m : A ⊆ S := connectedComponentIn_subset _ _
  have k : IsBounded S := isBounded_def.mpr <| mem_of_superset
    ((P.tendsto_norm_atTop h tendsto_norm_cobounded_atTop).eventually (eventually_ge_atTop r))
    (fun y hz h' => (not_lt_of_ge (show r ≤ ‖P.eval y‖ from hz)) (show ‖P.eval y‖ < r from h'))
  have a : x ∈ A := mem_connectedComponentIn u
  obtain ⟨z,hz,v⟩ := (k.subset m).isCompact_closure.exists_isMinOn
    ⟨x,subset_closure a⟩ P.differentiable.continuous.norm.continuousOn
  have Z : z ∈ S := lt_of_le_of_lt (v (subset_closure a)) u
  obtain ⟨w,hw,hw'⟩ := (mem_closure_iff_frequently.mp hz |>.and_eventually
    (connectedComponentIn_mem_nhds (o.mem_nhds Z))).exists
  have e : A = connectedComponentIn S z :=
    (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm
  have l : z ∈ A := by rw [e]; exact mem_connectedComponentIn Z
  refine ⟨z,l,?_⟩
  by_contra n
  have t : IsLocalMin (norm ∘ fun y => P.eval y) z := by
    filter_upwards [o.connectedComponentIn.mem_nhds l] with y hy
    exact v (subset_closure hy)
  have g := exercise_3_3_18_a isOpen_univ isPreconnected_univ P.differentiable.differentiableOn
    (mem_univ z) t n
  obtain ⟨b,hb⟩ := theorem_3_3_11 h
  exact n ((g b (mem_univ b)).symm.trans hb)
abbrev PolynomialSublevelComponentRoot := @exercise_3_3_22

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Filter Complex Metric Bornology Chapter02
open scoped Topology
variable {f F : ℂ → ℂ} {x : ℂ}

private lemma localCoordinate (h : AnalyticAt ℂ F x) (e : ¬F =ᶠ[𝓝 x] fun _ => F x) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : ℂ → ℂ, u 0 = x ∧
      ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt u z ∧ F (u z) = F x + z^n := by
  obtain ⟨n,g,k,a,v,H⟩ := p050_l38 (f := fun z => F z - F x)
    (h.sub analyticAt_const) (sub_self _) (by
      intro j; exact e (j.mono fun _ hz => sub_eq_zero.mp hz))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g x) k
  have bn : b ≠ 0 := by intro j; rw [j,zero_pow k.ne'] at hb; exact v hb.symm
  let P := fun z : ℂ => z^n
  have ap : AnalyticAt ℂ P b := analyticAt_id.pow _
  have dp : deriv P b ≠ 0 := by
    rw [show deriv P b = _ from ((hasDerivAt_id' b).fun_pow n).deriv]
    simp [bn,k.ne']
  let R := ap.hasStrictDerivAt.localInverse P _ b dp
  have j : R (g x) = b := by rw [← hb]; exact (ap.hasStrictDerivAt.eventually_left_inverse dp).self_of_nhds
  have l : ∀ᶠ y in 𝓝 (g x), (R y)^n = y := by
    rw [← hb]; exact ap.hasStrictDerivAt.eventually_right_inverse dp
  have ar : AnalyticAt ℂ R (g x) := by rw [← hb]; exact ap.analyticAt_localInverse dp
  let w := fun z => (z-x)*R (g z)
  have aw : AnalyticAt ℂ w x := (analyticAt_id.sub analyticAt_const).mul (ar.comp a)
  have dw : deriv w x ≠ 0 := by
    have D := ((hasDerivAt_id' x).sub_const x).mul (ar.comp a).differentiableAt.hasDerivAt
    have E : HasDerivAt w b x := by simpa [w, Function.comp_def, j] using! D
    rw [E.deriv]; exact bn
  let u := aw.hasStrictDerivAt.localInverse w _ x dw
  have wx : w x = 0 := by simp [w]
  have ju : u 0 = x := by rw [← wx]; exact (aw.hasStrictDerivAt.eventually_left_inverse dw).self_of_nhds
  have lu : ∀ᶠ z in 𝓝 (0:ℂ), w (u z) = z := by
    rw [← wx]; exact aw.hasStrictDerivAt.eventually_right_inverse dw
  have au : AnalyticAt ℂ u 0 := by rw [← wx]; exact aw.analyticAt_localInverse dw
  have t : Tendsto u (𝓝 0) (𝓝 x) := ju ▸ au.continuousAt.tendsto
  refine ⟨n,k,u,ju,?_⟩
  filter_upwards [au.eventually_continuousAt,lu,t.eventually H,
    t.eventually (a.continuousAt.eventually l)] with z c e h y
  refine ⟨c,?_⟩
  calc
    F (u z) = F x + (u z-x)^n*g (u z) := by rw [← h.2]; ring
    _ = F x + (w (u z))^n := by unfold w; rw [mul_pow,y]
    _ = _ := by rw [e]

private lemma logPotential (d : Differentiable ℂ f) (j : ∀ z, f z ≠ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∃ a, ∀ z, f z = a*exp (F z) := by
  obtain ⟨F,D⟩ := corollary_3_2_12 isOpen_univ
    ⟨0,mem_univ _,(convex_univ : Convex ℝ (univ : Set ℂ)).starConvex (mem_univ _)⟩
    ((d.differentiableOn.deriv isOpen_univ).div d.differentiableOn (fun z _ => j z))
  let G := fun z => f z * exp (-F z)
  have v (z) : HasDerivAt G 0 z := by
    apply ((d z).hasDerivAt.mul (D z (mem_univ z)).neg.cexp).congr_deriv
    simp only [Pi.div_apply]; field_simp [j z]; ring
  obtain ⟨a,h⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
    (show DifferentiableOn ℂ G univ from fun z _ => (v z).differentiableAt.differentiableWithinAt)
    (fun z _ => (v z).deriv)
  exact ⟨F,fun z => (D z (mem_univ _)).differentiableAt,a,fun z => by
    rw [← h z (mem_univ _)]; unfold G; rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]⟩

theorem exercise_3_3_36_b (d : Differentiable ℂ f) (n : ¬∃ a, ∀ z, f z = a)
    (j : ∀ z, f z ≠ 0) {M : ℝ} (p : 0 < M) (hx : ‖f x‖ = M) :
    ¬ IsBounded (connectedComponentIn {z | ‖f z‖ = M} x) := by
  intro B
  let S := {z | ‖f z‖ = M}
  let K := connectedComponentIn S x
  have m : x ∈ K := mem_connectedComponentIn hx
  have L : closure K ⊆ S := closure_minimal (connectedComponentIn_subset _ _) (p081_l30 d M)
  have C : closure K ⊆ K :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure m) L
  obtain ⟨F,D,a,A⟩ := logPotential d j
  obtain ⟨w,hw,h⟩ := B.isCompact_closure.exists_isMaxOn ⟨x,subset_closure m⟩
    (continuous_im.comp D.continuous).continuousOn
  have e : ¬F =ᶠ[𝓝 w] fun _ => F w := by
    intro t
    have u := propagate isOpen_univ isPreconnected_univ D.differentiableOn (mem_univ w) t
    exact n ⟨f w,fun z => by rw [A z,A w,u z (mem_univ z)]⟩
  obtain ⟨k,v,g,G,T⟩ := localCoordinate (D.differentiableOn.analyticAt univ_mem) e
  obtain ⟨b,r⟩ := IsAlgClosed.exists_pow_nat_eq I v
  let u := fun t : ℝ => (t:ℂ)*b
  have cu : Continuous u := by unfold u; fun_prop
  have t : Tendsto u (𝓝 0) (𝓝 0) := by simpa [u] using cu.tendsto 0
  obtain ⟨δ,hδ,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (t.eventually T)
  have R (y) (hy : y ∈ Icc 0 δ) : ContinuousAt g (u y) ∧
      F (g (u y)) = F w + (y:ℂ)^k*I := by
    have q := s (show y ∈ closedBall (0:ℝ) δ by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2)
    exact ⟨q.1,by rw [q.2]; simp [u,mul_pow,r]⟩
  have H : IsPreconnected ((g ∘ u) '' Icc 0 δ) := isPreconnected_Icc.image _ fun y hy =>
    ((R y hy).1.comp cu.continuousAt).continuousWithinAt
  have m' : w ∈ (g ∘ u) '' Icc 0 δ :=
    ⟨0,left_mem_Icc.mpr hδ.le,by simp [u,G]⟩
  have V : (g ∘ u) '' Icc 0 δ ⊆ K := by
    unfold K
    rw [connectedComponentIn_eq (C hw)]
    refine H.subset_connectedComponentIn m' ?_
    rintro _ ⟨y,hy,rfl⟩
    have q : ‖f w‖ = M := L hw
    change ‖f (g (u y))‖ = M
    rw [← q,A,A w,(R y hy).2,exp_add,norm_mul,norm_mul,norm_mul,← ofReal_pow,norm_exp_ofReal_mul_I]
    simp
  have E := h (subset_closure (V (mem_image_of_mem _ (right_mem_Icc.mpr hδ.le))))
  change (F (g (u δ))).im ≤ (F w).im at E
  rw [(R δ (right_mem_Icc.mpr hδ.le)).2,← ofReal_pow] at E
  simp only [add_im, mul_I_im,ofReal_re,add_le_iff_nonpos_right] at E
  exact (pow_pos hδ k).not_ge E
abbrev ModulusComponentsUnbounded := @exercise_3_3_36_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

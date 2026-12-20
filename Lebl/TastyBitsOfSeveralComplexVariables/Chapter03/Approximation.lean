import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Graphs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Metric Chapter01 Chapter02
open scoped Topology ContDiff
variable {n : ℕ}

-- A disc whose boundary has real part as its prescribed value would
-- satisfy 2zF(z)=1+z², an obstruction already visible at the centre.
theorem exercise_3_4_2 :
    p058_l55 true (ball (0:ℂ) 1) ∧ SmoothCR (sphere (0:ℂ) 1) (fun z => z.re) ∧
    ¬ ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (ball 0 1) ∧
      ∀ z ∈ sphere (0:ℂ) 1, F z = z.re := by
  refine ⟨example_2_2_8 _,remark_3_2_5 ?_ ?_,?_⟩
  · rw [← frontier_ball _ one_ne_zero]
    exact fun x h => ⟨_,(p055_l11 x h).1⟩
  · exact fun z _ => ⟨_,⟨univ,univ_mem,isOpen_univ,
      (ofRealCLM.contDiff.comp reCLM.contDiff).contDiffOn⟩,Eventually.of_forall fun _ _ => rfl⟩
  rintro ⟨F,h,e⟩
  let G (z : ℂ) := 2*z*F z - (1+z^2)
  have d : DiffContOnCl ℂ G (ball 0 1) :=
    ⟨(((differentiableOn_const 2).mul differentiableOn_id).mul h.differentiableOn).sub
      ((differentiableOn_const 1).add (differentiableOn_id.pow 2)),
      ((continuousOn_const.mul continuousOn_id).mul h.continuousOn).sub
        (continuousOn_const.add (continuousOn_id.pow 2))⟩
  have b : ‖G 0‖ ≤ 0 := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball d ?_
      (subset_closure (mem_ball_self one_pos))
    rw [frontier_ball _ one_ne_zero]
    intro z hz
    have u : z.re^2 + z.im^2 = 1 := by
      have a : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      rw [sq z.re,sq z.im,← normSq_apply,normSq_eq_norm_sq,a]; norm_num
    unfold G; rw [norm_le_zero_iff,e z hz]
    apply Complex.ext <;> simp [sq] <;> nlinarith
  norm_num [G] at b
abbrev NoDiscExtension := exercise_3_4_2

theorem example_3_3_2 :
    SmoothCR (sphere (0:ℂ) 1) (fun z => z.re) ∧
    ¬ ∃ P : ℕ → ℂ → ℂ, (∀ k, Differentiable ℂ (P k)) ∧
      TendstoUniformlyOn P (fun z => (z.re:ℂ)) atTop (sphere 0 1) := by
  refine ⟨exercise_3_4_2.2.1,?_⟩
  rintro ⟨P,d,h⟩
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp h (1/4) (by norm_num)).exists
  let G (z : ℂ) := 2*z*P k z - (1+z^2)
  have a : Differentiable ℂ G := by have := d k; unfold G; fun_prop
  have b : ‖G 0‖ ≤ 1/2 := by
    refine norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := 1))
      a.diffContOnCl ?_ (subset_closure (mem_ball_self one_pos))
    rw [frontier_ball _ one_ne_zero]
    intro z hz
    have one : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have t : 2*z*(z.re:ℂ) = 1+z^2 := by
      have h' : z.re*z.re + z.im*z.im = 1 := by
        rw [← normSq_apply,normSq_eq_norm_sq,one]; norm_num
      apply Complex.ext <;> simp [sq] <;> nlinarith
    unfold G; rw [← t,← mul_sub,norm_mul,norm_mul,one,← dist_eq_norm_sub,dist_comm]
    norm_num
    linarith [hk z hz]
  norm_num [G] at b
abbrev CircleObstructsApproximation := example_3_3_2

theorem p118_l03 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    let S := sphere (0:ℂ) 1
    let f := fun x : ℂ × E => (x.1.re:ℂ)
    SmoothCR (S ×ˢ univ) f ∧
      ¬ ∃ P : ℕ → ℂ × E → ℂ, (∀ j, Differentiable ℂ (P j)) ∧
        TendstoUniformlyOn P f atTop (S ×ˢ {0}) := by
  intro S f
  let M := S ×ˢ (univ : Set E)
  let L := ContinuousLinearMap.fst ℝ ℂ E
  have eqn (z : ℂ) (hz : z ∈ S) : DefiningFunction ∞ S z radial := by
    unfold S at *
    rw [← frontier_ball _ one_ne_zero] at hz ⊢
    exact (p055_l11 _ hz).1
  have sm : Hypersurface ∞ M := by
    intro p hp
    obtain ⟨_,V,hV,o,d,e⟩ := eqn _ hp.1
    refine ⟨radial ∘ L,hp,L ⁻¹' V,L.continuous.continuousAt.preimage_mem_nhds hV,
      o.preimage L.continuous,d.comp L.contDiff.contDiffOn (mapsTo_preimage _ _),fun y hy =>
      ⟨?_,by simpa [M,L] using (e _ hy).2⟩⟩
    rw [fderiv_comp _ ((d.contDiffAt (o.mem_nhds hy)).differentiableAt (by simp))
      L.differentiableAt,ContinuousLinearMap.fderiv]
    intro z
    apply (e _ hy).1
    ext1 v
    exact DFunLike.congr_fun z (v,0)
  let A := ofRealCLM.comp (reCLM.comp L)
  refine ⟨⟨sm,fun p hp => ⟨A,⟨⟨univ,univ_mem,isOpen_univ,A.contDiff.contDiffOn⟩,
    Eventually.of_forall fun _ _ => rfl⟩,fun r hr v hv => ?_⟩⟩,?_⟩
  · let P := ContinuousLinearMap.fst ℂ ℂ E
    have t := proposition_2_3_2_inclusion hr (eqn _ hp.1) P.differentiableAt
      (show MapsTo P M S from fun _ h => h.1) hv
    rw [show fderiv ℂ Prod.fst p = P from P.fderiv] at t
    have a : fderiv ℝ radial p.1 v.1 = 0 := t.1
    have b : fderiv ℝ radial p.1 (I*v.1) = 0 := t.2
    have z : v.1 = 0 := by
      by_contra ne
      apply (local_data (eqn _ hp.1)).2.1
      ext1 w
      have q : w = (w/v.1).re • v.1 + (w/v.1).im • (I*v.1) := by
        rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,re_add_im,div_mul_cancel₀ _ ne]
      rw [q,map_add,map_smul,map_smul,a,b]
      simp
    rw [p111_l11,ContinuousLinearMap.fderiv]
    simp [A,L,z]
  · rintro ⟨P,d,h⟩
    apply example_3_3_2.2
    refine ⟨fun j z => P j (z,0),fun j => (d j).comp (by fun_prop),?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj z hz using
      hj (z,0) ⟨hz,rfl⟩
abbrev CircleCylinderObstruction := @p118_l03

-- Adjoining the conjugates changes the closure from a proper subalgebra
-- to the whole continuous function algebra.
theorem remark_3_3_3 :
    (polynomialFunctions (sphere (0:ℂ) 1)).starClosure.topologicalClosure = ⊤ := by
  letI : CompactSpace (sphere (0:ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact polynomialFunctions.starClosure_topologicalClosure _
abbrev CircleStarPolynomialDensity := remark_3_3_3

theorem exercise_3_3_1 :
    ∃ p : ℕ → Polynomial ℝ,
      let P := fun k (z : ℂ) => (p k).eval (z.re-z.im) + k * (z.re^2 + z.im^2 - 1)^2
      TendstoUniformlyOn P (fun z => Real.exp (z.re-z.im)) atTop (sphere 0 1) ∧
        ∀ z ∉ sphere (0:ℂ) 1, Tendsto (fun k => P k z) atTop atTop := by
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn
    (-(k:ℝ)) k Real.exp Real.continuous_exp.continuousOn (1/((k:ℝ)+1)) (by positivity)
  have l : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have e (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
    rw [sq z.re,sq z.im,← normSq_apply,normSq_eq_norm_sq]
  refine ⟨p,Metric.tendstoUniformlyOn_iff.mpr ?_,fun z hz => ?_⟩
  · intro ε hε
    filter_upwards [l.eventually (gt_mem_nhds hε),eventually_ge_atTop 2] with k hk h2
    intro z hz
    have m : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have s : (2:ℝ) ≤ k := by exact_mod_cast h2
    have q : z.re-z.im ∈ Icc (-(k:ℝ)) k := by
      have a := abs_le.mp (abs_re_le_norm z)
      have b := abs_le.mp (abs_im_le_norm z)
      constructor <;> linarith
    rw [e,m,one_pow,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,dist_comm,Real.dist_eq]
    exact (hp k _ q).trans hk
  · have a : Tendsto (fun k => (p k).eval (z.re-z.im)) atTop (𝓝 (Real.exp (z.re-z.im))) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [l.eventually (gt_mem_nhds hε),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |z.re-z.im|)]
        with k hk h
      rw [Real.dist_eq]
      exact (hp k _ (abs_le.mp h)).trans hk
    have q : z.re^2 + z.im^2 - 1 ≠ 0 := by
      rw [e]; intro t; apply hz; rw [mem_sphere,dist_zero_right]; nlinarith [norm_nonneg z]
    exact a.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero q))
abbrev RealPolynomialsDivergingOffCircle := exercise_3_3_1

theorem p125_l109 {H : Set (Space n)} (k : IsCompact H) {f : Space n → ℂ}
    (df : Differentiable ℂ f) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (MultiIndex n), ∀ y ∈ H,
      dist (f y) (∑ α ∈ S, p019_l30 (p022_l31 f 0) 0 y α) < ε := by
  obtain ⟨R,b⟩ := k.exists_bound_of_continuousOn continuous_id.continuousOn
  let w : Space n := fun _ => (|R|:ℝ)
  let r : Radius n := ⟨fun _ => |R|+1,fun _ => by positivity⟩
  have h (y) (hy : y ∈ H) (i) : ‖y i‖ ≤ ‖w i‖ := by
    simpa [w] using (norm_le_pi_norm y i).trans ((b _ hy).trans (le_abs_self R))
  have hw : w ∈ Polydisc 0 r := fun i => by simp [mem_ball,w,r]
  have hs : H ⊆ Polydisc 0 r := fun y hy i => by
    rw [mem_ball,Pi.zero_apply,dist_zero_right]
    exact (h y hy i).trans_lt (by simpa [mem_ball] using hw i)
  let t (α : MultiIndex n) (y : Space n) := p019_l30 (p022_l31 f 0) 0 y α
  have sum := (theorem_1_2_1 (a := 0) (r := r) df.continuous.continuousOn
    (of_joint (box_open _ _) df.differentiableOn)).1
  have conv : TendstoUniformlyOn (fun S : Finset (MultiIndex n) => fun y =>
      ∑ α ∈ S, t α y) (fun y => ∑' α, t α y) atTop H := by
    apply tendstoUniformlyOn_tsum (sum _ hw).summable.norm
    intro α y hy
    simp only [t,p019_l30,sub_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left (dominates y w (h y hy) α) (norm_nonneg _)
  obtain ⟨S,s⟩ := (Metric.tendstoUniformlyOn_iff.mp conv ε he).exists
  refine ⟨S,fun y hy => ?_⟩
  have q := s y hy
  rwa [show (∑' α, t α y) = f y from (sum _ (hs hy)).tsum_eq] at q
abbrev EntireTaylorApproximation := @p125_l109

def pack (z : Space n × ℂ) : Space (n+1) := Fin.cons z.2 z.1

-- Apply Weierstrass in the transverse variable with values in C(K,ℂ).
-- Every sampled horizontal slice is entire. The Bernstein combination
-- therefore extends to all complex values of the transverse coordinate.
theorem exercise_3_3_10 {K : Set (Space n × ℂ)} (k : IsCompact K) (m : K ⊆ flat _)
    {f : Space n × ℂ → ℂ} (h : SmoothCR (flat _) f) :
    ∃ (c : ℕ → MultiIndex (n+1) → ℂ) (S : ℕ → Finset (MultiIndex (n+1))),
      TendstoUniformlyOn (fun l z => ∑ α ∈ S l, p019_l30 (c l) 0 (pack z) α) f atTop K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp k
  obtain ⟨R,b⟩ := k.exists_bound_of_continuousOn continuous_snd.continuousOn
  let a := |R|+1
  have ha : 0 < a := by unfold a; positivity
  let t (s : unitInterval) : ℝ := 2*a*s-a
  let L (p : unitInterval × K) : Space n × ℂ := (p.2.val.1,t p.1)
  have cl : Continuous L := by unfold L t; fun_prop
  have cf : Continuous (f ∘ L) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨G,⟨⟨V,v,_,d⟩,e⟩,_⟩ := h.2 (L x) (by simp [flat,L])
    apply ((d.continuousOn.continuousAt v).comp cl.continuousAt).congr
    filter_upwards [cl.continuousAt.eventually e] with y ey
    exact ey (by simp [flat,L])
  let F := (⟨f ∘ L,cf⟩ : C(unitInterval × K,ℂ)).curry
  let u (w : ℂ) := (w+(a:ℂ))/(2*a)
  let G (l : ℕ) (z : Space (n+1)) := ∑ j : Fin (l+1),
    ((l.choose j : ℂ) * (u (z 0))^j.val * (1-u (z 0))^(l-j.val)) *
      f (fun i => z i.succ,t (bernstein.z j))
  have d (l) : Differentiable ℂ (G l) := by
    apply Differentiable.fun_sum
    intro j _
    apply Differentiable.mul
    · unfold u; fun_prop
    · exact (exercise_3_2_6_holomorphic h (t (bernstein.z j))).comp
        (show Differentiable ℂ (fun z : Space (n+1) => fun i : Fin n => z i.succ) by fun_prop)
  have ck : Continuous (@pack n) := by
    apply continuous_pi
    intro i; cases i using Fin.cases <;> simp [pack] <;> fun_prop
  choose S close using fun l : ℕ => p125_l109 (k.image ck) (d l)
    (show 0 < 1/((l:ℝ)+1) by positivity)
  refine ⟨fun l => p022_l31 (G l) 0,S,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [(bernsteinApproximation_uniform F).eventually (ball_mem_nhds _ (half_pos hε)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with l hl he
  intro z hz
  have b' : |z.2.re| ≤ a := (abs_re_le_norm _).trans
    ((b z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  let s : unitInterval := ⟨(z.2.re+a)/(2*a),by
    obtain ⟨lo,hi⟩ := abs_le.mp b'
    exact ⟨div_nonneg (by linarith) (by positivity),(div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩
  have ht : t s = z.2.re := by unfold t s; dsimp; field_simp; ring
  have zz : (z.2.re:ℂ) = z.2 := by apply Complex.ext <;> simp [show z.2.im = 0 from m hz]
  have eu : u z.2 = (s.val:ℂ) := by
    unfold u s; dsimp; push_cast; rw [zz]
  have E : bernsteinApproximation l F s ⟨z,hz⟩ = G l (pack z) := by
    rw [bernsteinApproximation.apply]
    simp [ContinuousMap.sum_apply,bernstein_apply,Complex.real_smul,F,L,G,pack,eu]
  have q := (ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation l F s) (g := F s)
    ⟨z,hz⟩).trans_lt ((ContinuousMap.dist_apply_le_dist s).trans_lt (mem_ball.mp hl))
  rw [E,show F s ⟨z,hz⟩ = f z by simp [F,L,ht,zz],dist_comm] at q
  exact (dist_triangle _ (G l (pack z)) _).trans_lt
    (add_halves ε ▸ add_lt_add q ((close l _ (mem_image_of_mem _ hz)).trans he))
abbrev FlatPolynomialApproximation := @exercise_3_3_10

theorem exercise_3_3_9 (n : ℕ) :
    ¬ RegularOnSubset ω (flat (Space n)) flatCut ∧
    ∀ K : Set (Space n × ℂ), IsCompact K → K ⊆ flat _ →
      ∃ (c : ℕ → MultiIndex (n+1) → ℂ) (S : ℕ → Finset (MultiIndex (n+1))),
        TendstoUniformlyOn (fun l z => ∑ α ∈ S l, p019_l30 (c l) 0 (pack z) α)
          flatCut atTop K := by
  refine ⟨?_,fun K k m => exercise_3_3_10 k m example_3_2_7.2.1⟩
  intro h
  obtain ⟨G,⟨V,v,_,d⟩,e⟩ := h 0 (by simp [flat])
  let L : ℝ →L[ℝ] Space n × ℂ := (0 : ℝ →L[ℝ] Space n).prod ofRealCLM
  have a : AnalyticAt ℝ G (L 0) := by rw [map_zero]; exact (d.contDiffAt v).analyticAt
  apply expNegInvGlue.not_analyticAt_zero
  apply ((reCLM.analyticAt _).comp (a.comp (L.analyticAt 0))).congr
  have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [t.eventually e] with x hx
  have q := hx (by simp [flat,L])
  simpa [flatCut,L] using congrArg Complex.re q
abbrev ApproximationWithoutAnalyticity := exercise_3_3_9

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03

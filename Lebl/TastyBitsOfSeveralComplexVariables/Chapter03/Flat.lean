import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Uniqueness
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set Chapter01 Chapter02
open scoped Topology ContDiff ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def height (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] : H × ℂ →L[ℝ] ℝ :=
  imCLM.comp (ContinuousLinearMap.snd ℝ _ _)

def flat (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := {p : H × ℂ | p.2.im = 0}

lemma height_surj : Function.Surjective (height H) := fun a =>
  ⟨(0,(a:ℂ)*I),by simp [height]⟩

lemma flat_eqn {p : H × ℂ} (hp : p ∈ flat H) {k : WithTop ℕ∞} :
    DefiningFunction k (flat H) p (height H) := by
  refine ⟨hp,univ,univ_mem,isOpen_univ,(height H).contDiff.contDiffOn,fun x _ => ⟨?_,Iff.rfl⟩⟩
  rw [ContinuousLinearMap.fderiv]
  intro h
  have e := DFunLike.congr_fun h ((0:H),I)
  simp [height] at e

theorem p112_l05 (p v : H × ℂ) : v ∈ ComplexTangent (height H) p ↔ v.2 = 0 := by
  unfold ComplexTangent p064_l110
  rw [ContinuousLinearMap.fderiv]
  simp [height,Complex.ext_iff,and_comm]
abbrev FlatComplexTangent := @p112_l05

lemma flat_scalar {g : ℝ → ℂ} (d : ContDiff ℝ ∞ g) :
    SmoothCR (flat H) (fun z => g z.2.re) := by
  let L := reCLM.comp (ContinuousLinearMap.snd ℝ H ℂ)
  refine ⟨fun _ h => ⟨_,flat_eqn h⟩,fun p hp =>
    ⟨g ∘ L,⟨⟨univ,univ_mem,isOpen_univ,(d.comp L.contDiff).contDiffOn⟩,
      Eventually.of_forall fun _ _ => rfl⟩,fun r hr v hv => ?_⟩⟩
  have e := exercise_2_2_3 hr (flat_eqn hp)
  have a : v.2 = 0 := (p112_l05 p v).mp
    ⟨(show v ∈ TangentKernel (height H) p by unfold TangentKernel; rw [← e]; exact hv.1),
      (show I • v ∈ TangentKernel (height H) p by unfold TangentKernel; rw [← e]; exact hv.2)⟩
  unfold p111_l11
  rw [fderiv_comp _ (d.differentiable (by simp) _) L.differentiableAt,ContinuousLinearMap.fderiv]
  simp [L,a]

def flatCut (p : H × ℂ) : ℂ := expNegInvGlue p.2.re

theorem example_3_2_7 :
    Hypersurface ω (flat H) ∧ SmoothCR (flat H) flatCut ∧
    ¬ ∃ (V : Set (H × ℂ)) (G : H × ℂ → ℂ), V ∈ 𝓝 0 ∧ DifferentiableOn ℂ G V ∧
      EqOn G flatCut (V ∩ flat H) := by
  refine ⟨fun _ h => ⟨_,flat_eqn h⟩,flat_scalar (ofRealCLM.contDiff.comp expNegInvGlue.contDiff),?_⟩
  rintro ⟨V,G,hV,d,e⟩
  let L := fun z : ℂ => ((0:H),z)
  have t : Tendsto L (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  apply exercise_3_1_7.2.2.2.2
  refine ⟨G ∘ L,(d.comp (show DifferentiableOn ℂ L (L ⁻¹' V) by unfold L; fun_prop)
    (fun _ q => q)).analyticAt (t hV),?_⟩
  have l : Tendsto (fun x : ℝ => L x) (𝓝 0) (𝓝 0) :=
    t.comp (by simpa using continuous_ofReal.tendsto 0)
  filter_upwards [l hV] with x hx
  simpa [flatCut,L] using e (show L x ∈ V ∩ flat H from ⟨hx,by simp [L,flat]⟩)
abbrev SmoothCRWithoutAmbientExtension := @example_3_2_7

theorem exercise_3_2_6_holomorphic {f : H × ℂ → ℂ} (h : SmoothCR (flat H) f) (t : ℝ) :
    Differentiable ℂ (fun x : H => f (x,t)) := by
  intro x
  let L (y : H) := (y,(t:ℂ))
  have d : Differentiable ℂ L := by unfold L; fun_prop
  have m (y) : L y ∈ flat H := by simp [flat,L]
  obtain ⟨G,⟨⟨V,v,_,c⟩,e⟩,a⟩ := h.2 _ (m x)
  have g := (c.contDiffAt v).differentiableAt (by simp)
  have l := (d x).restrictScalars ℝ
  have eq : (fun y => f (y,t)) =ᶠ[𝓝 x] G ∘ L :=
    ((d x).continuousAt.eventually e).mono fun y q => (q (m y)).symm
  apply DifferentiableAt.congr_of_eventuallyEq _ eq
  apply (p063_l57 (g.comp _ l)).mpr
  intro w
  have dw : fderiv ℝ L x = (ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℂ) :=
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).fderiv
  rw [fderiv_comp _ g l,dw]
  simpa [p111_l11] using a _ (flat_eqn (m x)) (w,0) ((p112_l05 _ _).mpr rfl)
abbrev FlatSlicesHolomorphic := @exercise_3_2_6_holomorphic

theorem exercise_3_2_6_no_peak [Nontrivial H] {f : H × ℂ → ℂ} (h : SmoothCR (flat H) f)
    {p : H × ℂ} (hp : p ∈ flat H) :
    ¬ ∀ᶠ q in 𝓝 p, q ∈ flat H → q ≠ p → ‖f q‖ < ‖f p‖ := by
  rcases p with ⟨x,z⟩
  obtain ⟨t,rfl⟩ : ∃ t : ℝ, (t:ℂ) = z := ⟨z.re,by apply Complex.ext <;> simp [show z.im = 0 from hp]⟩
  intro m
  let L (y : H) := (y,(t:ℂ))
  have c : Continuous L := continuous_id.prodMk continuous_const
  have strict := c.continuousAt (x := x) |>.eventually m
  have mx : IsLocalMax (norm ∘ (f ∘ L)) x := by
    filter_upwards [strict] with y hy
    rcases eq_or_ne y x with rfl | ne
    · exact le_rfl
    exact (hy (by simp [flat,L]) (by simp [L,ne])).le
  have eq := Complex.eventually_eq_of_isLocalMax_norm
    (Eventually.of_forall (exercise_3_2_6_holomorphic h t)) mx
  obtain ⟨y,ne,hy,ey⟩ := (eventually_mem_nhdsWithin.and
    ((strict.and eq).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ)))).exists
  exact (hy (by simp [flat,L]) (by simpa [L] using ne)).ne (congrArg norm ey)
abbrev NoStrictFlatMaximum := @exercise_3_2_6_no_peak

theorem exercise_3_2_6_max :
    ∃ f : H × ℂ → ℂ, SmoothCR (flat H) f ∧ IsMaxOn (norm ∘ f) (flat H) 0 ∧
      ∃ y ∈ flat H, f y ≠ f 0 := by
  let g (t : ℝ) := (Complex.exp (t*I))
  refine ⟨fun p => g p.2.re,flat_scalar ((ofRealCLM.contDiff.mul contDiff_const).cexp),fun y _ => ?_,
    ⟨(0,Real.pi),by simp [flat],?_⟩⟩
  · simp [g,norm_exp]
  · norm_num [g,exp_pi_mul_I]
abbrev NonconstantUnimodularTrace := @exercise_3_2_6_max

def side (L : H × ℂ →L[ℝ] ℝ) := L ⁻¹' Iio 0

lemma side_data (L : H × ℂ →L[ℝ] ℝ) (s : Function.Surjective L) :
    Chapter00.Domain (side L) ∧ SmoothBoundary (side L) ∧ frontier (side L) = {x | L x = 0} := by
  have o : IsOpen (side L) := isOpen_Iio.preimage L.continuous
  have e : frontier (side L) = {x | L x = 0} := by
    rw [side,L.frontier_preimage s,frontier_Iio]; rfl
  obtain ⟨a,ha⟩ := s (-1)
  have nz : L ≠ 0 := by intro h; rw [h] at ha; simp at ha
  refine ⟨⟨o,⟨⟨a,show L a < 0 by rw [ha]; norm_num⟩,
    ((convex_Iio _).linear_preimage L.toLinearMap).isPreconnected⟩⟩,⟨o,fun p hp =>
    ⟨L,⟨hp,univ,univ_mem,isOpen_univ,L.contDiff.contDiffOn,fun x _ =>
      ⟨by rw [ContinuousLinearMap.fderiv]; exact nz,by rw [e]; rfl⟩⟩,?_⟩⟩,e⟩
  filter_upwards with x
  rw [side,L.closure_preimage s,closure_Iio]
  exact ⟨Iff.rfl,show ¬ L x ≤ 0 ↔ 0 < L x from not_le⟩

theorem exercise_3_2_10 [Nontrivial H] :
    ∃ (U : Set (H × ℂ)) (f : H × ℂ → ℂ), Chapter00.Domain U ∧ SmoothBoundary U ∧
      SmoothCR (frontier U) f ∧ ∀ W ∈ ({U,(closure U)ᶜ} : Set (Set (H × ℂ))),
        ¬ ∃ F, DiffContOnCl ℂ F W ∧ EqOn F f (frontier U) := by
  let L := height H
  obtain ⟨a,b,c⟩ := side_data L height_surj
  change frontier (side L) = flat H at c
  have ns : Function.Surjective (-L) := by
    intro t
    obtain ⟨x,h⟩ := height_surj (H := H) (-t)
    exact ⟨x,by simp [L,h]⟩
  obtain ⟨d,e,k⟩ := side_data (-L) ns
  have k' : frontier (side (-L)) = flat H := by rw [k]; ext x; simp [flat,L,height]
  have rev : (closure (side L))ᶜ = side (-L) := by
    rw [side,L.closure_preimage height_surj,closure_Iio]
    ext x; simp [side]
  refine ⟨side L,flatCut,a,b,c.symm ▸ (example_3_2_7 (H := H)).2.1,?_⟩
  rw [c,rev]
  intro W hw
  have data : Chapter00.Domain W ∧ SmoothBoundary W ∧ frontier W = flat H := by
    rcases hw with rfl|hw
    · exact ⟨a,b,c⟩
    · rw [mem_singleton_iff.mp hw]; exact ⟨d,e,k'⟩
  rintro ⟨F,hF,ef⟩
  have neg : ((0:H),(-1:ℂ)) ∈ frontier W := by rw [data.2.2]; simp [flat]
  have z : EqOn F 0 W := by
    refine proposition_3_2_11 data.1 data.2.1 hF neg ?_
    filter_upwards [(isOpen_lt (continuous_re.comp continuous_snd) continuous_const).mem_nhds
      (show ((0:H),(-1:ℂ)) ∈ {x : H × ℂ | x.2.re < 0} by simp)] with y hy m
    rw [data.2.2] at m
    rw [ef m,flatCut,expNegInvGlue.zero_of_nonpos (show y.2.re ≤ 0 from le_of_lt hy),ofReal_zero]
  have pos : ((0:H),(1:ℂ)) ∈ flat H := by simp [flat]
  have q := z.of_subset_closure hF.continuousOn continuousOn_const subset_closure Subset.rfl
    (frontier_subset_closure (show ((0:H),(1:ℂ)) ∈ frontier W by rwa [data.2.2]))
  rw [ef pos] at q
  have q' : expNegInvGlue 1 = 0 := by simpa [flatCut] using q
  exact (expNegInvGlue.pos_of_pos one_pos).ne' q'
abbrev NeitherSideExtends := @exercise_3_2_10

theorem exercise_3_2_11_b :
    ∃ (U : Set (H × ℂ)) (F : H × ℂ → ℂ), Chapter00.Domain U ∧ SmoothBoundary U ∧
      ¬ Bornology.IsBounded U ∧ DiffContOnCl ℂ F U ∧ (∀ x ∈ frontier U, (F x).im = 0) ∧
      ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y := by
  obtain ⟨a,b,c⟩ := side_data (height H) height_surj
  refine ⟨_,Prod.snd,a,b,?_,differentiable_snd.diffContOnCl,fun x hx => by rw [c] at hx; exact hx,
    ⟨(0,-I),by simp [side,height],(0,1-I),by simp [side,height],fun e => by have h := congrArg Complex.re e; norm_num at h⟩⟩
  intro h
  obtain ⟨C,bC⟩ := h.exists_norm_le
  have t := bC ((0:H),((|C|+1:ℝ):ℂ)-I) (by simp [side,height])
  have q := (re_le_norm (((|C|+1:ℝ):ℂ)-I)).trans ((norm_snd_le _).trans t)
  simp at q
  linarith [le_abs_self C]
abbrev UnboundedRealBoundaryCounterexample := @exercise_3_2_11_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03

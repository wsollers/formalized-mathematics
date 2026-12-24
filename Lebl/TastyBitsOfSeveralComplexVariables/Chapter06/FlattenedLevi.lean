import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PatchAgreement
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Chapter02 Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {n : ℕ}

-- Rotate only the last coordinate. Its phase is fixed by the complex
-- extension of the real differential, which vanishes horizontally.
private lemma rotateVertical (D : Space n × ℂ →L[ℝ] ℝ)
    (nonzero : D ≠ 0) (horizontal : ∀ z, D (z,0) = 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ k : ℝ, k ≠ 0 ∧
      ∀ z w, D (z,a*w) = k*w.im := by
  let L : Space n × ℂ →L[ℂ] ℂ := StrongDual.extendRCLike D
  have realPart (x) : (L x).re = D x := by
    change ((D x : ℂ) - I * (D (I • x) : ℂ)).re = D x
    simp
  let b := L (0,1)
  have formula (z w) : D (z,w) = (w*b).re := by
    have split : (z,w) = (z,0) + w • ((0 : Space n),(1:ℂ)) := by simp
    rw [split,map_add,horizontal,zero_add,← realPart,map_smul,smul_eq_mul]
  have nz : b ≠ 0 := by
    intro h
    apply nonzero
    apply ContinuousLinearMap.ext
    rintro ⟨z,w⟩
    rw [formula,h,mul_zero]
    rfl
  let a := I * (‖b‖ : ℂ) / b
  refine ⟨a,by simp [a,nz],-‖b‖,neg_ne_zero.mpr (norm_ne_zero_iff.mpr nz),?_⟩
  intro z w
  rw [formula,show a*w*b = I*(‖b‖ : ℂ)*w by
    rw [mul_right_comm,show a*b = I*(‖b‖ : ℂ) from div_mul_cancel₀ _ nz]]
  simp

private lemma dividedGraph {r : Space n × ℂ → ℝ}
    (reg : p054_l20 ∞ {x | r x = 0} 0 r)
    (normal : ∀ x, fderiv ℝ r 0 x = x.2.im)
    (horizontal : ∀ᶠ z in 𝓝 0, r (z,0) = 0) :
    ∃ q : Space n × ℝ → ℝ, q 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ q y) ∧
      ∀ᶠ x in 𝓝 0, r x = 0 ↔ x.2.im = x.2.re * q (x.1,x.2.re) := by
  let u : Space n × ℂ := (0,I)
  let T (y : Space n × ℝ) := (y.1,(y.2 : ℂ))
  let P (x : Space n × ℂ) := (x.1,x.2.re)
  have smooth : ContDiff ℝ ∞ T := contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)
  have near : Tendsto T (𝓝 0) (𝓝 0) := by simpa [T] using! smooth.continuous.tendsto 0
  have project : Tendsto P (𝓝 0) (𝓝 0) := by
    simpa [P] using! (continuous_fst.prodMk (continuous_re.comp continuous_snd) :
      Continuous P).tendsto 0
  obtain ⟨B,fix,regular,e⟩ := implicitLevelChart reg u (by rw [normal]; rfl)
  have decomp (x : Space n × ℂ) : T (P x) + x.2.im • u = x := by
    simp [T,P,u,real_smul]
  have plane (x : Space n × ℂ) : x - fderiv ℝ r 0 (x-0) • u = T (P x) := by
    rw [sub_zero,normal,sub_eq_iff_eq_add]
    exact (decomp x).symm
  have chart : ∀ᶠ x in 𝓝 0, (B (T (P x)) ∈ {x | r x = 0}) ∧
      (r x = 0 → B (T (P x)) = x) ∧ ∃ t : ℝ, B (T (P x)) = x + t • u := by
    filter_upwards [e] with x hx
    rw [← plane]
    exact ⟨hx.2.1,fun h => by simpa only [h,zero_smul,add_zero] using hx.1,hx.2.2⟩
  let φ (y) := (B (T y)).2.im
  have ds : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ φ y :=
    (near.eventually regular).mono fun y h => imCLM.contDiff.contDiffAt.comp _
      ((h.comp _ smooth.contDiffAt).snd)
  have projects (y) : P (T y) = y := by simp [P,T]
  have vanishes : ∀ᶠ y in 𝓝 0, y.2 = 0 → φ y = 0 := by
    filter_upwards [near.eventually chart,continuous_fst.continuousAt.eventually horizontal]
      with y cy hy
    intro zero
    rw [projects] at cy
    have eq := cy.2.1 (by simpa [T,zero] using hy)
    simp [φ,eq,T]
  have second : p054_l20 ∞ {y : Space n × ℝ | y.2 = 0} 0 Prod.snd := by
    refine ⟨rfl,univ,univ_mem,isOpen_univ,contDiff_snd.contDiffOn,fun x _ => ⟨?_,Iff.rfl⟩⟩
    intro zero
    have eq := DFunLike.congr_fun zero ((0:Space n),(1:ℝ))
    simp [fderiv_snd] at eq
  obtain ⟨q,hq⟩ := exercise_2_2_2_b second ds vanishes
  have flat : fderiv ℝ φ 0 = 0 := by
    let C := B ∘ T
    have c : C 0 = 0 := fix
    have d : DifferentiableAt ℝ C 0 := by
      apply DifferentiableAt.comp
      · rw [show T 0 = 0 by simp [T]]
        exact regular.self_of_nhds.differentiableAt (by simp)
      · exact smooth.differentiable (by simp) _
    have zero : r ∘ C =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [near.eventually chart] with y hy
      rw [projects] at hy
      exact hy.1
    have dr : DifferentiableAt ℝ r (C 0) := by rw [c]; exact (local_data reg).1.differentiableAt (by simp)
    have dz := zero.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ dr d,c] at dz
    simp only [fderiv_fun_const] at dz
    change fderiv ℝ (imCLM ∘ Prod.snd ∘ C) 0 = 0
    rw [fderiv_comp _ imCLM.differentiableAt (differentiableAt_snd.comp _ d),
      fderiv_comp _ differentiableAt_snd d,fderiv_snd,ContinuousLinearMap.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    exact (normal _).symm.trans (DFunLike.congr_fun dz v)
  refine ⟨q,?_,hq.mono fun _ h => h.1,?_⟩
  · have eq : φ =ᶠ[𝓝 0] fun y => y.2 * q y := hq.mono fun _ h => h.2
    have jet := eq.fderiv_eq (𝕜 := ℝ)
    rw [flat] at jet
    have dq := hq.self_of_nhds.1.differentiableAt (by simp)
    have prod := (differentiableAt_snd.hasFDerivAt (𝕜 := ℝ)).mul dq.hasFDerivAt
    have h := DFunLike.congr_fun (jet.trans prod.fderiv) ((0:Space n),(1:ℝ))
    simpa [fderiv_snd] using h.symm
  · filter_upwards [chart,project.eventually hq] with x hx hy
    rw [show x.2.re * q (x.1,x.2.re) = φ (P x) from hy.2.symm]
    constructor
    · intro h
      simp [φ,hx.2.1 h]
    · intro h
      obtain ⟨t,ht⟩ := hx.2.2
      unfold φ at h
      rw [ht] at h
      have z : t = 0 := by simpa [u,real_smul] using h
      have eq := hx.1
      rw [ht,z,zero_smul,add_zero] at eq
      exact eq

private lemma normalizeVertical (r : Space n × ℂ → ℝ)
    (reg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ r x) (nonzero : fderiv ℝ r 0 ≠ 0)
    (horizontal : ∀ᶠ z in 𝓝 0, r (z,0) = 0) :
    ∃ (a : ℂ) (q : Space n × ℝ → ℝ), ‖a‖ = 1 ∧ q 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ q y) ∧
      ∀ᶠ x : Space n × ℂ in 𝓝 0, r (x.1,a*x.2) = 0 ↔ x.2.im = x.2.re * q (x.1,x.2.re) := by
  let L := ContinuousLinearMap.inl ℝ (Space n) ℂ
  have atZero : DifferentiableAt ℝ r 0 := reg.self_of_nhds.differentiableAt (by simp)
  have plane (z) : fderiv ℝ r 0 (z,0) = 0 := by
    have h : r ∘ L =ᶠ[𝓝 0] fun _ => 0 := horizontal
    have eq := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (show DifferentiableAt ℝ r (L 0) by rwa [map_zero])
      L.differentiableAt,map_zero,ContinuousLinearMap.fderiv,fderiv_fun_const] at eq
    exact DFunLike.congr_fun eq z
  obtain ⟨a,unit,k,nz,formula⟩ := rotateVertical _ nonzero plane
  let A := (ContinuousLinearMap.fst ℝ (Space n) ℂ).prod
    (a • ContinuousLinearMap.snd ℝ (Space n) ℂ)
  let s (x) := k⁻¹ * r (A x)
  have ds : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ s x := by
    have near : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
    filter_upwards [near.eventually reg] with x hx
    exact contDiffAt_const.mul (hx.comp _ A.contDiff.contDiffAt)
  have normal (x) : fderiv ℝ s 0 x = x.2.im := by
    have d : DifferentiableAt ℝ r (A 0) := by rwa [map_zero]
    have h := (d.hasFDerivAt.comp 0 A.hasFDerivAt).const_mul k⁻¹
    rw [show fderiv ℝ s 0 = _ from h.fderiv,map_zero]
    change k⁻¹ * fderiv ℝ r 0 (x.1,a*x.2) = _
    rw [formula,inv_mul_cancel_left₀ nz]
  have flat : ∀ᶠ z in 𝓝 0, s (z,0) = 0 := by
    filter_upwards [horizontal] with z hz
    simp [s,A,hz]
  have good : p054_l20 ∞ {x | s x = 0} 0 s := by
    have never : fderiv ℝ s 0 ≠ 0 := by
      intro h
      have t := normal (0,I)
      simp [h] at t
    have ct := ds.self_of_nhds.continuousAt_fderiv (by simp)
    obtain ⟨W,sub,op,mem⟩ := _root_.mem_nhds_iff.mp (ds.and (ct.eventually_ne never))
    exact ⟨flat.self_of_nhds,W,op.mem_nhds mem,op,fun _ h => (sub h).1.contDiffWithinAt,
      fun _ h => ⟨(sub h).2,Iff.rfl⟩⟩
  obtain ⟨q,zero,smooth,eq⟩ := dividedGraph good normal flat
  refine ⟨a,q,unit,zero,smooth,?_⟩
  filter_upwards [eq] with x hx
  simpa [s,A,nz] using hx

private lemma chartSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} (G : E → Space k) {p : E}
    (d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ G x) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℂ ∞ G x := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  obtain ⟨U,sub,op,base⟩ := _root_.mem_nhds_iff.mp d
  have hd : DifferentiableOn ℂ G U := fun _ h => (sub h).differentiableWithinAt
  have o := op.preimage e.symm.continuous
  have hol := hd.comp e.symm.differentiable.differentiableOn (mapsTo_preimage _ _)
  have smooth : ContDiffOn ℂ ∞ (G ∘ e.symm) (e.symm ⁻¹' U) :=
    contDiffOn_pi.mpr fun j => complex_smooth o (of_joint o (differentiableOn_pi.mp hol j))
  filter_upwards [op.eventually_mem base] with x hx
  have atImage : e x ∈ e.symm ⁻¹' U := by simpa using hx
  simpa [Function.comp_def] using
    (smooth.contDiffAt (o.mem_nhds atImage)).comp x e.contDiff.contDiffAt

private lemma horizontalTangent {s : Space n × ℂ → ℝ}
    (ne : fderiv ℝ s 0 ≠ 0) (plane : ∀ z, fderiv ℝ s 0 (z,0) = 0)
    {v : Space n × ℂ} (h : v ∈ p064_l110 s 0) : v.2 = 0 := by
  let L : Space n × ℂ →L[ℂ] ℂ := StrongDual.extendRCLike (fderiv ℝ s 0)
  have eq (x) : L x = (fderiv ℝ s 0 x : ℂ) - I * (fderiv ℝ s 0 (I • x) : ℂ) := rfl
  have zero (z) : L (z,0) = 0 := by simp [eq,plane]
  have killed : L v = 0 := by rw [eq,h.1,h.2]; simp
  have split (x : Space n × ℂ) : L x = x.2 * L (0,1) := by
    have decomp : x = (x.1,0) + x.2 • ((0:Space n),(1:ℂ)) := by simp
    calc L x = L ((x.1,0) + x.2 • ((0:Space n),(1:ℂ))) := congrArg L decomp
         _ = _ := by rw [map_add,zero,zero_add,map_smul,smul_eq_mul]
  rw [split] at killed
  refine (mul_eq_zero.mp killed).resolve_right fun bad => ne ?_
  apply ContinuousLinearMap.ext
  intro x
  have vanish := split x
  rw [eq,bad,mul_zero] at vanish
  simpa using congrArg Complex.re vanish

variable {M X V : Set (Space (n+1))} {p : Space (n+1)}

private lemma flatVanishing {s : Space n × ℂ → ℝ} (reg : ContDiffAt ℝ 2 s 0)
    (ne : fderiv ℝ s 0 ≠ 0) (zero : ∀ᶠ z in 𝓝 0, s (z,0) = 0)
    {v w} (hv : v ∈ p064_l110 s 0) (hw : w ∈ p064_l110 s 0) :
    p066_l90 s 0 v w = 0 := by
  let L := ContinuousLinearMap.inl ℂ (Space n) ℂ
  have vanishes : s ∘ L =ᶠ[𝓝 0] fun _ => 0 := zero
  have d : DifferentiableAt ℝ s (L 0) := by rw [map_zero]; exact reg.differentiableAt (by decide)
  have plane (z) : fderiv ℝ s 0 (z,0) = 0 := by
    have h := vanishes.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ d (L.differentiableAt.restrictScalars ℝ),
      L.differentiableAt.fderiv_restrictScalars ℝ,ContinuousLinearMap.fderiv,
      map_zero, fderiv_fun_const] at h
    exact DFunLike.congr_fun h z
  have expand (a) (ha : a ∈ p064_l110 s 0) : L a.1 = a :=
    Prod.ext rfl (horizontalTangent ne plane ha).symm
  have lin : ContDiffAt ℂ 2 L 0 := L.contDiff.contDiffAt
  have chain := (p071_l207 lin
    (r := s) (by rwa [map_zero])).1 v.1 w.1
  rw [ContinuousLinearMap.fderiv,expand v hv,expand w hw,map_zero] at chain
  have second : p058_l58 (s ∘ L) 0 = 0 := by
    unfold p058_l58
    rw [(vanishes.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  exact chain.symm.trans (by simp [p066_l90,p067_l08,second])

/-- The coordinates flatten the complex hypersurface and display the smooth
real hypersurface as a graph divisible by the remaining real coordinate. -/
def DividedHypersurfaceChart (M X : Set (Space (n+1))) (p : Space (n+1)) :=
  ∃ (P : Space (n+1) → Space n × ℂ) (G : Space n × ℂ → Space (n+1))
      (a : ℂ) (q : Space n × ℝ → ℝ),
    P p = 0 ∧ G 0 = p ∧
    (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ P z ∧ G (P z) = z ∧ (z ∈ X ↔ (P z).2 = 0)) ∧
    (∀ᶠ y in 𝓝 0, DifferentiableAt ℂ G y ∧ P (G y) = y) ∧
    ‖a‖ = 1 ∧ q 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ q y) ∧
    ∀ᶠ y : Space n × ℂ in 𝓝 0, G (y.1,a*y.2) ∈ M ↔ y.2.im = y.2.re * q (y.1,y.2.re)

lemma vanishingAlongGraph {r : Space (n+1) → ℝ} (reg : p054_l20 ∞ M p r)
    (graph : GraphAt X p n) (included : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) :
    DividedHypersurfaceChart M X p ∧
    ∀ v ∈ p064_l110 r p, ∀ w ∈ p064_l110 r p, p066_l90 r p v w = 0 := by
  obtain ⟨P,G,center,origin,left,right⟩ := patchCoordinates graph
  have near : Tendsto G (𝓝 0) (𝓝 p) := by
    simpa only [origin] using right.self_of_nhds.1.continuousAt.tendsto
  have smooth := chartSmooth G (right.mono fun _ h => h.1)
  obtain ⟨_,W,hw,o,d,level⟩ := reg
  let s := r ∘ G
  have sr : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ s y := by
    filter_upwards [smooth,near hw] with y hy gy
    exact (d.contDiffAt (o.mem_nhds gy)).comp y (hy.restrict_scalars ℝ)
  have plane : ∀ᶠ z in 𝓝 0, s (z,0) = 0 := by
    let L := ContinuousLinearMap.inl ℂ (Space n) ℂ
    have l : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [l.eventually right,(near.comp l).eventually left,
      (near.comp l).eventually included,(near.comp l) hw] with z hz back inc inW
    exact (level _ inW).2.mp (inc (back.2.2.mpr (congrArg Prod.snd hz.2)))
  have eq : r =ᶠ[𝓝 p] s ∘ P := by
    filter_upwards [left] with x hx
    exact congrArg r hx.2.1.symm
  have dP := left.self_of_nhds.1
  have ds : DifferentiableAt ℝ s (P p) := by
    rw [center]; exact sr.self_of_nhds.differentiableAt (by simp)
  have pull := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ds (dP.restrictScalars ℝ),dP.fderiv_restrictScalars ℝ,center] at pull
  have nonzero : fderiv ℝ s 0 ≠ 0 := by
    intro h
    exact (level p (mem_of_mem_nhds hw)).1 (by rw [pull,h]; rfl)
  obtain ⟨a,q,unit,zero,sq,divided⟩ := normalizeVertical s sr nonzero plane
  have zeroSection : ∀ᶠ z in 𝓝 0, s (z,0) = 0 := by
    let L := ContinuousLinearMap.inl ℂ (Space n) ℂ
    have nearZero : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [nearZero.eventually divided] with z hz
    simpa [L] using hz
  have chart : DividedHypersurfaceChart M X p := by
    refine ⟨P,G,a,q,center,origin,left,right,unit,zero,sq,?_⟩
    have turn : Tendsto (fun y : Space n × ℂ => (y.1,a*y.2)) (𝓝 0) (𝓝 0) := by
      simpa using! (show Continuous (fun y : Space n × ℂ => (y.1,a*y.2)) by fun_prop).tendsto 0
    filter_upwards [divided,(near.comp turn) hw] with y hy inW
    exact (level _ inW).2.trans hy
  refine ⟨chart,?_⟩
  have tangent (v) (hv : v ∈ p064_l110 r p) : fderiv ℂ P p v ∈ p064_l110 s 0 := by
    change fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0 at hv
    rw [pull] at hv
    exact ⟨hv.1,by rw [← map_smul]; exact hv.2⟩
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have twice := sr.self_of_nhds.of_le order
  have leftSmooth : ContDiffAt ℂ 2 P p := by
    have fp := chartSmooth (Prod.fst ∘ P) (left.mono fun _ h => h.1.fst)
    have sp := chartSmooth (fun x => fun _ : Fin 1 => (P x).2)
      (left.mono fun _ h => differentiableAt_pi.mpr fun _ => h.1.snd)
    exact (fp.self_of_nhds.prodMk
      ((contDiffAt_pi.mp sp.self_of_nhds) 0)).of_le order
  intro v hv w hw
  have chain := (p071_l207 leftSmooth (r := s) (by rwa [center])).1 v w
  rw [center,flatVanishing twice nonzero zeroSection (tangent _ hv) (tangent _ hw)] at chain
  have hess : p058_l58 r p = p058_l58 (s ∘ P) p := (eq.fderiv (𝕜 := ℝ)).fderiv_eq
  simpa only [p066_l90,p067_l08,hess] using chain

/-- Example 6.8.1 at an arbitrary point of the contained hypersurface. -/
theorem example_6_8_1 {r : Space (n+1) → ℝ} (reg : p054_l20 ∞ M p r)
    {f : Space (n+1) → ℂ} (op : IsOpen V) (base : p ∈ V) (hol : DifferentiableOn ℂ f V)
    (zero : f p = 0) (smooth : fderiv ℂ f p ≠ 0)
    (eqn : ∀ x ∈ V, x ∈ X ↔ f x = 0) (included : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) :
    DividedHypersurfaceChart M X p ∧
    ∀ v ∈ p064_l110 r p, ∀ w ∈ p064_l110 r p, p066_l90 r p v w = 0 := by
  have joint := of_joint op hol
  obtain ⟨i,hi⟩ : ∃ i, p015_l05 i f p ≠ 0 := by
    by_contra! all
    apply smooth
    rw [(total op joint base).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [differential,all]
  exact vanishingAlongGraph reg (from_axis_graph
    (graph_of_auxiliary op joint joint base zero (fun _ _ => id) eqn hi)) included
abbrev VanishingAlongComplexHypersurface := @example_6_8_1


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

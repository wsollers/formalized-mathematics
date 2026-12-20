import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Filter Function Complex
open scoped Topology ContDiff ComplexConjugate
variable {n m : ℕ}

def reflect (f : Space n → ℂ) (x : Space n) := conj (f (fun i => conj (x i)))

theorem exercise_1_3_2 {f : Space n → ℂ} (hf : definition_1_1_2 univ f) :
    definition_1_1_2 univ (reflect f) ∧
    ((∀ x : Fin n → ℝ, conj (f (fun i => x i)) = f (fun i => x i)) ↔ reflect f = f) := by
  have hg : definition_1_1_2 univ (reflect f) := by
    refine ⟨local_of_continuous isOpen_univ ?_, fun x _ i => ?_⟩
    · have h := continuousOn_univ.mp (p015_l90 isOpen_univ hf)
      unfold reflect; fun_prop
    · let y := fun j => conj (x j)
      have e : slice (reflect f) x i = conj ∘ slice f y i ∘ conj := by
        funext t
        simp only [slice, reflect, comp_apply]
        congr 2
        funext j; by_cases h : j = i <;> simp [y,h,update_of_ne]
      rw [e]
      simpa [y] using (hf.2 y (mem_univ _) i).hasDerivAt.conj_conj.differentiableAt
  refine ⟨hg, ?_, fun h x => by simpa [reflect] using congrFun h (fun i => (x i : ℂ))⟩
  intro h
  have eq (s : Finset (Fin n)) (x : Space n) (hx : ∀ j ∉ s, (x j).im = 0) :
      reflect f x = f x := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have e : x = fun i => ((x i).re : ℂ) := by funext i; apply Complex.ext <;> simp [hx i (by simp)]
      rw [e]; simpa [reflect] using h (fun i => (x i).re)
    | @insert i s hi ih =>
      have an (g : Space n → ℂ) (hd : definition_1_1_2 univ g) :
          AnalyticOnNhd ℂ (slice g x i) univ :=
        (show DifferentiableOn ℂ (slice g x i) univ from fun t _ =>
          (slice_at hd (mem_univ _)).differentiableWithinAt).analyticOnNhd isOpen_univ
      have fr : ∃ᶠ t in 𝓝[≠] (0 : ℂ), slice (reflect f) x i t = slice f x i t := by
        have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
          · filter_upwards [self_mem_nhdsWithin] with r hr using ofReal_ne_zero.mpr hr
        intro hn
        obtain ⟨r,hr⟩ := (ht.eventually hn).exists
        apply hr
        apply ih
        intro j hj
        by_cases e : j = i
        · simp [e]
        · rw [update_of_ne e]; exact hx _ (by simp [e,hj])
      have e := (an _ hg).eqOn_of_preconnected_of_frequently_eq (an _ hf)
        isPreconnected_univ (mem_univ _) fr (mem_univ (x i))
      simpa [slice] using e
  exact funext fun x => eq Finset.univ x (by simp)
abbrev ReflectionOnRealSlice := @exercise_1_3_2

theorem exercise_1_3_3 {U : Set (Space n)} {F : Space n → Space m}
    (ho : IsOpen U) (hf : definition_1_3_4 U F)
    (hr : ∀ z ∈ U, (∀ i, (z i).im = 0) → ∀ j, (F z j).im = 0)
    (p : Fin n → ℝ) (hp : (fun i => (p i : ℂ)) ∈ U) (j : Fin m) (i : Fin n) :
    let x : Space n := fun i => p i
    let g := fun t : ℝ => (F (update x i (t:ℂ)) j).re
    HasDerivAt g (p030_l63 F x j i).re (p i) ∧
      ((deriv g (p i) : ℝ) : ℂ) = p030_l63 F x j i := by
  intro x g
  let h := slice (fun z => F z j) x i
  have dh : HasDerivAt h (p030_l63 F x j i) (↑(p i)) := by
    change HasDerivAt h (p015_l05 i (fun z => F z j) x) (x i)
    rw [(p015_l36 (hf j) hp i).1]; exact ((hf j).2 x hp i).hasDerivAt
  have dg : HasDerivAt g _ (p i) := dh.real_of_complex
  refine ⟨dg, ?_⟩
  rw [dg.deriv]
  apply dg.ofReal_comp.unique
  refine dh.comp_ofReal.congr_of_eventuallyEq ?_
  have c : Continuous (fun t : ℝ => update x i (t:ℂ)) :=
    (update_diff x i).continuous.comp continuous_ofReal
  filter_upwards [c.continuousAt.preimage_mem_nhds (ho.mem_nhds
    (show update x i (↑(p i)) ∈ U by simpa [x] using hp))] with t ht
  have e := hr _ ht (fun k => by by_cases he : k = i <;> simp [x,he,update_of_ne]) j
  apply Complex.ext <;> simp [g,h,slice,e]
abbrev RealSliceJacobian := @exercise_1_3_3

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Set E} {H : E → E} {p : E}

private lemma smooth_map (ho : IsOpen S) (hd : DifferentiableOn ℂ H S) :
    ContDiffOn ℂ 1 H S := by
  let d := Module.finrank ℂ E
  let e : E ≃L[ℂ] Space d := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let W := e.symm ⁻¹' S
  have hw : IsOpen W := ho.preimage e.symm.continuous
  have hh := (map_iff hw).mpr (e.differentiable.comp_differentiableOn
    (hd.comp e.symm.differentiable.differentiableOn (mapsTo_preimage _ _)))
  have hc : ContDiffOn ℂ 1 (e ∘ H ∘ e.symm) W := contDiffOn_pi.mpr fun i =>
    (complex_smooth hw (hh i)).of_le (by simp)
  have he : MapsTo e S W := fun x hx => by simpa [W]
  exact (e.symm.contDiff.contDiffOn.comp (hc.comp e.contDiff.contDiffOn he)
    (mapsTo_univ _ _)).congr (fun x _ => by simp)

lemma local_inverse (ho : IsOpen S) (hd : DifferentiableOn ℂ H S) (hp : p ∈ S)
    {D : E →L[ℂ] E} (hD : HasFDerivAt H D p) (hi : Injective D) :
    ∃ G : E → E, (∀ᶠ x in 𝓝 p, G (H x) = x) ∧
      (∀ᶠ y in 𝓝 (H p), H (G y) = y ∧ DifferentiableAt ℂ G y) := by
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv
  have h : HasFDerivAt H (L : E →L[ℂ] E) p := hD
  have hc := (smooth_map ho hd).contDiffAt (ho.mem_nhds hp)
  have hs := hc.hasStrictFDerivAt' h one_ne_zero
  refine ⟨hc.localInverse h one_ne_zero, hs.eventually_left_inverse,
    hs.eventually_right_inverse.and ?_⟩
  exact ((hc.to_localInverse h one_ne_zero).eventually (by simp)).mono
    (fun _ h => h.differentiableAt_one)
end Local

theorem exercise_1_3_6 {U : Set (Space n)} {F : Space n → Space n}
    (ho : IsOpen U) (hf : definition_1_3_4 U F) {a} (ha : a ∈ U)
    (hj : p031_l21 F a ≠ 0) :
    ∃ V W G, IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ F a ∈ W ∧ V ⊆ U ∧ definition_1_4_1 V W F G := by
  rw [p031_l21, matrix_eq ho hf ha, LinearMap.det_toMatrix'] at hj
  have hd := (map_iff ho).mp hf
  have hi : Injective (fderiv ℂ F a) := by
    intro x y e
    apply (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hj)).injective
    simpa using e
  obtain ⟨G,hl,hr⟩ := local_inverse ho hd ha (hd.differentiableAt (ho.mem_nhds ha)).hasFDerivAt hi
  obtain ⟨V,hV,hvo,hav⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha) hl)
  have hg := hr.self_of_nhds.2.continuousAt
  obtain ⟨W,hW,hwo,haw⟩ := mem_nhds_iff.mp (inter_mem hr
    (hg.preimage_mem_nhds (hvo.mem_nhds (by rwa [hl.self_of_nhds]))))
  let T := V ∩ F ⁻¹' W
  have vs : V ⊆ U := fun _ h => (hV h).1
  have ht : IsOpen T := (hd.continuousOn.mono vs).isOpen_inter_preimage hvo hwo
  exact ⟨T,W,G,ht,hwo,⟨hav,haw⟩,haw,inter_subset_left.trans vs,
    (map_iff ht).mpr (hd.mono (inter_subset_left.trans vs)),
    (map_iff hwo).mpr (fun _ h => (hW h).1.2.differentiableWithinAt),
    fun _ h => h.2, fun _ h => ⟨(hW h).2, by simpa [(hW h).1.1]⟩,
    fun _ h => (hV h.1).2, fun _ h => (hW h).1.1⟩
abbrev HolomorphicInverse := @exercise_1_3_6

theorem exercise_1_3_5 {U : Set (Space n × Space m)} {F : Space n × Space m → Space m}
    (ho : IsOpen U) (hf : DifferentiableOn ℂ F U) {a b} (hp : (a,b) ∈ U)
    (hz : F (a,b) = 0) (hi : Injective (fun v => fderiv ℂ F (a,b) (0,v))) :
    ∃ (V : Set (Space n)) (W : Set (Space m)) (g : Space n → Space m),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧ V ×ˢ W ⊆ U ∧ definition_1_3_4 V g ∧
      g a = b ∧ MapsTo g V W ∧ ∀ x ∈ V, ∀ y ∈ W, F (x,y) = 0 ↔ y = g x := by
  let H := fun p : Space n × Space m => (p.1,F p)
  have hH : DifferentiableOn ℂ H U := differentiableOn_fst.prodMk hf
  have hD := (hasFDerivAt_fst (𝕜 := ℂ) (p := (a,b))).prodMk
    (hf.differentiableAt (ho.mem_nhds hp)).hasFDerivAt
  obtain ⟨G,hl,hr⟩ := local_inverse ho hH hp hD (by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    have ex := congrArg Prod.fst e; change x = x' at ex
    subst x'
    have ey : fderiv ℂ F (a,b) (x,y) = fderiv ℂ F (a,b) (x,y') := congrArg Prod.snd e
    have eq : y = y' := hi (by
      dsimp only
      rw [show ((0:Space n),y) = (x,y) - (x,0) by simp,
        show ((0:Space n),y') = (x,y') - (x,0) by simp, map_sub, map_sub, ey])
    rw [eq])
  have h0 : H (a,b) = (a,0) := by simp [H,hz]
  have e : G (a,0) = (a,b) := by rw [← h0]; exact hl.self_of_nhds
  rw [h0] at hr
  obtain ⟨S,hS,hs,hpS⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hp) hl)
  obtain ⟨A,W,hA,hW,ha,hb,hsub⟩ := isOpen_prod_iff.mp hs a b hpS
  let L := fun x : Space n => (x,(0:Space m))
  let g := fun x => (G (L x)).2
  have dL : Differentiable ℂ L := by unfold L; fun_prop
  have eg : g a = b := congrArg Prod.snd e
  have cg : ContinuousAt g a := ((hr.self_of_nhds.2.comp a (dL a)).snd).continuousAt
  obtain ⟨V,hV,hvo,hav⟩ := mem_nhds_iff.mp (inter_mem (hA.mem_nhds ha)
    (inter_mem (cg.preimage_mem_nhds (hW.mem_nhds (by rwa [eg])))
      ((dL a).continuousAt.preimage_mem_nhds hr)))
  refine ⟨V,W,g,hvo,hW,hav,hb,fun p h => (hS (hsub ⟨(hV h.1).1,h.2⟩)).1,
    (map_iff hvo).mpr (fun x hx => (((hV hx).2.2.2.comp x (dL x)).snd).differentiableWithinAt),
    eg,fun _ hx => (hV hx).2.1,fun x hx y hy => ?_⟩
  constructor
  · intro he
    have h : G (H (x,y)) = (x,y) := (hS (hsub ⟨(hV hx).1,hy⟩)).2
    simpa [H,he,g,L] using congrArg Prod.snd h.symm
  · rintro rfl
    have h : H (G (L x)) = L x := (hV hx).2.2.1
    have he : (x,g x) = G (L x) := Prod.ext (congrArg Prod.fst h).symm rfl
    rw [he]; exact congrArg Prod.snd h
abbrev ImplicitGraphByAugmentation := @exercise_1_3_5

theorem theorem_1_3_8 {U : Set (Space n × Space m)} {F : Space n × Space m → Space m}
    (ho : IsOpen U) (hf : DifferentiableOn ℂ F U) {a b} (hp : (a,b) ∈ U)
    (hz : F (a,b) = 0)
    (hj : (LinearMap.toMatrix' ((fderiv ℂ F (a,b)).comp
      (ContinuousLinearMap.inr ℂ (Space n) (Space m))).toLinearMap).det ≠ 0) :
    ∃ (V : Set (Space n)) (W : Set (Space m)) (g : Space n → Space m),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧ V ×ˢ W ⊆ U ∧ definition_1_3_4 V g ∧
      g a = b ∧ MapsTo g V W ∧ ∀ x ∈ V, ∀ y ∈ W, F (x,y) = 0 ↔ y = g x := by
  rw [LinearMap.det_toMatrix'] at hj
  refine exercise_1_3_5 ho hf hp hz fun x y e => ?_
  apply (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hj)).injective
  simpa using e
abbrev HolomorphicImplicitFunction := @theorem_1_3_8

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

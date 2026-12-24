import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Dimension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Module
open scoped Topology
variable {n k : ℕ} {p : Space n} {X : Set (Space n)}

-- The two germs of maps below are mutually inverse. The first k coordinates
-- parametrize the flat locus, and all remaining coordinates vanish on it.
def FlatChart (X : Set (Space n)) (p : Space n) (k : ℕ) :=
  ∃ (F : Space n → Space k × Space (n-k)) (G : Space k × Space (n-k) → Space n),
    k ≤ n ∧ F p = 0 ∧
    (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ F z ∧ G (F z) = z ∧ (z ∈ X ↔ (F z).2 = 0)) ∧
    ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ G y ∧ F (G y) = y


private lemma chartMinor (D : Space k →L[ℂ] Space n) (inj : Injective D) :
    ∃ i : Fin k ↪ Fin n, Injective ((axes i) ∘ D) := by
  classical
  let row (i : Fin n) : Dual ℂ (Space k) :=
    (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).toLinearMap.comp D.toLinearMap
  obtain ⟨ι,a,distinct,spans,independent⟩ := exists_linearIndependent' ℂ row
  letI : Fintype ι := Fintype.ofInjective a distinct
  let P : Space k →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (row ∘ a)
  have faithful : Injective P := by
    intro x y equal
    have h : Submodule.span ℂ (range (row ∘ a)) ≤
        LinearMap.ker (Dual.eval ℂ (Space k) (x-y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change row (a j) (x-y) = 0
      rw [map_sub, sub_eq_zero]
      exact congrFun equal j
    rw [spans] at h
    apply inj
    funext j
    have atRow : row j (x-y) = 0 := h (Submodule.subset_span (mem_range_self j))
    rw [map_sub,sub_eq_zero] at atRow
    exact atRow
  have size : Fintype.card ι = k := by
    apply le_antisymm
    · simpa [Space,p013_l04,finrank_pi] using independent.fintype_card_le_finrank
    · simpa [Space,p013_l04,finrank_pi] using LinearMap.finrank_le_finrank_of_injective faithful
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨⟨a ∘ e,distinct.comp e.injective⟩, fun x y eq => faithful ?_⟩
  funext j
  obtain ⟨l,rfl⟩ := e.surjective j
  exact congrFun eq l


private lemma splitAxes (i : Fin k ↪ Fin n) :
    ∃ E : Space n ≃L[ℂ] Space k × Space (n-k), ∀ x, (E x).1 = axes i x := by
  classical
  have size : Fintype.card ↥(range i)ᶜ = n - k := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective i i.injective)]
    simp
  let e := (Fintype.equivFinOfCardEq size).symm
  let j : Fin (n-k) ↪ Fin n := ⟨fun l => (e l).val, Subtype.val_injective.comp e.injective⟩
  let A := (axes i).prod (axes j)
  have inj : Injective A := by
    intro x y h
    funext l
    by_cases member : l ∈ range i
    · obtain ⟨a,rfl⟩ := member
      exact congrFun (congrArg Prod.fst h) a
    · obtain ⟨b,hb⟩ := e.surjective ⟨l,member⟩
      change x (⟨l,member⟩ : ↥((range i)ᶜ)).val = y (⟨l,member⟩ : ↥((range i)ᶜ)).val
      rw [← hb]
      exact congrFun (congrArg Prod.snd h) b
  have bound : k ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  have dim : finrank ℂ (Space n) = finrank ℂ (Space k × Space (n-k)) := by
    rw [finrank_prod]
    simp [Space,p013_l04,Nat.add_sub_of_le bound]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap inj dim).toContinuousLinearEquiv,
    fun _ => rfl⟩


private lemma flattenGraph (graph : GraphAt X p k) : FlatChart X p k := by
  have bound := dimension_bound graph
  obtain ⟨member,i,g,chart,left⟩ := graph
  obtain ⟨E,fst⟩ := splitAxes i
  let c := axes i p
  let t (x) := (E (g x)).2
  let F (z) := (axes i z - c,(E z).2 - t (axes i z))
  let G (y : Space k × Space (n-k)) := E.symm (y.1 + c,y.2 + t (y.1 + c))
  have center : g c = p := left.self_of_nhds member
  have dt (x) (h : DifferentiableAt ℂ g x) : DifferentiableAt ℂ t x :=
    (E.differentiableAt.comp x h).snd
  refine ⟨F,G,bound,?_,?_,?_⟩
  · simp [F,t,show g (axes i p) = p from center,c]
  · filter_upwards [left, (axes i).continuous.continuousAt.eventually chart] with z hz base
    have d := (dt _ base.1).comp z (axes i).differentiableAt
    refine ⟨((axes i).differentiableAt.sub_const c).prodMk (E.differentiableAt.snd.sub d), ?_, ?_⟩
    · apply E.injective
      simp [F,G]
      exact Prod.ext (fst z).symm rfl
    · change z ∈ X ↔ (E z).2 - (E (g (axes i z))).2 = 0
      rw [sub_eq_zero]
      constructor
      · intro h
        rw [hz h]
      · intro he
        have same : z = g (axes i z) :=
          E.injective (Prod.ext (by rw [fst, fst, base.2.2]) he)
        rw [same]
        exact base.2.1
  · have near : Tendsto (fun y : Space k × Space (n-k) => y.1 + c) (𝓝 0) (𝓝 c) := by
      simpa using (show Continuous (fun y : Space k × Space (n-k) => y.1 + c) by
        fun_prop).tendsto 0
    filter_upwards [near.eventually chart] with y hy
    have first : axes i (G y) = y.1 + c := by rw [← fst]; simp [G]
    have d : DifferentiableAt ℂ (fun y : Space k × Space (n-k) => y.1 + c) y :=
      differentiableAt_fst.add_const c
    refine ⟨E.symm.differentiableAt.comp _ (d.prodMk
      (differentiableAt_snd.add ((dt _ hy.1).comp (f := fun y : Space k × Space (n-k) => y.1 + c) y d))), ?_⟩
    simp [F,first, show E (G y) = (y.1 + c,y.2 + t (y.1 + c)) from E.apply_symm_apply _]


private lemma graphFromParametrization (g : Space k → Space n) (h : Space n → Space k)
    (center : g 0 = p) (base : h p = 0)
    (chart : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ g x ∧ h (g x) = x ∧ g x ∈ X)
    (inverse : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ h z ∧ (z ∈ X → g (h z) = z)) :
    GraphAt X p k := by
  have dg := chart.self_of_nhds.1
  have dh : DifferentiableAt ℂ h (g 0) := by rw [center]; exact inverse.self_of_nhds.1
  have unit := (dh.hasFDerivAt.comp 0 dg.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) 0).congr_of_eventuallyEq (chart.mono fun _ hx => hx.2.1))
  have faithful : Injective (fderiv ℂ g 0) :=
    LeftInverse.injective (g := fderiv ℂ h (g 0)) (fun v => DFunLike.congr_fun unit v)
  obtain ⟨i,minor⟩ := chartMinor _ faithful
  let H := axes i ∘ g
  obtain ⟨S,sub,op,origin⟩ := mem_nhds_iff.mp chart
  have hol : DifferentiableOn ℂ H S := fun x hx =>
    ((axes i).differentiableAt.comp x (sub hx).1).differentiableWithinAt
  obtain ⟨B,left,right⟩ := local_inverse op hol origin
    ((axes i).hasFDerivAt.comp 0 dg.hasFDerivAt) minor
  have near : Tendsto B (𝓝 (H 0)) (𝓝 0) := by
    simpa only [left.self_of_nhds] using right.self_of_nhds.2.continuousAt.tendsto
  have maps : Tendsto h (𝓝 p) (𝓝 0) := by
    simpa only [base] using inverse.self_of_nhds.1.continuousAt.tendsto
  refine ⟨center ▸ chart.self_of_nhds.2.2,i,g ∘ B,?_,?_⟩
  · rw [show axes i p = H 0 from congrArg (axes i) center.symm]
    filter_upwards [right,near.eventually chart] with x hx cx
    exact ⟨cx.1.comp _ hx.2,cx.2.2,hx.1⟩
  · filter_upwards [inverse,maps.eventually left] with z hz eq
    intro member
    have original := hz.2 member
    change B (axes i (g (h z))) = h z at eq
    rw [original] at eq
    exact (congrArg g eq).trans original


/-- Exercise 6.5.8. A graph of dimension k can be flattened and every
biholomorphic flattening gives a graph over k of the original coordinates. -/
theorem exercise_6_5_8 : GraphAt X p k ↔ FlatChart X p k := by
  refine ⟨flattenGraph,?_⟩
  rintro ⟨F,G,_,origin,left,right⟩
  let L := ContinuousLinearMap.inl ℂ (Space k) (Space (n-k))
  have center : G 0 = p := by rw [← origin]; exact left.self_of_nhds.2.1
  have near : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have image : Tendsto G (𝓝 0) (𝓝 p) := by
    simpa only [center] using right.self_of_nhds.1.continuousAt.tendsto
  refine graphFromParametrization (G ∘ L) (fun z => (F z).1) (by simp [center])
    (by simp [origin]) ?_ ?_
  · filter_upwards [near.eventually right,(image.comp near).eventually left] with x hx back
    refine ⟨hx.1.comp x L.differentiableAt,?_,back.2.2.mpr ?_⟩
    · exact congrArg Prod.fst hx.2
    · exact congrArg Prod.snd hx.2
  · filter_upwards [left] with z hz
    refine ⟨hz.1.fst,fun member => ?_⟩
    have e : L (F z).1 = F z := Prod.ext rfl (hz.2.2.mp member).symm
    exact (congrArg G e).trans hz.2.1
abbrev RegularIffFlatChart := @exercise_6_5_8


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

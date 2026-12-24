import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Dimension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Chapter02 Complex Set Filter Function Module
open scoped ComplexConjugate ContDiff Topology

variable {n k : ℕ} {p : Space n} {r : Space n → ℝ} {M X : Set (Space n)}


private def tangentCovector (r : Space n → ℝ) (p : Space n) : Dual ℂ (Space n) :=
  (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r p)).toLinearMap

private lemma inTangent (v : Space n) :
    v ∈ LinearMap.ker (tangentCovector r p) ↔ v ∈ p064_l110 r p := by
  change (fderiv ℝ r p v : ℂ) - I * (fderiv ℝ r p (I • v) : ℂ) = 0 ↔ _
  rw [Complex.ext_iff]
  simp [p064_l110]

private lemma graphIsotropic (definer : p054_l20 ∞ M p r)
    (graph : GraphAt X p k) (inside : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) :
    ∃ A : Space k →ₗ[ℂ] Space n, Injective A ∧
      (∀ v, A v ∈ p064_l110 r p) ∧ ∀ v w, p066_l90 r p (A v) (A w) = 0 := by
  obtain ⟨_,V,near,_,reg,level⟩ := definer
  obtain ⟨member,i,g,chart,projection⟩ := graph
  let x := axes i p
  have center : g x = p := projection.self_of_nhds member
  have dg : DifferentiableAt ℂ g x := chart.self_of_nhds.1
  have maps : Tendsto g (𝓝 x) (𝓝 p) := center ▸ dg.continuousAt.tendsto
  have right : axes i ∘ g =ᶠ[𝓝 x] id := chart.mono fun _ hy => hy.2.2
  have inverse := ((axes i).hasFDerivAt.comp x dg.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq right)
  have inj : Injective (fderiv ℂ g x) :=
    LeftInverse.injective (g := axes i) (fun y => DFunLike.congr_fun inverse y)
  have vanishes : r ∘ g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [chart, maps.eventually inside, maps near] with y hy hm hv
    exact (level _ hv).2.mp (hm hy.2.1)
  obtain ⟨B,sub,op,base⟩ := mem_nhds_iff.mp chart
  have hol : DifferentiableOn ℂ g B := fun _ hy => (sub hy).1.differentiableWithinAt
  have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have regular : ContDiffOn ℂ ∞ g B :=
    contDiffOn_pi.mpr fun j => complex_smooth op (of_joint op (differentiableOn_pi.mp hol j))
  have twice : ContDiffAt ℂ 2 g x := (regular.contDiffAt (op.mem_nhds base)).of_le order
  have smooth : ContDiffAt ℝ 2 r (g x) := by rw [center]; exact (reg.contDiffAt near).of_le order
  have first (v) : fderiv ℝ r p (fderiv ℂ g x v) = 0 := by
    have e := vanishes.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (smooth.differentiableAt (by decide)) (dg.restrictScalars ℝ),
      dg.fderiv_restrictScalars ℝ, center] at e
    simp only [fderiv_fun_const] at e
    exact DFunLike.congr_fun e v
  refine ⟨(fderiv ℂ g x).toLinearMap, inj, fun v => ⟨first v, ?_⟩, fun v w => ?_⟩
  · change fderiv ℝ r p (I • fderiv ℂ g x v) = 0
    rw [← map_smul, first]
  · have chain := (p071_l207 twice smooth).1 v w
    rw [center] at chain
    have second : p058_l58 (r ∘ g) x = 0 := by
      unfold p058_l58
      rw [(vanishes.fderiv (𝕜 := ℝ)).fderiv_eq]
      simp
    exact chain.symm.trans (by simp [p066_l90, p067_l08, second])


-- The real part of a complex linear functional determines its imaginary part.
private def leviRow (r : Space n → ℝ) (p v : Space n) : Dual ℂ (Space n) :=
  let J := (I • ContinuousLinearMap.id ℂ (Space n)).restrictScalars ℝ
  let H := p058_l58 r p
  let R := (4 : ℝ)⁻¹ • (H v + (H (I • v)).comp J)
  (StrongDual.extendRCLike (𝕜 := ℂ) R).toLinearMap

private lemma rowValue (v w : Space n) : leviRow r p v w = p066_l90 r p v w := by
  let J := (I • ContinuousLinearMap.id ℂ (Space n)).restrictScalars ℝ
  let H := p058_l58 r p
  let R := (4 : ℝ)⁻¹ • (H v + (H (I • v)).comp J)
  change (R w : ℂ) - I * (R (I • w) : ℂ) = _
  apply Complex.ext <;> simp [R, J, H, p066_l90, p067_l08, p063_l03, J_sq] <;> ring

private lemma zeroIndexBound (W : Submodule ℂ (Space n)) (tangent : (W : Set _) ⊆ p064_l110 r p)
    (null : ∀ v ∈ W, ∀ w ∈ p064_l110 r p, p066_l90 r p v w = 0) :
    finrank ℂ W ≤ leviIndex r p .eq := by
  apply le_csSup
  · refine ⟨finrank ℂ (Space n), ?_⟩
    rintro _ ⟨T,_,rfl⟩
    exact T.finrank_le
  · exact ⟨W, ⟨tangent, fun v hv _ => null v hv⟩, rfl⟩


private lemma largeIsotropicRadical (smooth : ContDiffAt ℝ 2 r p)
    (regular : fderiv ℝ r p ≠ 0)
    (A : Space k →ₗ[ℂ] Space n) (inj : Injective A)
    (tangent : ∀ v, A v ∈ p064_l110 r p)
    (isotropic : ∀ v w, p066_l90 r p (A v) (A w) = 0)
    (large : n - 1 < 2 * k) :
    ∃ v ∈ p064_l110 r p, v ≠ 0 ∧ ∀ w ∈ p064_l110 r p, p066_l90 r p v w = 0 := by
  let T := LinearMap.ker (tangentCovector r p)
  have nonzero : tangentCovector r p ≠ 0 := by
    intro zero
    apply regular
    apply ContinuousLinearMap.ext
    intro v
    exact ((inTangent (p := p) (r := r) v).mp (by simp [zero])).1
  have dimT : finrank ℂ T + 1 = n := by
    simpa [Space, p013_l04, finrank_pi] using Dual.finrank_ker_add_one_of_ne_zero nonzero
  let B : Space k →ₗ[ℂ] T := A.codRestrict T fun v => (inTangent _).mpr (tangent v)
  let W := LinearMap.range B
  have dimW : finrank ℂ W = k := by
    have faithful : Injective B := fun _ _ h => inj (congrArg Subtype.val h)
    simpa [Space, p013_l04, finrank_pi] using LinearMap.finrank_range_of_inj faithful
  have flip := (exercise_2_3_4 smooth).2
  -- Conjugate the parameters so that the map into the dual is linear.
  let F (v : Space k) : Dual ℂ T := (leviRow r p (A (fun j => conj (v j)))).comp T.subtype
  have evaluate (v : Space k) (w : T) :
      F v w = conj (leviRow r p w.val (A (fun j => conj (v j)))) := by
    simp [F, rowValue, flip]
  let L : Space k →ₗ[ℂ] Dual ℂ T :=
    { toFun := F
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        change F (u + v) w = F u w + F v w
        rw [evaluate, evaluate, evaluate]
        have sum : (fun j => conj ((u + v) j)) =
            (fun j => conj (u j)) + (fun j => conj (v j)) := by
          funext j; simp
        rw [sum, map_add, map_add, map_add]
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro w
        change F (c • v) w = c * F v w
        rw [evaluate, evaluate]
        have scale : (fun j => conj ((c • v) j)) = conj c • (fun j => conj (v j)) := by
          funext j; simp
        rw [scale, map_smul, map_smul]
        simp }
  have lands (v) : L v ∈ W.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨w,rfl⟩
    change leviRow r p _ (A w) = 0
    rw [rowValue, isotropic]
  let D := L.codRestrict W.dualAnnihilator lands
  have smaller := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have fails : ¬ Injective D := by
    intro faithful
    have bound := LinearMap.finrank_le_finrank_of_injective faithful
    have domain : finrank ℂ (Space k) = k := by simp [Space,p013_l04]
    rw [domain] at bound
    omega
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp fails)
  refine ⟨_, tangent (fun j => conj (v j)), ?_, ?_⟩
  · intro zero
    have h := inj (zero.trans (map_zero A).symm)
    apply ne
    funext j
    simpa using congrFun h j
  · intro w hw
    have vanishes : F v = 0 := congrArg Subtype.val (show D v = 0 from hv)
    have value := DFunLike.congr_fun vanishes (⟨w,(inTangent _).mpr hw⟩ : T)
    simpa [F,rowValue] using value


/-- Exercise 6.8.1. A totally isotropic tangent space of more than
half the CR dimension forces a zero eigenvalue. -/
theorem exercise_6_8_1 (definer : p054_l20 ∞ M p r) (graph : GraphAt X p k)
    (inside : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) (large : n - 1 < 2 * k) :
    1 ≤ leviIndex r p .eq := by
  obtain ⟨A,inj,tangent,isotropic⟩ := graphIsotropic definer graph inside
  obtain ⟨_,V,near,_,reg,level⟩ := definer
  have smooth : ContDiffAt ℝ 2 r p :=
    (reg.contDiffAt near).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨v,hv,ne,null⟩ := largeIsotropicRadical smooth (level p (mem_of_mem_nhds near)).1
    A inj tangent isotropic large
  have line : Submodule.span ℂ {v} ≤ LinearMap.ker (tangentCovector r p) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ((inTangent v).mpr hv)
  rw [← finrank_span_singleton (K := ℂ) ne]
  refine zeroIndexBound _ (fun x h => (inTangent x).mp (line h)) ?_
  intro x hx w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [← (exercise_2_3_4 smooth).2, ← rowValue, map_smul, rowValue,
    ← (exercise_2_3_4 smooth).2 v w, null w hw]
  simp
abbrev LargeComplexGermForcesDegeneracy := @exercise_6_8_1


-- In a nonnegative form every isotropic vector belongs to the radical.
private lemma positiveRadical (smooth : ContDiffAt ℝ 2 r p) (positive : leviTest false r p)
    {v : Space n} (hv : v ∈ p064_l110 r p) (zero : p066_l90 r p v v = 0)
    (w : Space n) (hw : w ∈ p064_l110 r p) : p066_l90 r p v w = 0 := by
  have flip := (exercise_2_3_4 smooth).2
  rw [← flip w v]
  suffices p066_l90 r p w v = 0 by simp [this]
  by_contra nonzero
  -- Prescribe the mixed term to make the new diagonal exactly -1.
  let b : ℝ := -((p066_l90 r p w w).re + 1) / 2
  let c : ℂ := b / p066_l90 r p w v
  have mixed : c * p066_l90 r p w v = b := div_mul_cancel₀ _ nonzero
  have tangent : w + c • v ∈ p064_l110 r p := by
    rw [← inTangent] at hv hw ⊢
    exact Submodule.add_mem _ hw (Submodule.smul_mem _ c hv)
  have add (u a d : Space n) : p066_l90 r p u (a + c • d) =
      p066_l90 r p u a + c * p066_l90 r p u d := by
    simp only [← rowValue, map_add, map_smul, smul_eq_mul]
  have negative : (p066_l90 r p (w + c • v) (w + c • v)).re = -1 := by
    rw [add, ← flip w, ← flip v, add, add, zero, mixed, ← flip w v,
      mul_zero, add_zero, starRingEnd_self_apply, mixed]
    simp only [add_re, conj_re, ofReal_re]
    unfold b
    ring
  have ne : w + c • v ≠ 0 := by
    intro h
    rw [h, ← rowValue, map_zero] at negative
    norm_num at negative
  have bound : 0 ≤ (p066_l90 r p (w + c • v) (w + c • v)).re :=
    positive ⟨_,tangent⟩ ne
  linarith

/-- Exercise 6.8.2. On the pseudoconvex side the full tangent
space of a contained complex submanifold is in the Levi radical. -/
theorem exercise_6_8_2 (definer : p054_l20 ∞ M p r) (positive : leviTest false r p)
    (graph : GraphAt X p k) (inside : ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ M) :
    k ≤ leviIndex r p .eq := by
  obtain ⟨A,inj,tangent,isotropic⟩ := graphIsotropic definer graph inside
  obtain ⟨_,V,near,_,reg,_⟩ := definer
  have smooth : ContDiffAt ℝ 2 r p :=
    (reg.contDiffAt near).of_le (WithTop.coe_le_coe.mpr le_top)
  have dim : finrank ℂ (LinearMap.range A) = k := by
    simpa [Space,p013_l04,finrank_pi] using LinearMap.finrank_range_of_inj inj
  rw [← dim]
  apply zeroIndexBound
  · rintro _ ⟨v,rfl⟩
    exact tangent v
  · rintro _ ⟨v,rfl⟩
    exact positiveRadical smooth positive (tangent v) (isotropic v v)
abbrev PseudoconvexGermNullity := @exercise_6_8_2


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

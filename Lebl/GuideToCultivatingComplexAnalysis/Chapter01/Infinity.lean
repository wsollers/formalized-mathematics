import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Filter Set OnePoint Bornology
open scoped Topology

abbrev p018_l26 := OnePoint ℂ
abbrev RiemannSphere := p018_l26
abbrev finPt : ℂ → RiemannSphere := OnePoint.some

def p018_l30 (z : RiemannSphere) : RiemannSphere :=
  z.elim (finPt 0) (fun w => if w = 0 then ∞ else finPt w⁻¹)
abbrev Reciprocal := p018_l30

@[simp] theorem recipInf : Reciprocal ∞ = finPt 0 := rfl
@[simp] theorem recipZero : Reciprocal (finPt 0) = ∞ := if_pos rfl
theorem recipFin {z : ℂ} (h : z ≠ 0) : Reciprocal (finPt z) = finPt z⁻¹ := if_neg h

theorem recipTwice : Function.Involutive Reciprocal := by
  intro x
  cases x using OnePoint.rec with
  | infty => exact recipZero
  | coe z =>
    by_cases hz : z = 0
    · subst z; exact congrArg Reciprocal recipZero
    · rw [recipFin hz, recipFin (inv_ne_zero hz), inv_inv]

theorem p019_l03 : Function.Bijective Reciprocal := recipTwice.bijective
abbrev ReciprocalBijection := p019_l03

theorem atInfinity : coclosedCompact ℂ = cobounded ℂ := by
  rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

theorem finiteToInfinity : Tendsto finPt (cobounded ℂ) (𝓝 ∞) :=
  atInfinity ▸ (OnePoint.tendsto_coe_infty (X := ℂ))

theorem finiteEventuallyNonzero : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz
  exact norm_pos_iff.mp hz

theorem recipContinuous : Continuous Reciprocal := by
  rw [OnePoint.continuous_iff, atInfinity]
  constructor
  · refine ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [finiteEventuallyNonzero] with z hz using (recipFin hz).symm
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      change Tendsto _ _ (𝓝 (Reciprocal (finPt 0)))
      rw [recipZero]
      refine (finiteToInfinity.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (recipFin hw).symm
    · change Tendsto _ _ (𝓝 (Reciprocal (finPt z)))
      rw [recipFin hz]
      refine ((OnePoint.continuous_coe.tendsto z⁻¹).comp (tendsto_id.inv₀ hz)).congr' ?_
      filter_upwards [eventually_ne_nhds hz] with w hw using (recipFin hw).symm

def reciprocalHomeo : RiemannSphere ≃ₜ RiemannSphere where
  toFun := Reciprocal
  invFun := Reciprocal
  left_inv := recipTwice
  right_inv := recipTwice
  continuous_toFun := recipContinuous
  continuous_invFun := recipContinuous

theorem p019_l04 : map Reciprocal (𝓝 (finPt 0)) = 𝓝 ∞ := by
  change map reciprocalHomeo _ = _
  rw [reciprocalHomeo.map_nhds_eq]
  exact congrArg nhds recipZero
abbrev InfinityNeighborhoodChart := p019_l04

def p020_l04 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere)
    (z L : RiemannSphere) := Tendsto f (𝓝[U \ {z}] z) (𝓝 L)
abbrev SphereLimit := p020_l04

theorem p020_l08 : IsCompact (univ : Set RiemannSphere) := isCompact_univ
abbrev SphereCompact := p020_l08

theorem exercise_1_3_4 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere)
    (z L : ℂ) :
    SphereLimit f U (finPt z) (finPt L) ↔
      ∃ g : ℂ → ℂ, Tendsto g (𝓝[(finPt ⁻¹' U) \ {z}] z) (𝓝 L) ∧
        (f ∘ finPt) =ᶠ[𝓝[(finPt ⁻¹' U) \ {z}] z] finPt ∘ g := by
  have e : finPt ⁻¹' (U \ {finPt z}) = (finPt ⁻¹' U) \ {z} := by
    ext; simp [finPt]
  unfold SphereLimit p020_l04
  rw [OnePoint.nhdsWithin_coe, show OnePoint.some ⁻¹' (U \ {finPt z}) = _ from e,
    tendsto_map'_iff]
  constructor
  · intro h
    let g := fun w : ℂ => (f (finPt w)).elim 0 id
    have ev : (f ∘ finPt) =ᶠ[𝓝[(finPt ⁻¹' U) \ {z}] z] finPt ∘ g := by
      filter_upwards [h.eventually (OnePoint.isOpen_range_coe.eventually_mem
        (mem_range_self L))] with w hw
      obtain ⟨v,hv⟩ := hw
      change f (finPt w) = finPt ((f (finPt w)).elim 0 id)
      rw [show f (finPt w) = finPt v from hv.symm]
      rfl
    refine ⟨g, ?_, ev⟩
    rw [← OnePoint.comap_coe_nhds L, tendsto_comap_iff]
    exact h.congr' ev
  · rintro ⟨g,h,e'⟩
    exact ((OnePoint.continuous_coe.tendsto L).comp h).congr' e'.symm
abbrev OrdinaryFiniteLimit := exercise_1_3_4

theorem sourceInfinity (U : Set RiemannSphere) :
    𝓝[U \ {∞}] (∞ : RiemannSphere) =
      map finPt (cobounded ℂ ⊓ 𝓟 (finPt ⁻¹' U)) := by
  rw [map_inf_principal_preimage, ← atInfinity, ← OnePoint.nhdsNE_infty_eq,
    ← nhdsWithin_inter']
  rw [diff_eq, inter_comm]

theorem exercise_1_3_5 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere) (L : ℂ) :
    SphereLimit f U ∞ (finPt L) ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ z : ℂ,
      finPt z ∈ U → M < ‖z‖ → ∃ w : ℂ, finPt w = f (finPt z) ∧ ‖w - L‖ < ε := by
  have basis : (cobounded ℂ).HasBasis (fun _ : ℝ => True) (fun M => {z | M < ‖z‖}) :=
    atTop_basis_Ioi.cobounded_of_norm
  unfold SphereLimit p020_l04
  rw [sourceInfinity, tendsto_map'_iff, OnePoint.nhds_coe_eq,
    (Metric.nhds_basis_ball.map _).tendsto_right_iff]
  simp only [eventually_inf_principal, basis.eventually_iff, true_and, mem_preimage,
    mem_setOf_eq, mem_image, Metric.mem_ball, dist_eq_norm, Function.comp_apply]
  constructor
  · intro h ε he
    obtain ⟨M,k⟩ := h ε he
    refine ⟨M,fun z hz hM => ?_⟩
    obtain ⟨w,i,j⟩ := k hM hz
    exact ⟨w,j,i⟩
  · intro h ε he
    obtain ⟨M,k⟩ := h ε he
    refine ⟨M,?_⟩
    intro z hM hz
    obtain ⟨w,i,j⟩ := k z hz hM
    exact ⟨w,j,i⟩
abbrev FiniteLimitAtInfinity := exercise_1_3_5

def beyond (M : ℝ) (p : RiemannSphere) := ∀ z : ℂ, p = finPt z → M < ‖z‖

private theorem targetInfinity {X : Type*} {l : Filter X} {f : X → RiemannSphere} :
    Tendsto f l (𝓝 ∞) ↔ ∀ M : ℝ, 0 < M → ∀ᶠ x in l, beyond M (f x) := by
  have basis : (cobounded ℂ).HasBasis (0 < ·) (fun M => {z | M < ‖z‖}) :=
    (atTop_basis_Ioi' 0).cobounded_of_norm
  rw [OnePoint.nhds_infty_eq, atInfinity]
  constructor
  · intro h M hm
    apply h.eventually
    change {p | beyond M p} ∈ _
    rw [mem_sup]
    refine ⟨?_, show beyond M ∞ from fun z e => (OnePoint.infty_ne_coe z e).elim⟩
    apply basis.mem_iff.mpr
    refine ⟨M,hm,fun z hz w e => ?_⟩
    exact OnePoint.coe_injective e ▸ hz
  · intro h s hs
    obtain ⟨i,j⟩ := mem_sup.mp hs
    obtain ⟨M,hm,k⟩ := basis.mem_iff.mp i
    change ∀ᶠ x in l, f x ∈ s
    filter_upwards [h M hm] with x hx
    cases e : f x using OnePoint.rec with
    | infty => exact j
    | coe z => exact k (hx z e)

theorem exercise_1_3_6 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere)
    (z : ℂ) :
    SphereLimit f U (finPt z) ∞ ↔ ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : ℂ, finPt w ∈ U → 0 < ‖w - z‖ → ‖w - z‖ < δ → beyond M (f (finPt w)) := by
  unfold SphereLimit p020_l04
  rw [OnePoint.nhdsWithin_coe, tendsto_map'_iff, targetInfinity]
  simp only [Metric.nhdsWithin_basis_ball.eventually_iff, mem_inter_iff, mem_preimage,
    mem_diff, mem_singleton_iff, Metric.mem_ball, dist_eq_norm, norm_pos_iff, sub_ne_zero,
    Function.comp_apply, finPt, OnePoint.coe_eq_coe]
  constructor
  · intro h M hM
    obtain ⟨δ,hδ,k⟩ := h M hM
    exact ⟨δ,hδ,fun w hw hn hd => k ⟨hd,hw,hn⟩⟩
  · intro h M hM
    obtain ⟨δ,hδ,k⟩ := h M hM
    exact ⟨δ,hδ,fun {w} hw => k w hw.2.1 hw.2.2 hw.1⟩
abbrev InfiniteLimitAtFinitePoint := exercise_1_3_6

theorem exercise_1_3_7 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere)
    (L : RiemannSphere) :
    SphereLimit f U ∞ L ↔ SphereLimit (f ∘ Reciprocal) (Reciprocal ⁻¹' U) (finPt 0) L := by
  have e : Reciprocal ⁻¹' (U \ {∞}) = (Reciprocal ⁻¹' U) \ {finPt 0} := by
    ext x
    simp only [mem_diff, mem_preimage, mem_singleton_iff]
    rw [← recipZero, p019_l03.1.eq_iff]
  have k := reciprocalHomeo.isOpenEmbedding.map_nhdsWithin_preimage_eq (U \ {∞}) (finPt 0)
  change map Reciprocal (𝓝[Reciprocal ⁻¹' (U \ {∞})] (finPt 0)) =
    𝓝[U \ {∞}] (Reciprocal (finPt 0)) at k
  rw [e, recipZero] at k
  unfold SphereLimit p020_l04
  rw [← k, tendsto_map'_iff]
abbrev InvertSourceChart := exercise_1_3_7

theorem exercise_1_3_8 (f : RiemannSphere → RiemannSphere) (U : Set RiemannSphere)
    (z : RiemannSphere) :
    SphereLimit f U z ∞ ↔ SphereLimit (Reciprocal ∘ f) U z (finPt 0) := by
  constructor
  · intro h
    exact (recipContinuous.tendsto ∞).comp h
  · intro h
    have k := (recipContinuous.tendsto (finPt 0)).comp h
    simpa only [SphereLimit, p020_l04, Function.comp_def, recipTwice _, recipZero] using k
abbrev InvertTargetChart := exercise_1_3_8

theorem exercise_1_3_9 {P : Polynomial ℂ} (h : 0 < P.degree) :
    SphereLimit (OnePoint.map P.eval) univ ∞ ∞ := by
  unfold SphereLimit p020_l04
  rw [sourceInfinity, preimage_univ, principal_univ, inf_top_eq, tendsto_map'_iff]
  refine finiteToInfinity.comp ?_
  exact tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop h tendsto_norm_cobounded_atTop)
abbrev PolynomialAtInfinity := @exercise_1_3_9

theorem p020_l34 {P : Polynomial ℂ} (h : P.Monic) :
    ∀ᶠ z in cobounded ℂ, (1/2 : ℝ) * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  have k := (Polynomial.isEquivalent_cobounded_leading_monomial (P := P)).isLittleO.def
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [k] with z hz
  simp only [Pi.sub_apply, h.leadingCoeff, one_mul, norm_pow] at hz
  have i := norm_sub_norm_le (z^P.natDegree) (P.eval z)
  rw [norm_pow, norm_sub_rev] at i
  linarith
abbrev MonicEscapeEstimate := @p020_l34

theorem p020_l49 :
    (¬ ∃ l : EReal, Tendsto (fun x : ℝ => (↑x⁻¹ : EReal)) (𝓝[≠] 0) (𝓝 l)) ∧
    SphereLimit Reciprocal univ (finPt 0) ∞ := by
  constructor
  · rintro ⟨l,h⟩
    have i : l = ⊤ := tendsto_nhds_unique (h.mono_left (nhdsGT_le_nhdsNE _))
      (EReal.tendsto_coe_atTop.comp tendsto_inv_nhdsGT_zero)
    have j : l = ⊥ := tendsto_nhds_unique (h.mono_left (nhdsLT_le_nhdsNE _))
      (EReal.tendsto_coe_atBot.comp tendsto_inv_nhdsLT_zero)
    exact top_ne_bot (i.symm.trans j)
  · unfold SphereLimit p020_l04
    rw [← recipZero]
    exact (recipContinuous.tendsto _).mono_left nhdsWithin_le_nhds
abbrev SignedVersusSphericalInfinity := p020_l49

def p021_l06 (x y : RiemannSphere) : Option RiemannSphere :=
  x.elim (y.elim none (fun _ => Option.some ∞))
    (fun a => Option.some (y.elim ∞ (fun b => finPt (a+b))))
abbrev PartialSum := p021_l06

def p021_l08_sub (x y : RiemannSphere) := PartialSum x (OnePoint.map Neg.neg y)
abbrev PartialDifference := p021_l08_sub

def p021_l13 (x y : RiemannSphere) : Option RiemannSphere :=
  x.elim (y.elim (Option.some ∞) (fun b => if b = 0 then none else Option.some ∞))
    (fun a => y.elim (if a = 0 then none else Option.some ∞)
      (fun b => Option.some (finPt (a*b))))
abbrev PartialProduct := p021_l13

def p021_l14 (x y : RiemannSphere) := PartialProduct x (Reciprocal y)
abbrev PartialQuotient := p021_l14

theorem p021_l15 (a : ℂ) (ha : a ≠ 0) :
    (∀ c : ℂ, PartialSum (finPt c) ∞ = Option.some ∞ ∧
      PartialQuotient (finPt c) ∞ = Option.some (finPt 0)) ∧
    PartialSum ∞ ∞ = none ∧ PartialDifference ∞ ∞ = none ∧
    PartialQuotient (finPt a) (finPt 0) = Option.some ∞ ∧
    PartialProduct (finPt a) ∞ = Option.some ∞ ∧ PartialProduct (finPt 0) ∞ = none ∧
    PartialQuotient (finPt 0) (finPt 0) = none ∧ PartialQuotient ∞ ∞ = none := by
  simp [PartialSum, p021_l06, PartialDifference, p021_l08_sub, PartialQuotient, p021_l14,
    PartialProduct, p021_l13, finPt, Reciprocal, p018_l30, ha]
abbrev ExtendedArithmeticCases := p021_l15

theorem p021_l08 (c : ℂ) :
    Tendsto finPt (cobounded ℂ) (𝓝 ∞) ∧
    Tendsto (fun z => finPt (c-z)) (cobounded ℂ) (𝓝 ∞) ∧
    Tendsto (fun z => finPt (z + (c-z))) (cobounded ℂ) (𝓝 (finPt c)) := by
  refine ⟨finiteToInfinity, finiteToInfinity.comp ?_, ?_⟩
  · apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (r + ‖c‖)] with z hz
    have i := norm_sub_norm_le z c
    rw [norm_sub_rev] at i
    linarith
  · simp only [show ∀ z : ℂ, z + (c-z) = c by intro z; ring]
    exact tendsto_const_nhds
abbrev CancellationAtInfinity := p021_l08

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01

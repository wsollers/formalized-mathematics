import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Parameters
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Polar
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Filter Set Metric Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology

variable {U : Set ℂ} {p z w : ℂ} {f L : ℂ → ℂ}

theorem p091_l07 (n : ℤ) (hn : n ≠ -1) (hz : z ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun w : ℂ => w ^ (n+1) / ((n:ℂ)+1)) (z^n) z := by
  have e : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  convert! (hasDerivAt_zpow (n+1) z (hz.imp_right fun _ => by omega)).div_const
    ((n:ℂ)+1) using 1
  push_cast
  rw [add_sub_cancel_right]
  field_simp
abbrev IntegerPowerPrimitive := @p091_l07

abbrev p091_l13 := exercise_3_2_6
abbrev ReciprocalObstruction := p091_l13

abbrev p091_l15 := slitPlane
abbrev Slit := p091_l15

theorem p091_l21 : PlaneDomain Slit ∧ StarLike Slit ∧ log 1 = 0 ∧
    Primitive log (fun z => z⁻¹) Slit ∧
    ∀ F, Primitive F (fun z => z⁻¹) Slit → F 1 = 0 → EqOn F log Slit := by
  have s : StarLike Slit := ⟨1, one_mem_slitPlane, starConvex_one_slitPlane⟩
  have d : PlaneDomain Slit := ⟨isOpen_slitPlane, exercise_3_2_15 s⟩
  have h : Primitive log (fun z => z⁻¹) Slit := fun _ => hasDerivAt_log
  refine ⟨d,s,log_one,h,?_⟩
  intro F k e
  obtain ⟨c,hc⟩ := proposition_3_2_2 d k h
  have t := hc 1 one_mem_slitPlane
  simp [e] at t
  exact fun z hz => by simpa [← t] using hc z hz
abbrev NormalizedPrincipalBranch := p091_l21

theorem p091_l25 (hz : z ∈ Slit) :
    log z = (Real.log ‖z‖ : ℂ) + I * arg z ∧ exp (log z) = z ∧
    ContinuousAt log z ∧ deriv log z * z = 1 :=
  ⟨by rw [mul_comm]; rfl, exp_log (slitPlane_ne_zero hz), continuousAt_clog hz,
   by rw [deriv_log hz,inv_mul_cancel₀ (slitPlane_ne_zero hz)]⟩
abbrev PrincipalLogFormula := @p091_l25

def p092_l10 (z : ℂ) : Set ℂ :=
  (fun t : ℝ => (Real.log ‖z‖ : ℂ) + t * I) '' Arguments z
abbrev Logs := p092_l10

theorem p092_l14 : w ∈ Logs z ↔ exp w = z := by
  constructor
  · rintro ⟨t,⟨nz,h⟩,rfl⟩
    rw [exp_add,← ofReal_exp,Real.exp_log (norm_pos_iff.mpr nz)]
    exact h
  · rintro rfl
    refine ⟨w.im, ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [norm_exp]; exact (p018_l04 w).symm
    · dsimp only; rw [norm_exp,Real.log_exp,re_add_im]
abbrev LogsAreFibers := @p092_l14

theorem p092_l18 (h : z ≠ 0) : (Logs z).Infinite ∧ Logs 0 = ∅ := by
  have e : Logs z = {w | exp w = exp (log z)} := by
    ext; simp [p092_l14, exp_log h]
  refine ⟨e.symm ▸ p017_l23 (log z), ?_⟩
  ext; simp [p092_l14,exp_ne_zero]
abbrev InfiniteLogSheets := @p092_l18

theorem p092_l19 : w ∈ Logs (-1) ↔ ∃ k : ℤ, w = π * I + k * τ := by
  rw [p092_l14,← exp_pi_mul_I,exp_eq_exp_iff_exists_int]
  rfl
abbrev MinusOneLogarithms := @p092_l19

def p093_l22 (p : ℂ) (U : Set ℂ) (L : ℂ → ℂ) :=
  Primitive L (fun z => (z-p)⁻¹) U ∧ ∀ z ∈ U, L z ∈ Logs (z-p)
abbrev LogBranch := p093_l22

lemma liftDerivative (o : IsOpen U) (c : ContinuousOn L U)
    (e : EqOn (exp ∘ L) f U) (hz : z ∈ U) {v : ℂ} (d : HasDerivAt f v z) :
    HasDerivAt L (v / f z) z := by
  have h := HasDerivAt.of_comp_left (c.continuousAt (o.mem_nhds hz))
    (hasDerivAt_exp (L z)) d (exp_ne_zero _) (e.eventuallyEq_of_mem (o.mem_nhds hz))
  rwa [show exp (L z) = f z from e hz] at h

theorem p092_l09 (o : IsOpen U) (c : ContinuousOn L U)
    (e : ∀ z ∈ U, L z ∈ Logs (z-p)) : LogBranch p U L := by
  refine ⟨fun z hz => ?_,e⟩
  simpa only [one_div] using liftDerivative o c
    (f := fun x => x-p) (fun x hx => p092_l14.mp (e x hx)) hz
    ((hasDerivAt_id' z).sub_const p)
abbrev ContinuousChoiceIsBranch := @p092_l09

lemma liftOn {X : Type*} [TopologicalSpace X] {S : Set X}
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {g : X → ℂ}
    (c : ContinuousOn g S) (nz : ∀ x ∈ S, g x ≠ 0) {x : X} (hx : x ∈ S)
    (h : exp w = g x) :
    ∃ F : X → ℂ, ContinuousOn F S ∧ F x = w ∧ EqOn (exp ∘ F) g S := by
  classical
  obtain ⟨F,⟨e,t⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := ⟨x,hx⟩) (⟨S.restrict g, continuousOn_iff_continuous_restrict.mp c⟩ : C(S,ℂ))
    h (fun y => nz _ y.property)
  refine ⟨fun y => if hy : y ∈ S then F ⟨y,hy⟩ else 0, ?_,by simpa [hx] using e,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    simpa [Set.restrict] using
      (show Continuous (fun y : S => if hy : y.val ∈ S then F ⟨y,hy⟩ else 0) from
        by simpa using F.continuous)
  · intro y hy
    simpa [hy,Set.restrict] using congrFun t ⟨y,hy⟩

theorem p093_l25 (o : IsOpen U) (s : StarLike U) (hp : p ∉ U) :
    ∃ L, LogBranch p U L := by
  obtain ⟨a,ha,h⟩ := s
  letI := h.contractibleSpace ⟨a,ha⟩
  letI := o.locallyPathConnectedSpace
  have n : ∀ z ∈ U, z-p ≠ 0 := fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp)
  obtain ⟨L,c,_,e⟩ := liftOn (g := fun z => z-p) (by fun_prop) n ha (exp_log (n a ha))
  exact ⟨L,p092_l09 o c (fun z hz => p092_l14.mpr (e hz))⟩
abbrev StarLogBranch := @p093_l25

def cut (a : ℂ) := (fun r : ℝ => r * a) '' Ici 0

theorem exercise_4_1_1 (ha : z ≠ 0) :
    LogBranch 0 (cut z)ᶜ (fun x => log (-z) + log (x / -z)) := by
  have n := neg_ne_zero.mpr ha
  have eq : (cut z)ᶜ = (fun x => x / -z) ⁻¹' Slit := by
    ext x
    simp only [mem_compl_iff,mem_preimage,mem_slitPlane_iff]
    contrapose!
    constructor
    · rintro ⟨r,hr,rfl⟩
      rw [div_neg_eq_neg_div,mul_div_cancel_right₀ _ ha]
      simp [show 0 ≤ r from hr]
    · rintro ⟨u,v⟩
      refine ⟨-(x / -z).re,neg_nonneg.mpr u,?_⟩
      have k := re_add_im (x / -z)
      simp only [v,ofReal_zero,zero_mul,add_zero] at k
      dsimp only; rw [ofReal_neg,k,div_neg_eq_neg_div,neg_neg,div_mul_cancel₀ _ ha]
  rw [eq]
  refine p092_l09 (isOpen_slitPlane.preimage (by fun_prop))
    (continuousOn_const.add ((continuous_id.div_const (-z)).continuousOn.clog fun _ h => h)) ?_
  intro x hx
  apply p092_l14.mpr
  rw [exp_add,exp_log n,exp_log (slitPlane_ne_zero hx),mul_div_cancel₀ _ n,sub_zero]
abbrev ArbitraryRayBranch := @exercise_4_1_1

theorem exercise_4_1_3 (o : IsOpen U) (s : sphere (0:ℂ) 1 ⊆ U)
    (d : Holomorphic f U) (h : MapsTo f U Slit) :
    (∮ z in C(0,1), deriv f z / f z) = 0 := by
  obtain ⟨⟨⟨path,e⟩,_⟩,m,l⟩ := p056_l47 0 one_pos
  have P : Primitive (fun z => log (f z)) (fun z => deriv f z / f z) U :=
    fun z hz => (d z hz).hasDerivAt.clog (h hz)
  rw [← l, theorem_3_2_3 path (show MapsTo (circleMap 0 1) (Icc 0 (2*π)) U from
    mapsTo_iff_image_subset.mpr (m ▸ s)) (remark_3_2_4 o P).continuousOn P,e,sub_self]
abbrev SlitLogDerivativeIntegral := @exercise_4_1_3

lemma countableConstant {X : Type*} [TopologicalSpace X] {S : Set X}
    {Y : Type*} [MetricSpace Y] {g : X → Y} {T : Set Y}
    (s : IsPreconnected S) (c : ContinuousOn g S) (k : T.Countable) (m : MapsTo g S T)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : g x = g y :=
  k.isTotallyDisconnected _ m.image_subset (s.image g c)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma differenceConstant {X : Type*} [TopologicalSpace X] {S : Set X} {F G : X → ℂ}
    (s : IsPreconnected S) (c : ContinuousOn F S) (d : ContinuousOn G S)
    (e : ∀ x ∈ S, exp (F x) = exp (G x)) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    F x - G x = F y - G y := by
  refine countableConstant s (c.sub d) (countable_range turn) ?_ hx hy
  intro a ha
  obtain ⟨k,h⟩ := exp_eq_one_iff.mp (exp_eq_exp_iff_exp_sub_eq_one.mp (e a ha))
  exact ⟨k,h.symm⟩

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

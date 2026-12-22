import Laures.ABasicCourseInTopology.Chapter04.Covers
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Maps.Proper.UniversallyClosed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Rat
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Chapter02 NormedSpace
universe u
variable {X : Type u} [TopologicalSpace X]

theorem exercise_4_1_64 {ι : Type*} [Finite ι] {K : ι → Set X} (h : ∀ i, IsCompact (K i)) :
    IsCompact (⋃ i, K i) := isCompact_iUnion h
abbrev FiniteCompactUnion := @exercise_4_1_64

section Radial
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def radial (e : E ≃L[ℝ] F) :
    {x : E // ‖x‖ = 1} → {y : F // ‖y‖ = 1} := fun x =>
  ⟨normalize (e x), norm_normalize (e.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp
    (by rw [x.property]; exact one_ne_zero)))⟩

private theorem radial_cont (e : E ≃L[ℝ] F) : Continuous (radial e) := by
  have hc : Continuous fun x : {x : E // ‖x‖ = 1} => e x := e.continuous.comp continuous_subtype_val
  exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (e.map_ne_zero_iff.mpr
    (norm_ne_zero_iff.mp (by rw [x.property]; exact one_ne_zero)))).smul hc).subtype_mk _

private theorem radial_inv (e : E ≃L[ℝ] F) : Function.LeftInverse (radial e.symm) (radial e) := by
  intro x
  apply Subtype.ext
  change normalize (e.symm (‖e x‖⁻¹ • e x)) = x.val
  have h : 0 < ‖e x‖ := norm_pos_iff.mpr (e.map_ne_zero_iff.mpr
    (norm_ne_zero_iff.mp (by rw [x.property]; exact one_ne_zero)))
  rw [map_smul, e.symm_apply_apply, normalize_smul_of_pos (inv_pos.mpr h),
    normalize_eq_self_of_norm_eq_one x.property]

def exercise_4_1_65 : UnitSphere 1 ≃ₜ {x : Fin 2 → ℝ // ‖x‖ = 1} :=
  let e : Rn 2 ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  ⟨⟨radial e, radial e.symm, radial_inv e, radial_inv e.symm⟩, radial_cont e, radial_cont e.symm⟩
abbrev CircleToSquare := exercise_4_1_65
end Radial

theorem exercise_4_1_66 {f : ℝ → ℝ} (hf : Continuous f) (hb : Function.Bijective f) :
    IsHomeomorph f := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, hb.2⟩
  rcases hf.strictMono_of_inj hb.1 with hm | hm
  · exact hm.isEmbedding_of_ordConnected (by rw [hb.2.range_eq]; infer_instance)
  · have ha : StrictMono (show ℝ → ℝᵒᵈ from f) := hm
    exact ha.isEmbedding_of_ordConnected (by
      have hs : Function.Surjective (show ℝ → ℝᵒᵈ from f) := hb.2
      rw [hs.range_eq]; infer_instance)
abbrev RealBijections := @exercise_4_1_66

theorem exercise_4_1_67 : CompactSpace (PrimeSpectrum ℤ) := inferInstance
abbrev IntegerSpectrumCompact := exercise_4_1_67

theorem exercise_4_1_68 [CompactSpace X] [T2Space X] : T4Space X := inferInstance
abbrev CompactHausdorffNormal := @exercise_4_1_68

theorem exercise_4_1_69 (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ (Y : Type u) [TopologicalSpace Y], IsClosedMap (Prod.snd : X × Y → Y) := by
  constructor
  · intro _ Y _
    exact isClosedMap_snd_of_compactSpace
  · intro h
    apply (isProperMap_const_iff ()).mp
    apply isProperMap_iff_universally_closed.mpr
    exact ⟨continuous_const, fun Y _ => (isClosedMap_prodMk_left ()).comp (h Y)⟩
abbrev ClosedProjectionCriterion := exercise_4_1_69

-- Two exceptional points have no proper open neighborhood. All other points are isolated.
def Twin := ℕ
private def leftEnd : Twin := (0 : ℕ)
private def rightEnd : Twin := (1 : ℕ)
instance : TopologicalSpace Twin where
  IsOpen s := ∀ x ∈ s, x = leftEnd ∨ x = rightEnd → s = univ
  isOpen_univ := fun _ _ _ => rfl
  isOpen_inter s t hs ht x hx e := by rw [hs x hx.1 e, ht x hx.2 e, inter_univ]
  isOpen_sUnion s hs x hx e := by
    obtain ⟨t, ht, hxt⟩ := hx
    exact eq_univ_of_univ_subset ((hs t ht x hxt e) ▸ subset_sUnion_of_mem ht)

private theorem compactEnd {K : Set Twin} {x : Twin} (hx : x ∈ K)
    (he : x = leftEnd ∨ x = rightEnd) : IsCompact K := by
  apply isCompact_of_finite_subcover
  intro ι U ho hu
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hu hx)
  have h : U i = univ := ho i x hi he
  exact ⟨{i}, fun y _ => mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, h.symm ▸ mem_univ y⟩⟩

theorem exercise_4_1_73 :
    ∃ K L : Set Twin, IsCompact K ∧ IsCompact L ∧ ¬ IsCompact (K ∩ L) := by
  let K : Set Twin := {rightEnd}ᶜ
  let L : Set Twin := {leftEnd}ᶜ
  have hl : leftEnd ≠ rightEnd := Nat.zero_ne_one
  refine ⟨K, L, compactEnd (x := leftEnd) hl (.inl rfl),
    compactEnd (x := rightEnd) hl.symm (.inr rfl), ?_⟩
  intro hc
  let U (x : Twin) := {x} ∩ (K ∩ L)
  have ho (x : Twin) : IsOpen (U x) := by
    intro y hy h
    exact (h.elim hy.2.2 hy.2.1).elim
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨x, rfl, hx⟩)
  have hfin : (K ∩ L).Finite := t.finite_toSet.subset fun y hy => by
    obtain ⟨x, hx, he, _⟩ := mem_iUnion₂.mp (ht hy)
    exact (show y = x from he).symm ▸ hx
  have h : (univ : Set Twin).Finite := (hfin.insert rightEnd |>.insert leftEnd).subset (by
    intro x _
    by_cases hx : x = leftEnd
    · exact Or.inl hx
    by_cases hy : x = rightEnd
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨hy, hx⟩))
  exact Set.infinite_univ (α := ℕ) h
abbrev NoncompactIntersection := exercise_4_1_73

theorem exercise_4_1_74 : ¬ LocallyCompactSpace ℚ := by
  intro h
  obtain ⟨q, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun q : ℚ => {q}) (fun _ => isClosed_singleton)
    (eq_univ_of_forall fun q => mem_iUnion.mpr ⟨q, rfl⟩)
  rw [interior_singleton] at hx
  exact hx
abbrev RationalsNotLocallyCompact := exercise_4_1_74

end Laures.ABasicCourseInTopology.Chapter04

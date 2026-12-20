import Laures.ABasicCourseInTopology.Chapter05.Orbits
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology

private theorem nonzeroQuotient : IsQuotientMap (fun z : ℂ => z ≠ 0) := by
  let f : ℂ → Prop := fun z => z ≠ 0
  have hc : Continuous f := continuous_Prop.mpr isClosed_singleton.isOpen_compl
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro p
    by_cases h : p
    · exact ⟨1, propext ⟨fun _ => h, fun _ => one_ne_zero⟩⟩
    · exact ⟨0, propext ⟨fun e => (e rfl).elim, fun hp => (h hp).elim⟩⟩
  intro S
  refine ⟨fun h => h.preimage hc, fun h => ?_⟩
  by_cases ht : True ∈ S
  · have hf : False ∈ S := by
      by_contra hf
      apply not_isOpen_singleton (0 : ℂ)
      have he : (f ⁻¹' S)ᶜ = {0} := by
        ext z
        by_cases hz : z = 0 <;> simp [f,hz,ht,hf]
      rw [← he]
      exact h.isOpen_compl
    have hs : S = univ := eq_univ_of_forall fun p => by
      by_cases hp : p <;> simp [hp,ht,hf]
    rw [hs]
    exact isClosed_univ
  · by_cases hf : False ∈ S
    · have hs : S = ({True} : Set Prop)ᶜ := by
        ext p
        by_cases hp : p <;> simp [hp,ht,hf]
      rw [hs]
      exact isOpen_singleton_true.isClosed_compl
    · have hs : S = ∅ := by
        ext p
        by_cases hp : p <;> simp [hp,ht,hf]
      rw [hs]
      exact isClosed_empty

theorem exercise_5_1_84_units :
    ∃ e : OrbitSpace ℂˣ ℂ ≃ₜ Prop, ∀ z : ℂ, e (project ℂˣ z) = (z ≠ 0) := by
  apply orbitHomeo ℂˣ nonzeroQuotient
  intro x y
  constructor
  · intro h
    by_cases hy : y = 0
    · have hx : x = 0 := by simpa [hy] using h
      exact ⟨1, by simp [hx,hy]⟩
    have hx : x ≠ 0 := h.symm ▸ hy
    exact ⟨Units.mk0 (x/y) (div_ne_zero hx hy), div_mul_cancel₀ _ hy⟩
  · rintro ⟨g,rfl⟩
    change ((g : ℂ)*y ≠ 0) = (y ≠ 0)
    simp [g.ne_zero]
abbrev TwoOrbitSierpinski := exercise_5_1_84_units

def radius (z : ℂ) : Set.Ici (0 : ℝ) := ⟨‖z‖,norm_nonneg _⟩

theorem exercise_5_1_84_circle :
    ∃ e : OrbitSpace Circle ℂ ≃ₜ Set.Ici (0 : ℝ), ∀ z, e (project Circle z) = radius z := by
  have hq : IsQuotientMap radius := by
    let r : Ici (0 : ℝ) → ℂ := fun t => (t.val : ℂ)
    refine IsQuotientMap.of_comp (f := r) (Complex.continuous_ofReal.comp continuous_subtype_val)
      (continuous_id.norm.subtype_mk _) ?_
    have e : radius ∘ r = id := by
      funext t
      exact Subtype.ext (by simp [radius,r,Real.norm_of_nonneg t.property])
    rw [e]
    exact .id
  apply orbitHomeo Circle hq
  intro x y
  rw [Subtype.ext_iff]
  change ‖x‖ = ‖y‖ ↔ _
  constructor
  · intro h
    by_cases hy : y = 0
    · have hx : x = 0 := norm_eq_zero.mp (by simpa [hy] using h)
      exact ⟨1, by simp [hx,hy]⟩
    have hr : ‖x/y‖ = 1 := by rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hy)]
    exact ⟨⟨x/y,Metric.mem_sphere_zero_iff_norm.mpr hr⟩, div_mul_cancel₀ _ hy⟩
  · rintro ⟨g,rfl⟩
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
abbrev CircleOrbitRadius := exercise_5_1_84_circle

theorem exercise_5_2_93 (n : ℕ) (hn : n ≠ 0) :
    ∃ e : OrbitSpace (rootsOfUnity n ℂ) ℂ ≃ₜ ℂ,
      ∀ z, e (project (rootsOfUnity n ℂ) z) = z^n := by
  apply orbitHomeo (rootsOfUnity n ℂ) ((isClosedMap_pow ℂ n).isQuotientMap
    (continuous_id.pow n) (fun z => ⟨_,Complex.cpow_nat_inv_pow z hn⟩))
  intro x y
  constructor
  · intro h
    by_cases hy : y = 0
    · have hx := (pow_eq_zero_iff hn).mp (show x^n = 0 by rw [h,hy,zero_pow hn])
      exact ⟨1, by simp [hx,hy]⟩
    have hx : x ≠ 0 := by
      intro hx
      exact pow_ne_zero n hy (by rw [← h,hx,zero_pow hn])
    let u := Units.mk0 (x/y) (div_ne_zero hx hy)
    have hu : u ∈ rootsOfUnity n ℂ := by
      change u ^ n = 1
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact (div_pow x y n).trans (by rw [h,div_self (pow_ne_zero n hy)])
    exact ⟨⟨u,hu⟩,div_mul_cancel₀ _ hy⟩
  · rintro ⟨u,rfl⟩
    change ((u.val : ℂ)*y)^n = y^n
    have h : u.val ^ n = 1 := u.property
    rw [mul_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, one_mul]
abbrev BranchedPowerQuotient := exercise_5_2_93

end Laures.ABasicCourseInTopology.Chapter05

import Kinsey.TopologyOfSurfaces.Chapter10.TameCrossings
import Kinsey.TopologyOfSurfaces.Chapter10.Schoenflies

/-!
Closed curves are tame, finite families of them are tame away from their crossings, and an
annulus contains a closed curve around its hole which crosses a tame set finitely often.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Function Topology Filter Metric Chapter05.Angles
noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma plane_flat (z : ℂ) : Flat z :=
  ⟨fun w => w+z,(Homeomorph.addRight z).isOpenEmbedding,zero_add z⟩

lemma Flat.tame {p : X} (h : Flat p) {Γ : Set X} (c : IsClosed Γ) (off : p ∉ Γ) : Tame Γ p := by
  obtain ⟨ψ,hψ,rfl⟩ := h
  have all : Tame (∅ : Set X) (ψ 0) := by
    refine ⟨(hψ.toOpenPartialHomeomorph ψ).symm,⟨0,trivial,rfl⟩,Or.inr fun y _ k => k⟩
  exact all.congr c.isOpen_compl off fun y hy => ⟨fun k => hy k,fun k => k.elim⟩

lemma circle_tame (u : Circle) : Tame (sphere (0:ℂ) 1) (u:ℂ) := by
  have u0 := Circle.coe_ne_zero u
  let m := (Homeomorph.mulLeft₀ (u:ℂ)⁻¹ (inv_ne_zero u0)).toOpenPartialHomeomorph
  have mv (z : ℂ) : m z = (u:ℂ)⁻¹*z := rfl
  refine ⟨m.trans Complex.expOpenPartialHomeomorph.symm,⟨trivial,?_⟩,Or.inl ?_⟩
  · change (u:ℂ)⁻¹*u ∈ Complex.slitPlane
    rw [inv_mul_cancel₀ u0]
    exact Complex.one_mem_slitPlane
  · rintro z ⟨-,hz⟩
    have hz : (u:ℂ)⁻¹*z ∈ Complex.slitPlane := hz
    have pos := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
    change z ∈ sphere (0:ℂ) 1 ↔ (Complex.log ((u:ℂ)⁻¹*z)).re = (Complex.log ((u:ℂ)⁻¹*u)).re
    rw [inv_mul_cancel₀ u0,Complex.log_one,Complex.zero_re,Complex.log_re,mem_sphere_zero_iff_norm]
    have e : ‖(u:ℂ)⁻¹*z‖ = ‖z‖ := by simp
    rw [e] at pos ⊢
    constructor
    · intro h; rw [h,Real.log_one]
    · intro h
      rw [← Real.exp_log pos,h,Real.exp_zero]

/-- A closed curve in the plane is tame everywhere. -/
theorem Loop.tame {C : Set ℂ} (h : Loop C) (z : ℂ) : Tame C z := by
  by_cases hz : z ∈ C
  swap
  · exact Flat.tame (plane_flat z) h.closed hz
  obtain ⟨f⟩ := h
  obtain ⟨F,hF,-⟩ := schoenflies (h := fun u => (f u:ℂ))
    (continuous_subtype_val.comp f.continuous) (Subtype.val_injective.comp f.injective)
  have e : F '' sphere 0 1 = C := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      have := hF ⟨v,hv⟩
      change F v = _ at this
      rw [this]
      exact (f _).2
    · intro hw
      obtain ⟨u,hu⟩ := f.surjective ⟨w,hw⟩
      exact ⟨u,u.2,(hF u).trans (congrArg Subtype.val hu)⟩
  obtain ⟨u,hu⟩ := f.surjective ⟨z,hz⟩
  have := (circle_tame u).push F.isOpenEmbedding
  rwa [e,hF u,hu] at this

/-- A finite family of closed tame sets is tame at every point which lies on at most one. -/
lemma tame_union {ι : Type*} {C : ι → Set X} {J : Set ι} (fin : J.Finite) {x : X} (hx : Flat x)
    (closed : ∀ j ∈ J, IsClosed (C j)) (tame : ∀ j ∈ J, Tame (C j) x)
    (once : ∀ i ∈ J, ∀ j ∈ J, x ∈ C i → x ∈ C j → i = j) : Tame (⋃ j ∈ J, C j) x := by
  by_cases h : ∃ i ∈ J, x ∈ C i
  · obtain ⟨i,hi,xi⟩ := h
    have cl : IsClosed (⋃ j ∈ J \ {i}, C j) :=
      (fin.subset sdiff_subset).isClosed_biUnion fun j hj => closed j hj.1
    refine (tame i hi).congr cl.isOpen_compl ?_ fun y hy => ?_
    · intro k
      obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp k
      exact hj.2 (once j hj.1 i hi xj xi)
    · constructor
      · intro k
        obtain ⟨j,hj,yj⟩ := mem_iUnion₂.mp k
        by_cases e : j = i
        · exact e ▸ yj
        · exact (hy (mem_iUnion₂.mpr ⟨j,⟨hj,e⟩,yj⟩)).elim
      · exact fun k => mem_iUnion₂.mpr ⟨i,hi,k⟩
  · exact Flat.tame hx (fin.isClosed_biUnion closed) fun k => h (by simpa using k)

lemma exp_cut {w v : ℂ} (hw : w.im ∈ Ioo 0 (2*Real.pi)) (hv : v.im = 0) :
    Complex.exp w ≠ Complex.exp v := by
  intro e
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have k := congrArg Complex.im hn
  simp [hv] at k
  have p := Real.pi_pos
  rw [k] at hw
  have a : (0:ℝ) < n := by
    by_contra h
    exact absurd hw.1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)))
  have b : (n:ℝ) < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.mp h) (by positivity : 0 ≤ 2*Real.pi)
    linarith [hw.2]
  have a : 0 < n := by exact_mod_cast a
  have b : n < 1 := by exact_mod_cast b
  omega

lemma exp_strip {w v : ℂ} (hw : |w.im| < Real.pi) (hv : |v.im| < Real.pi)
    (e : Complex.exp w = Complex.exp v) : w = v :=
  Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hw).1 (abs_lt.mp hw).2.le
    (abs_lt.mp hv).1 (abs_lt.mp hv).2.le e

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling

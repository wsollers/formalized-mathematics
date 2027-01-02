import Kinsey.TopologyOfSurfaces.Chapter11.IndexTheorem
import Kinsey.TopologyOfSurfaces.Chapter11.CutModels
import Mathlib.GroupTheory.CosetCover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Coordinates on a disc in which finitely many interior points lie on
different vertical lines. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Cuts
open Chapter02 Chapter10 Counting Metric Set
open scoped Topology RealInnerProductSpace
noncomputable section

variable {m : ℕ} {D : Set (Space m)}

lemma slant (S : Finset (Space m)) : ∃ e : Space m, ‖e‖ = 1 ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x-y ∉ Submodule.span ℝ {e} := by
  classical
  let p : Option (S × S) → Submodule ℝ (Space m)
    | none => ⊥
    | some a => Submodule.span ℝ {a.1.val-a.2.val}
  have thin (x : Space m) : Submodule.span ℝ {x} ≠ ⊤ := by
    intro h
    have a := finrank_span_le_card (R := ℝ) ({x} : Set (Space m))
    rw [h,finrank_top,finrank_euclideanSpace,Fintype.card_fin,Set.toFinset_singleton,
      Finset.card_singleton] at a
    omega
  have proper : ∀ i, p i ≠ ⊤ := by
    rintro (_ | a)
    · exact bot_ne_top
    · exact thin _
  have : ⋃ i, (p i : Set (Space m)) ≠ univ := fun h => by
    obtain ⟨i,hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact proper i hi
  obtain ⟨w,hw⟩ := (ne_univ_iff_exists_notMem _).mp this
  have hw' (i) : w ∉ p i := fun h => hw (mem_iUnion.mpr ⟨i,h⟩)
  have w0 : w ≠ 0 := fun h => hw' none (by rw [h]; exact zero_mem _)
  have n0 : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr w0)
  refine ⟨‖w‖⁻¹ • w,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr w0)],
    fun x hx y hy xy h => hw' (some (⟨x,hx⟩,⟨y,hy⟩)) ?_⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have a0 : a ≠ 0 := fun z => xy (sub_eq_zero.mp (by rw [← ha,z,zero_smul]))
  refine Submodule.mem_span_singleton.mpr ⟨(a*‖w‖⁻¹)⁻¹,?_⟩
  change _ • (x-y) = w
  rw [← ha,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ (mul_ne_zero a0 n0),one_smul]

/-- Orthogonal coordinates in which given points have different base points. -/
theorem upright (S : Finset (Space m)) : ∃ L : Space m ≃L[ℝ] Point (m+1) × ℝ,
    (∀ x, ‖x‖^2 = ‖(L x).1‖^2+(L x).2^2) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (L x).1 ≠ (L y).1 := by
  obtain ⟨e,he,away⟩ := slant S
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  haveI : Fact (Module.finrank ℝ (Space m) = m+1+1) := ⟨finrank_euclideanSpace_fin⟩
  let K := Submodule.span ℝ {e}
  let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (m+1) e0).repr
  let f : Space m →ₗ[ℝ] Point (m+1) × ℝ :=
    (B.toLinearEquiv.toLinearMap.comp Kᗮ.orthogonalProjectionOnto.toLinearMap).prod
      (innerₛₗ ℝ e)
  have norm (x : Space m) : ‖x‖^2 = ‖(f x).1‖^2+(f x).2^2 := by
    have a := Submodule.norm_sq_eq_add_norm_sq_projection x K
    have b : ‖K.orthogonalProjectionOnto x‖ = |⟪e,x⟫| := by
      change ‖((K.orthogonalProjectionOnto x : K) : Space m)‖ = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_unit_singleton ℝ he,norm_smul,he,mul_one,Real.norm_eq_abs]
    rw [a,b,sq_abs,add_comm]
    congr 2
    exact (B.norm_map _).symm
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x h => by
    have := norm x
    rw [h] at this
    simpa using this
  let L := (LinearMap.linearEquivOfInjective f inj (by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      Module.finrank_self])).toContinuousLinearEquiv
  refine ⟨L,norm,fun x hx y hy xy h => away x hx y hy xy ?_⟩
  have h' : B (Kᗮ.orthogonalProjectionOnto x) = B (Kᗮ.orthogonalProjectionOnto y) := h
  have z : Kᗮ.orthogonalProjectionOnto (x-y) = 0 := by rw [map_sub,B.injective h',sub_self]
  have := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp z
  rwa [Submodule.orthogonal_orthogonal] at this

/-- Coordinates on a disc, and positions of marked interior points. -/
structure Layout (D : Set (Space m)) (S : Finset (Space m)) (K : Point (m+1) × ℝ → Space m)
    (c : Space m → Point (m+1) × ℝ) : Prop where
  cont : Continuous K
  inj : InjOn K (Round _)
  onto : K '' Round _ = D
  inner : K '' Inner _ = interior D
  spot : ∀ x ∈ S, c x ∈ Cyl _ ∧ K (stretch (c x)) = x
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (c x).1 ≠ (c y).1

theorem layout (d : Ball m ≃ₜ D) (S : Finset (Space m)) (hS : ∀ x ∈ S, D ∈ 𝓝 x) :
    ∃ K c, Layout D S K c := by
  classical
  let p (x : Space m) : Space m := if h : x ∈ D then (d.symm ⟨x,h⟩).val else 0
  have back (y : Ball m) : p (d y).val = y.val := by
    simp only [p,dif_pos (d y).2]
    exact congrArg Subtype.val (d.symm_apply_apply y)
  have forth {x : Space m} (h : x ∈ D) : ∃ y, (d y).val = x := by
    obtain ⟨y,hy⟩ := d.surjective ⟨x,h⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  obtain ⟨L,norm,diff⟩ := upright (S.image p)
  let K (z : Point (m+1) × ℝ) : Space m := (d (clip (L.symm z))).val
  have sym (z) : ‖L.symm z‖^2 = ‖z.1‖^2+z.2^2 := by rw [norm,L.apply_symm_apply]
  have small {z} (h : z ∈ Round (Point (m+1))) : ‖L.symm z‖ ≤ 1 := by
    have a : ‖z.1‖^2+z.2^2 ≤ 1 := h
    rw [← sym] at a
    nlinarith [norm_nonneg (L.symm z)]
  have at' (y : Ball m) : K (L y.val) = (d y).val := by
    change (d (clip (L.symm (L y.val)))).val = _
    rw [L.symm_apply_apply,clip_fixed]
  have Kin (y : Ball m) : L y.val ∈ Round _ := by
    change ‖(L y.val).1‖^2+(L y.val).2^2 ≤ 1
    rw [← norm]
    nlinarith [Chapter10.bound y,norm_nonneg y.val]
  have Kin' (y : Ball m) : L y.val ∈ Inner _ ↔ ‖y.val‖ < 1 := by
    change ‖(L y.val).1‖^2+(L y.val).2^2 < 1 ↔ _
    rw [← norm]
    constructor <;> intro <;> nlinarith [Chapter10.bound y,norm_nonneg y.val]
  have all {z} (h : z ∈ Round (Point (m+1))) : ∃ y : Ball m, L y.val = z :=
    ⟨clip (L.symm z),by rw [clip_small (small h),L.apply_symm_apply]⟩
  have sub : Inner (Point (m+1)) ⊆ Round _ := fun z h =>
    le_of_lt (show ‖z.1‖^2+z.2^2 < 1 from h)
  refine ⟨K,fun x => relax (L (p x)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact continuous_subtype_val.comp
      (d.continuous.comp (clip_cont.comp L.symm.continuous))
  · intro a ha b hb h
    obtain ⟨y,rfl⟩ := all ha
    obtain ⟨z,rfl⟩ := all hb
    rw [at',at'] at h
    rw [d.injective (Subtype.ext h)]
  · ext x
    constructor
    · rintro ⟨z,-,rfl⟩
      exact (d _).2
    · intro h
      obtain ⟨y,rfl⟩ := forth h
      exact ⟨_,Kin y,at' y⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,rfl⟩ := all (sub hz)
      rw [at',mem_interior_iff_mem_nhds]
      exact (disc_inner d y).mpr ((Kin' y).mp hz)
    · intro h
      obtain ⟨y,rfl⟩ := forth (interior_subset h)
      exact ⟨_,(Kin' y).mpr ((disc_inner d y).mp (mem_interior_iff_mem_nhds.mp h)),at' y⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := forth (mem_of_mem_nhds (hS x hx))
    have i := (Kin' y).mpr ((disc_inner d y).mp (hS _ hx))
    have e : p (d y).val = y.val := back y
    beta_reduce
    rw [e]
    exact ⟨relax_cyl i,by rw [stretch_relax (inner_iff.mp i).1,at']⟩
  · intro x hx y hy xy h
    refine diff _ (Finset.mem_image_of_mem p hx) _ (Finset.mem_image_of_mem p hy) ?_ h
    obtain ⟨a,rfl⟩ := forth (mem_of_mem_nhds (hS x hx))
    obtain ⟨b,rfl⟩ := forth (mem_of_mem_nhds (hS y hy))
    intro e
    rw [back,back] at e
    exact xy (by rw [Subtype.ext e])

lemma inner_round : Inner (Point (m+1)) ⊆ Round _ := fun z h =>
  le_of_lt (show ‖z.1‖^2+z.2^2 < 1 from h)

lemma round_compact : IsCompact (Round (Point (m+1))) := by
  have c : IsClosed (Round (Point (m+1))) := isClosed_le (by fun_prop) continuous_const
  refine ((isCompact_closedBall (0 : Point (m+1)) 1).prod (isCompact_Icc (a := (-1 : ℝ))
    (b := 1))).of_isClosed_subset c fun p h => ?_
  have h' : ‖p.1‖^2+p.2^2 ≤ 1 := h
  exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg p.1,sq_nonneg p.2]),
    by constructor <;> nlinarith [sq_nonneg ‖p.1‖]⟩

lemma round_closure : Round (Point (m+1)) ⊆ closure (Inner _) := by
  intro p h
  have h' : ‖p.1‖^2+p.2^2 ≤ 1 := h
  have c : Filter.Tendsto (fun s : ℝ => s • p) (𝓝[<] 1) (𝓝 p) := by
    have : Continuous fun s : ℝ => s • p := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  change ‖s • p.1‖^2+(s*p.2)^2 < 1
  rw [norm_smul,Real.norm_of_nonneg hs.1.le]
  nlinarith [hs.1,hs.2,mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h')]

namespace Layout
variable {S : Finset (Space m)} {K : Point (m+1) × ℝ → Space m} {c : Space m → Point (m+1) × ℝ}
  (l : Layout D S K c)
include l

lemma frontier_eq : frontier D = K '' (Round _ \ Inner _) := by
  have cl : IsClosed D := l.onto ▸ (round_compact.image l.cont).isClosed
  rw [cl.frontier_eq,l.inj.image_sdiff_subset inner_round,l.onto,l.inner]

lemma near {A : Set (Point (m+1) × ℝ)} {p : Point (m+1) × ℝ} (hp : p ∈ Cyl _) (hA : A ∈ 𝓝 p) :
    K '' (stretch '' A) ∈ 𝓝 (K (stretch p)) := by
  have pi : stretch p ∈ Inner _ := (stretch_inner hp.1).mpr hp.2
  have op : IsOpen {z : Point (m+1) × ℝ | ‖z.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have a : stretch '' A ∈ 𝓝 (stretch p) := by
    have r := (relax_cont.continuousAt (op.mem_nhds (show ‖(stretch p).1‖ < 1 from hp.1)))
    rw [ContinuousAt,relax_stretch hp.1] at r
    filter_upwards [r hA,op.mem_nhds (show ‖(stretch p).1‖ < 1 from hp.1)] with z hz hz'
    exact ⟨_,hz,stretch_relax hz'⟩
  have cpt : IsCompact (Round (Point (m+1)) \ interior (stretch '' A)) :=
    round_compact.diff isOpen_interior
  have off : K (stretch p) ∉ K '' (Round _ \ interior (stretch '' A)) := by
    rintro ⟨z,hz,e⟩
    rw [l.inj hz.1 (inner_round pi) e] at hz
    exact hz.2 (mem_interior_iff_mem_nhds.mpr a)
  have inD : interior D ∈ 𝓝 (K (stretch p)) :=
    isOpen_interior.mem_nhds (l.inner ▸ mem_image_of_mem K pi)
  filter_upwards [inD,(cpt.image l.cont).isClosed.isOpen_compl.mem_nhds off] with x hx hx'
  rw [← l.inner] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  by_contra no
  exact hx' ⟨z,⟨inner_round hz,fun h => no (mem_image_of_mem K (interior_subset h))⟩,rfl⟩

end Layout
end
end Kinsey.TopologyOfSurfaces.Chapter11.Cuts

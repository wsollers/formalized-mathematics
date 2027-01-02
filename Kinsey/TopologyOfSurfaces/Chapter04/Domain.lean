import Kinsey.TopologyOfSurfaces.Chapter04.CurveCells

/-!
Invariance of domain for surfaces: a continuous one-to-one image of an open part of
the plane is open. A closed disc does not separate the plane, so the inside of its
boundary curve is the whole image of the open disc.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Topology Function Metric Bornology
open Chapter10.Tiling (Loop inside loop_of_map stay_inside inside_open inside_nonempty inside_off)
open Chapter10.PlaneLogs (Logged independent)
noncomputable section

/-- The complement of a closed disc in the plane has only unbounded components. -/
lemma plate_rest {h : Plate → ℂ} (hc : Continuous h) (hi : Injective h) {x : ℂ} (hx : x ∉ range h) :
    ¬ IsBounded (connectedComponentIn (range h)ᶜ x) := by
  intro b
  have cK : IsCompact (range h) := isCompact_range hc
  obtain ⟨y,hy,u,-⟩ := Chapter10.one_unbounded cK
  have apart : y ∉ connectedComponentIn (range h)ᶜ x := fun m => u (by
    rw [← connectedComponentIn_eq m]; exact b)
  obtain ⟨L,hL⟩ := Chapter01.disk_log (fun z => h z - x) (by fun_prop)
    fun z e => hx ⟨z,sub_eq_zero.mp e⟩
  let e := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  refine one_ne_zero (independent cK.isClosed (m := 1) (n := 0) hx hy b apart
    ⟨L.comp ⟨e.symm,e.symm.continuous⟩,fun z => ?_⟩)
  have k : h (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  change Complex.exp (L (e.symm z)) = _
  rw [hL,k]
  change _ = (z.val-x)^(1:ℤ)*(z.val-y)^(0:ℤ)
  rw [zpow_one,zpow_zero,mul_one]

/-- The open disc has open image. -/
theorem plate_open {h : Plate → ℂ} (hc : Continuous h) (hi : Injective h) : IsOpen (h '' core) := by
  let C := range fun z : Circle => h (Chapter01.rim z)
  have ri : Injective Chapter01.rim := fun x y e =>
    Circle.ext (congrArg (fun u : Chapter01.Disc => (u:ℂ)) e)
  have l : Loop C := loop_of_map (hc.comp Chapter01.rim_continuous) (hi.comp ri)
  have d : Disjoint (h '' core) C := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu⟩
    have := hi hu
    subst this
    have : ‖(u:ℂ)‖ < 1 := hz
    rw [Circle.norm_coe] at this
    exact lt_irrefl _ this
  have low : inside C ⊆ h '' core := by
    intro x hx
    have m : x ∈ range h := by
      by_contra n
      have sub : (range h)ᶜ ⊆ Cᶜ := compl_subset_compl.mpr (range_comp_subset_range Chapter01.rim h)
      exact plate_rest hc hi n (hx.2.subset (connectedComponentIn_mono x sub))
    obtain ⟨z,rfl⟩ := m
    refine ⟨z,?_,rfl⟩
    by_contra k
    have : z ∈ rims := by
      have := core_rims.ge (mem_univ z)
      exact this.resolve_left k
    rw [rims_range] at this
    obtain ⟨u,rfl⟩ := this
    exact hx.1 ⟨u,rfl⟩
  obtain ⟨x,hx⟩ := inside_nonempty l
  have up := stay_inside l (core_connected.image h hc.continuousOn) (fun _ m k => disjoint_left.mp d m k) (low hx) hx
  rw [up.antisymm low]
  exact inside_open l

/-- Invariance of domain in a surface. -/
theorem domain {X : Type} [TopologicalSpace X] [T2Space X] (flat : ∀ x : X, Chapter05.Angles.Flat x)
    {U : Set ℂ} (oU : IsOpen U) {E : ℂ → X} (hc : ContinuousOn E U) (hi : InjOn E U) :
    IsOpen (E '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨ψ,hψ,ψ0⟩ := flat (E a)
  have n : E ⁻¹' range ψ ∈ 𝓝 a := (hc.continuousAt (oU.mem_nhds ha)) 
    (hψ.isOpen_range.mem_nhds ⟨0,ψ0⟩)
  obtain ⟨r,r0,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem n (oU.mem_nhds ha))
  let k : Plate → ℂ := fun z => a + r*z.val
  have kc : Continuous k := by fun_prop
  have ki : Injective k := fun x y e => Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr r0.ne') (add_left_cancel e))
  have km (z : Plate) : k z ∈ closedBall a r := by
    rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg r0.le]
    exact mul_le_of_le_one_right r0.le (mem_closedBall_zero_iff.mp z.2)
  have over (z : Plate) : ∃ w, ψ w = E (k z) := (hr (km z)).1
  choose h hh using over
  have hhc : Continuous h := by
    rw [hψ.isEmbedding.continuous_iff,show ψ ∘ h = E ∘ k from funext hh]
    exact hc.comp_continuous kc fun z => (hr (km z)).2
  have hhi : Injective h := fun x y e => ki (hi (hr (km x)).2 (hr (km y)).2
    ((hh x).symm.trans ((congrArg ψ e).trans (hh y))))
  have o := hψ.isOpenMap _ (plate_open hhc hhi)
  refine Filter.mem_of_superset (o.mem_nhds ⟨h ⟨0,mem_closedBall_self zero_le_one⟩,
    ⟨_,by change ‖(0:ℂ)‖ < 1; simp,rfl⟩,by rw [hh]; simp [k]⟩) ?_
  rintro _ ⟨_,⟨z,-,rfl⟩,rfl⟩
  exact ⟨k z,(hr (km z)).2,(hh z).symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets

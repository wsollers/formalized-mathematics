import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Vanishing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Deformation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Function Set Metric Complex
open scoped Topology ComplexConjugate
variable {m n : ℕ} {U : Set (Space n)} {D : Set (Space m)}

-- A bounded component need not be open in the closed complement. Truncate
-- first, then separate the component from the truncation sphere by clopens.
lemma compact_island (o : IsOpen D) {x : Space m} (hx : x ∉ D)
    (b : Bornology.IsBounded (connectedComponentIn Dᶜ x)) :
    ∃ K : Set (Space m), IsCompact K ∧ x ∈ K ∧ K ⊆ Dᶜ ∧ IsOpen (D ∪ K) := by
  obtain ⟨R,p,t⟩ := b.subset_ball_lt 0 0
  let S := Dᶜ ∩ closedBall 0 R
  have k : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    (o.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  letI : CompactSpace S := isCompact_iff_compactSpace.mp k
  let a : S := ⟨x,hx,ball_subset_closedBall (t (mem_connectedComponentIn hx))⟩
  let B := (Subtype.val : S → Space m) ⁻¹' ball 0 R
  have u : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have eq : Bᶜ ∩ connectedComponent a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨l,r⟩
    apply l
    apply t
    have sub : Subtype.val '' connectedComponent a ⊆ Dᶜ :=
      image_subset_iff.mpr fun z _ => z.property.1
    exact (isPreconnected_connectedComponent.image (Subtype.val : S → Space m)
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponent (x := a))) sub (mem_image_of_mem _ r)
  rw [connectedComponent_eq_iInter_isClopen] at eq
  let J := {T : Set S // IsClopen T ∧ a ∈ T}
  obtain ⟨s,h⟩ := u.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : J => i.val) (fun i => i.property.1.1) eq
  let P := ⋂ i ∈ s, i.val
  have c : IsClopen P := isClopen_biInter_finset fun i _ => i.property.1
  have ma : a ∈ P := mem_iInter₂.mpr fun i _ => i.property.2
  have sub : P ⊆ B := fun z hz => Classical.byContradiction fun v =>
    Set.notMem_empty z (h ▸ (show z ∈ Bᶜ ∩ P from ⟨v,hz⟩))
  obtain ⟨V,v,e⟩ := isOpen_induced_iff.mp c.isOpen
  refine ⟨Subtype.val '' P,c.isClosed.isCompact.image continuous_subtype_val,⟨a,ma,rfl⟩,
    image_subset_iff.mpr (fun z _ => z.property.1),?_⟩
  have r : D ∪ Subtype.val '' P = D ∪ (V ∩ ball 0 R) := by
    ext z
    by_cases j : z ∈ D
    · simp [j]
    simp only [mem_union,j,false_or]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show y ∈ Subtype.val ⁻¹' V by rwa [e],sub hy⟩
    intro l
    exact ⟨⟨z,j,ball_subset_closedBall l.2⟩,by rw [← e]; exact l.1,rfl⟩
  rw [r]
  exact o.union (v.inter isOpen_ball)

lemma holomorphic_hulls (d : definition_2_1_1 U) : p098_l96 U := by
  by_cases p : U = univ
  · subst U; exact (p100_l03 n).1
  exact (theorem_2_6_3 d.1 p).2.mp ((theorem_2_6_3 d.1 p).1.mp d)

theorem exercise_4_3_8 {A : Space 2 → Space n} (a : Differentiable ℂ A)
    {x} (hx : A x ∉ U) (b : Bornology.IsBounded (connectedComponentIn (A ⁻¹' Uᶜ) x)) :
    ¬ definition_2_1_1 U := by
  intro d
  let V := A ⁻¹' U
  have o : IsOpen V := d.1.1.preimage a.continuous
  obtain ⟨K,k,j,s,t⟩ := compact_island o (x := x) hx b
  have e : (V ∪ K) \ K = V := by
    ext y
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,fun l => s l h⟩⟩
  apply exercise_2_5_3_higher le_rfl t k ⟨x,j⟩ subset_union_right
  rw [e]
  refine ⟨o,fun L h => ?_⟩
  have m : p090_l48 (definition_2_6_1 V L) V := by
    refine ⟨hull_bound_norm h,fun y hy => ?_⟩
    have u := (holomorphic_hulls d).2 _ (h.image a.continuous.continuousOn
      (show MapsTo A V U from fun _ m => m))
    have l : MapsTo A (definition_2_6_1 V L) (definition_2_6_1 U (A '' L)) :=
      fun z hz => ⟨hz.1,fun f df M q => hz.2 (f ∘ A)
        (df.comp a.differentiableOn (fun _ h => h)) M (fun _ h => q _ (mem_image_of_mem _ h))⟩
    exact u.2 (l.closure a.continuous hy)
  apply m.mono
  intro z hz
  refine ⟨hz.1,fun f df M l => ?_⟩
  have p : p084_l03 V (fun y => ↑‖f y‖) := by
    simpa only [Real.rpow_one] using exercise_2_4_23_b o df (η := 1) one_pos
  exact EReal.coe_le_coe_iff.mp (hull_bound hz (f := fun y => ↑‖f y‖) p
    (fun y hy => EReal.coe_le_coe (l y hy)))
abbrev BoundedComponentOfPlanePullback := @exercise_4_3_8

def rearrange (p : Space 2) : Space 2 :=
  ![⟨(p 0).im,(p 1).im⟩,⟨(p 0).re,(p 1).re⟩]

def realComplement := {z : Space 2 | (z 0).im ≠ 0 ∨ (z 1).im ≠ 0}
def complexComplement := {z : Space 2 | z 0 ≠ 0}

theorem example_4_4_4_topology :
    ∃ e : Space 2 ≃ₜ Space 2, e '' realComplement = complexComplement := by
  let g (z : Space 2) : Space 2 := ![⟨(z 1).re,(z 0).re⟩,⟨(z 1).im,(z 0).im⟩]
  let e : Space 2 ≃ₜ Space 2 := {
    toFun := rearrange
    invFun := g
    left_inv := by intro p; funext i; fin_cases i <;> simp [rearrange,g]
    right_inv := by intro p; funext i; fin_cases i <;> simp [rearrange,g]
    continuous_toFun := by
      apply continuous_pi; intro i; fin_cases i <;> simp [rearrange,Complex.mk_eq_add_mul_I] <;> fun_prop
    continuous_invFun := by
      apply continuous_pi; intro i; fin_cases i <;> simp [g,Complex.mk_eq_add_mul_I] <;> fun_prop }
  refine ⟨e,?_⟩
  ext x
  have m : x ∈ e '' realComplement ↔ e.symm x ∈ realComplement := by
    constructor
    · rintro ⟨z,hz,rfl⟩; simpa
    exact fun h => ⟨_,h,e.apply_symm_apply _⟩
  rw [m]
  change (g x 0).im ≠ 0 ∨ (g x 1).im ≠ 0 ↔ x 0 ≠ 0
  simp [g,Complex.ext_iff,not_and_or]; tauto
abbrev RealAndComplexPlaneComplements := example_4_4_4_topology

theorem p140_l46 : definition_2_1_1 complexComplement := by
  have t : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]; norm_num
  have c : IsConnected complexComplement := by
    let m (p : ℂ × ℂ) : Space 2 := ![p.1,p.2]
    have eq : complexComplement = m '' (({0}ᶜ : Set ℂ) ×ˢ univ) := by
      ext z
      exact ⟨fun hz => ⟨(z 0,z 1),⟨hz,mem_univ _⟩,by funext i; fin_cases i <;> simp [m]⟩,
        by rintro ⟨⟨a,b⟩,⟨ha,_⟩,rfl⟩; exact ha⟩
    rw [eq]
    apply ((isConnected_compl_singleton_of_one_lt_rank t 0).prod isConnected_univ).image
    apply Continuous.continuousOn
    apply continuous_pi; intro i; fin_cases i <;> simp [m] <;> fun_prop
  have o : IsOpen complexComplement := isOpen_ne_fun (by fun_prop) continuous_const
  refine ⟨⟨o,c⟩,fun W V h x hx => ?_⟩
  obtain ⟨v,⟨y,hy⟩,s,w,t⟩ := h
  let f (z : Space 2) := (z 0)⁻¹
  have d : DifferentiableOn ℂ f complexComplement := DifferentiableOn.inv (by fun_prop)
    (fun _ h => h)
  obtain ⟨g,b,e⟩ := t f d
  have eq : EqOn (fun z => z 0 * g z) (fun _ => (1:ℂ)) W := by
    apply p025_l23 w (of_joint w.1 (DifferentiableOn.mul (by fun_prop) b))
      (of_joint w.1 (differentiableOn_const _)) (s hy).2
    filter_upwards [v.mem_nhds hy] with z hz
    rw [Pi.mul_apply,e hz]; exact mul_inv_cancel₀ (s hz).1
  intro z
  have a := eq hx
  simp [show x 0 = 0 from z] at a
abbrev ComplexPlaneComplementIsHolomorphyDomain := p140_l46

theorem example_4_4_4 :
    ∃ o : IsOpen realComplement, ¬ Subsingleton (Dolbeault o 0 1) := by
  obtain ⟨e,h⟩ := example_4_4_4_topology
  have o : IsOpen realComplement := (isOpen_ne_fun (by fun_prop) continuous_const).union
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have c := p140_l46.1.2
  have l : IsConnected realComplement := by
    rw [← h] at c
    simpa [Set.image_image] using c.image e.symm e.symm.continuous.continuousOn
  exact ⟨o,fun v => exercise_2_5_10 (exercise_2_6_1
    (holomorphic_hulls (exercise_4_4_10 ⟨o,l⟩ v)))⟩
abbrev RealPlaneComplementHasFirstCohomology := example_4_4_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

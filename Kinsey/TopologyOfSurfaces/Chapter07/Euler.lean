import Kinsey.TopologyOfSurfaces.Chapter05.Genus
import Kinsey.TopologyOfSurfaces.Chapter07.Seams

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter05 Chapter04 Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem p173_l15 (p : X → Y) (hp : IsCoveringMap p) (n : ℕ)
    (hn : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin n)) (y : Y) :
    ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧ ∀ s ⊆ U,
      ∃ e : ↥(p ⁻¹' s) ≃ₜ ↥s × Fin n, ∀ z, (e z).1.val = p z.val := by
  obtain ⟨a⟩ := hn y
  haveI := (hp y).discreteTopology_fiber
  let b : ↥(p ⁻¹' {y}) ≃ₜ Fin n :=
    ⟨a,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  obtain ⟨_,U,hy,ho,_,H,hH⟩ := (hp y).of_fiber_homeomorph b
  refine ⟨U,hy,ho,fun s hs => ?_⟩
  let j := Set.inclusion (preimage_mono (f := p) hs)
  let k := Set.inclusion hs
  let f : ↥(p ⁻¹' s) → ↥s × Fin n := fun z => (⟨p z,z.property⟩,(H (j z)).2)
  let g : ↥s × Fin n → ↥(p ⁻¹' s) := fun z => ⟨(H.symm (k z.1,z.2)).val,by
    change p _ ∈ s
    rw [← hH,H.apply_symm_apply]
    exact z.1.property⟩
  have comm (z : ↥(p ⁻¹' s)) : (k (f z).1,(f z).2) = H (j z) :=
    Prod.ext (Subtype.ext (hH (j z)).symm) rfl
  refine ⟨⟨⟨f,g,?_,?_⟩,?_,?_⟩,fun z => rfl⟩
  · intro z; apply Subtype.ext
    change (H.symm (k (f z).1,(f z).2)).val = z.val
    rw [comm,H.symm_apply_apply]
  · intro z
    have eq := comm (g z)
    change _ = H (H.symm (k z.1,z.2)) at eq
    rw [H.apply_symm_apply] at eq
    exact Prod.ext (Subtype.ext (congrArg (fun a : U × Fin n => a.1.val) eq))
      (congrArg (fun a : U × Fin n => a.2) eq)
  · have hc := hp.continuous
    unfold f j; fun_prop
  · unfold g k; fun_prop
abbrev SubsetsOfEvenPatchesLift := @p173_l15

theorem p173_l17 {I J : Type} [Fintype I] [Fintype J] (n : ℕ)
    (lift : J ≃ I × Fin n) (d : I → ℕ) (e : J → ℕ)
    (hd : ∀ j, e j = d (lift j).1) (k : ℕ) :
    Nat.card {j // e j = k} = n * Nat.card {i // d i = k} := by
  let E : {j // e j = k} ≃ {i // d i = k} × Fin n :=
    { toFun := fun j => (⟨(lift j.val).1,(hd _).symm.trans j.property⟩,(lift j.val).2)
      invFun := fun z => ⟨lift.symm (z.1.val,z.2),by rw [hd,lift.apply_symm_apply]; exact z.1.property⟩
      left_inv := fun j => Subtype.ext (lift.symm_apply_apply _)
      right_inv := fun z => by simp }
  rw [Nat.card_congr E,Nat.card_prod,Nat.card_fin,mul_comm]
abbrev LiftedDegreeCounts := @p173_l17

theorem theorem_7_19_lifted {I J : Type} [Fintype I] [Fintype J] (n : ℕ)
    (lift : J ≃ I × Fin n) (d : I → ℕ) (e : J → ℕ)
    (hd : ∀ j, e j = d (lift j).1) :
    alternating e Finset.univ = (n:ℤ) * alternating d Finset.univ := by
  unfold alternating
  rw [Fintype.sum_equiv lift (fun j => (-1:ℤ)^e j)
    (fun z => (-1:ℤ)^d z.1) (fun j => by rw [hd]),Fintype.sum_prod_type]
  simp [Finset.mul_sum]
abbrev EulerOfLiftedCells := @theorem_7_19_lifted

theorem theorem_7_19_subordinate {I : Type} [Fintype I] (n : ℕ)
    (p : X → Y) (hp : IsCoveringMap p)
    (C : I → Set Y) (d : I → ℕ) (partition : ∀ y, ∃! i, y ∈ C i)
    (small : ∀ i, ∃ U : Set Y, C i ⊆ U ∧
      ∃ H : ↥(p ⁻¹' U) ≃ₜ U × Fin n, ∀ z, (H z).1.val = p z.val) :
    ∃ D : I × Fin n → Set X, (∀ x, ∃! j, x ∈ D j) ∧
      (∀ j, ∃ e : ↥(D j) ≃ₜ ↥(C j.1), ∀ x, (e x).val = p x.val) ∧
      alternating (fun j : I × Fin n => d j.1) Finset.univ =
        (n:ℤ) * alternating d Finset.univ := by
  choose U hU charts using small
  choose H hH using charts
  let D := fun j : I × Fin n => {x : X | ∃ h : p x ∈ C j.1,
    (H j.1 ⟨x,hU j.1 h⟩).2 = j.2}
  refine ⟨D,?_,?_,theorem_7_19_lifted n (Equiv.refl _) d _ (fun _ => rfl)⟩
  · intro x
    obtain ⟨i,hi,unique⟩ := partition (p x)
    refine ⟨(i,(H i ⟨x,hU i hi⟩).2),⟨hi,rfl⟩,?_⟩
    rintro ⟨k,l⟩ ⟨hk,he⟩
    have e : k = i := unique k hk
    subst k
    exact Prod.ext rfl he.symm
  · rintro ⟨i,j⟩
    let f : ↥(D (i,j)) → ↥(C i) := fun x => ⟨p x,x.property.choose⟩
    let g : ↥(C i) → ↥(D (i,j)) := fun y =>
      ⟨((H i).symm (Set.inclusion (hU i) y,j)).val,by
        have h : p ((H i).symm (Set.inclusion (hU i) y,j)).val = y.val := by
          rw [← hH,Homeomorph.apply_symm_apply]
        refine ⟨h.symm ▸ y.property,?_⟩
        exact congrArg Prod.snd ((H i).apply_symm_apply (Set.inclusion (hU i) y,j))⟩
    refine ⟨⟨⟨f,g,?_,?_⟩,(hp.continuous.comp continuous_subtype_val).subtype_mk _,?_⟩,
      fun _ => rfl⟩
    · intro x
      obtain ⟨hx,he⟩ := x.property
      have e : (Set.inclusion (hU i) (f x),j) = H i ⟨x.val,hU i hx⟩ :=
        Prod.ext (Subtype.ext (hH i ⟨x.val,hU i hx⟩).symm) he.symm
      apply Subtype.ext
      change ((H i).symm (Set.inclusion (hU i) (f x),j)).val = x.val
      rw [e,Homeomorph.symm_apply_apply]
    · intro y
      apply Subtype.ext
      change p ((H i).symm (Set.inclusion (hU i) y,j)).val = y.val
      rw [← hH,Homeomorph.apply_symm_apply]
    · unfold g; fun_prop
abbrev EulerForSubordinateCellPartitions := @theorem_7_19_subordinate

theorem exercise_7_11_2_finite [T2Space Y] (p : Sky → Y) (h : IsCoveringMap p)
    (hs : Function.Surjective p) (y : Y) :
    Finite ↥(p ⁻¹' {y}) ∧ 0 < Nat.card ↥(p ⁻¹' {y}) := by
  letI : CompactSpace Sky := exercise_4_4_sphere.1
  haveI := (h y).discreteTopology_fiber
  haveI : CompactSpace ↥(p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage h.continuous).isCompact
  haveI : Finite ↥(p ⁻¹' {y}) := finite_of_compact_of_discrete
  obtain ⟨x,hx⟩ := hs y
  letI : Nonempty ↥(p ⁻¹' {y}) := ⟨⟨x,hx⟩⟩
  exact ⟨inferInstance,Nat.card_pos⟩
abbrev CompactSphereHasFiniteSheets := @exercise_7_11_2_finite

theorem exercise_7_11_2_normal (T : Normal) (hc : T.holes = 0) (n : ℕ) (hn : 0 < n)
    (h : (2:ℤ) = n * T.chi) :
    (T.twisted = false ∧ T.genus = 0 ∧ n = 1) ∨
    (T.twisted = true ∧ T.genus = 1 ∧ n = 2) := by
  have hpos : 0 < T.chi := pos_of_mul_pos_right (by rw [← h]; decide) (by positivity : (0:ℤ) ≤ n)
  cases et : T.twisted
  · have hg : T.genus = 0 := by simp [Normal.chi,et,hc] at hpos; omega
    simp [Normal.chi,et,hc,hg] at h
    exact .inl ⟨rfl,hg,by omega⟩
  · have hg : T.genus = 1 := by
      have := T.positive et
      simp [Normal.chi,et,hc] at hpos; omega
    simp [Normal.chi,et,hc,hg] at h
    exact .inr ⟨rfl,hg,by omega⟩
abbrev SphereBaseEulerCandidates := exercise_7_11_2_normal

theorem exercise_7_11_2_examples :
    IsCoveringMap (id : Sky → Sky) ∧ Double lines :=
  ⟨fun x => (pUnit x).to_isEvenlyCovered_preimage,example_7_17_cover⟩
where
  pUnit (x : Sky) : IsEvenlyCovered (id : Sky → Sky) x Unit :=
    ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,
      ⟨⟨fun z => (z,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩,
        continuous_id.prodMk continuous_const,continuous_fst⟩,fun _ => rfl⟩
abbrev SphereIdentityAndAntipodes := exercise_7_11_2_examples

theorem exercise_7_11_3_normal (n g : ℕ) :
    2 - 2*(g:ℤ) = (n:ℤ) * (2-2*2) ↔ g = n+1 := by omega
abbrev GenusTwoFiniteDegreeFormula := exercise_7_11_3_normal

def cyclicCuts (n : ℕ) [NeZero n] : Bool → Equiv.Perm (Fin n)
  | false => Equiv.addRight 1
  | true => Equiv.refl _

open Fin.NatCast in
theorem exercise_7_11_3_diagrams (S : Cut X Bool) (h : S.Linked) (n : ℕ) [NeZero n] :
    Drawing S (cyclicCuts n) := by
  apply drawing S h
  intro g hg
  have eq (k : ℕ) : g 0 = g (k : Fin n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ]; exact ih.trans (hg false _)
  intro i j
  simpa using (eq i.val).symm.trans (eq j.val)
abbrev CyclicConnectedDiagramEveryDegree := @exercise_7_11_3_diagrams

theorem p175_l04 : (4:ℤ) * (2-2*2) = -8 ∧
    ∀ g : ℕ, 2-2*(g:ℤ) = -8 ↔ g = 5 := by
  exact ⟨by norm_num,fun g => by omega⟩
abbrev FourSheetsGiveGenusFiveCount := p175_l04

end
end Kinsey.TopologyOfSurfaces.Chapter07

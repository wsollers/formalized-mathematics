import Kinsey.TopologyOfSurfaces.Chapter11.OctahedralSphere

/-! Degree read from a triangulation, as in the proof of Theorem 11.4. The
action on homology is the one of Chapter 8, by vertex approximation, and the
number obtained does not depend on the complex or on the generator. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Chapter07 Chapter08 Octahedra Metric
open scoped RealInnerProductSpace
noncomputable section

variable {n m : ℕ}

theorem p230_l40 (K : Frame (Sphere (m+1))) :
    Nonempty (H K.support (m+1) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨a⟩ := corollary_8_5_simplicial K (octahedron (m+1)) (octahedron (m+1)) (m+1)
  exact ⟨a.trans (topCount m).symm⟩
abbrev TopHomologyOfSphere := @p230_l40

abbrev Reading (K : Frame (Sphere n)) := H K.support n ≃ₗ[ℤ] ℤ

def complexDegree (K : Frame (Sphere n)) (e : Reading K) (f : C(Sphere n,Sphere n)) : ℤ :=
  e (induced K K f.continuous n (e.symm 1))

variable (K L : Frame (Sphere n)) (e : Reading K) (d : Reading L) (f g : C(Sphere n,Sphere n))

lemma reading_mul (a : H K.support n →ₗ[ℤ] H K.support n) (z : H K.support n) :
    e (a z) = e (a (e.symm 1)) * e z := by
  have h := p230_l38 (e.toLinearMap.comp (a.comp e.symm.toLinearMap)) (e z)
  simpa using h

theorem complexDegree_mul (z : H K.support n) :
    e (induced K K f.continuous n z) = complexDegree K e f * e z :=
  reading_mul K e _ z

/-- Neither the complex nor the generator matters. -/
theorem complexDegree_any : complexDegree K e f = complexDegree L d f := by
  let a := induced K L (continuous_id (X := Sphere n)) n
  have inj : Function.Injective a := (corollary_8_21 K L (.refl _) n).1
  have swap (z : H K.support n) : a (induced K K f.continuous n z) =
      induced L L f.continuous n (a z) := by
    have p := corollary_8_20 K K L f.continuous continuous_id n
    have q := corollary_8_20 K L L continuous_id f.continuous n
    exact (LinearMap.congr_fun p z).symm.trans (LinearMap.congr_fun q z)
  have ne : d (a (e.symm 1)) ≠ 0 := by
    intro h
    have : e.symm 1 = 0 := inj ((d.map_eq_zero_iff.mp h).trans (map_zero a).symm)
    exact one_ne_zero (e.symm.map_eq_zero_iff.mp this)
  have left : d (a (induced K K f.continuous n (e.symm 1))) =
      complexDegree K e f * d (a (e.symm 1)) := by
    have h : induced K K f.continuous n (e.symm 1) = complexDegree K e f • e.symm 1 := by
      apply e.injective
      rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
      rfl
    rw [h,map_smul,map_smul,smul_eq_mul]
  rw [swap,complexDegree_mul] at left
  exact (mul_right_cancel₀ ne left).symm

theorem complexDegree_homotopic {f g : C(Sphere n,Sphere n)} (h : f.Homotopic g) :
    complexDegree K e f = complexDegree K e g := by
  rw [complexDegree,homotopic_induced K K h]
  rfl

theorem complexDegree_comp :
    complexDegree K e (f.comp g) = complexDegree K e f * complexDegree K e g := by
  have h := LinearMap.congr_fun (corollary_8_20 K K K g.continuous f.continuous n) (e.symm 1)
  exact (congrArg e h).trans (complexDegree_mul K e f _)

theorem complexDegree_id : complexDegree K e (.id _) = 1 := by
  have h := LinearMap.congr_fun (idInduced K n) (e.symm 1)
  exact (congrArg e h).trans (e.apply_symm_apply 1)

theorem complexDegree_homeo (h : Sphere n ≃ₜ Sphere n) :
    complexDegree K e h = 1 ∨ complexDegree K e h = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := complexDegree K e h.symm)
  rw [← complexDegree_comp,h.toContinuousMap_comp_symm,complexDegree_id]

theorem complexDegree_const (hn : 0 < n) (y : Sphere n) :
    complexDegree K e (.const _ y) = 0 := by
  have h := LinearMap.congr_fun (constant_induced K K y n hn) (e.symm 1)
  exact (congrArg e h).trans (map_zero e)

theorem theorem_11_4 (K : Frame (Sphere (m+1))) (e : Reading K) (i : Fin (m+1+1)) :
    complexDegree K e (reflect {i}) = -1 := by
  rw [complexDegree_any K (octahedron (m+1)) e (topCount m).symm]
  have one : (topCount m) 1 = topClass m := one_smul ℤ (topClass m)
  change (topCount m).symm (induced _ _ (reflect {i}).continuous (m+1) ((topCount m) 1)) = -1
  rw [one,reflect_top,map_neg,← one,LinearEquiv.symm_apply_apply]
abbrev ReflectionDegree := @theorem_11_4

theorem complexDegree_signs (K : Frame (Sphere (m+1))) (e : Reading K)
    (s : Finset (Fin (m+1+1))) : complexDegree K e (reflect s) = (-1)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,show reflect (∅ : Finset (Fin (m+1+1))) = .id _ by
      ext x j; simp [reflect,changeSigns],complexDegree_id]
  | @insert i s hi ih =>
    have he : reflect (insert i s) = (reflect {i}).comp (reflect s) := by
      ext x j
      by_cases h : j = i
      · subst j; simp [reflect,changeSigns,hi]
      · simp [reflect,changeSigns,h]
    rw [he,complexDegree_comp,ih,theorem_11_4,Finset.card_insert_of_notMem hi,pow_succ,mul_comm]

theorem exercise_11_9 (K : Frame (Sphere (m+1))) (e : Reading K) :
    complexDegree K e (antipodal (m+1)) = (-1)^(m+1+1) := by
  have he : antipodal (m+1) = reflect Finset.univ := by
    ext x j
    simp [antipodal,reflect,changeSigns]
  rw [he,complexDegree_signs,Finset.card_univ,Fintype.card_fin]
abbrev AntipodalDegree := @exercise_11_9

/-- A field of nonzero tangent vectors exists exactly in odd dimensions. -/
theorem theorem_11_15 (n : ℕ) :
    (∃ v : C(Sphere n,Point (n+1)), (∀ x, ⟪x.val,v x⟫ = 0) ∧ ∀ x, v x ≠ 0) ↔ Odd n := by
  constructor
  · rintro ⟨v,ht,hv⟩
    by_contra odd
    rw [Nat.not_odd_iff_even] at odd
    cases n with
    | zero =>
      have x : Sphere 0 := ⟨EuclideanSpace.single 0 1,by simp⟩
      have h := ht x
      rw [PiLp.inner_apply] at h
      simp at h
      rcases h with h | h
      · exact hv x (by ext i; rw [Fin.eq_zero i]; exact h)
      · exact sphere_ne x (by ext i; rw [Fin.eq_zero i]; exact h)
    | succ m =>
      obtain ⟨e⟩ := p230_l40 (octahedron (m+1))
      have h := complexDegree_homotopic _ e (p242_l05 v hv ht)
      rw [complexDegree_id,exercise_11_9,pow_succ,odd.neg_one_pow] at h
      norm_num at h
  · rintro ⟨j,rfl⟩
    have size : Fintype.card (Fin (j+1) ⊕ Fin (j+1)) = 2*j+1+1 := by simp; omega
    let a : Fin (2*j+1+1) ≃ Fin (j+1) ⊕ Fin (j+1) :=
      (finCongr size.symm).trans (Fintype.equivFin _).symm
    let E : Point (2*j+1+1) ≃ₗᵢ[ℝ] Pairs (j+1) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ a
    obtain ⟨cont,field⟩ := theorem_11_15_odd (j+1)
    have unit (x : Sphere (2*j+1)) : ‖E x.val‖ = 1 := by
      rw [E.norm_map,Chapter10.unit]
    refine ⟨⟨fun x => E.symm (rotate (E x.val)),
      E.symm.continuous.comp (cont.comp (E.continuous.comp continuous_subtype_val))⟩,
      fun x => ?_,fun x h => ?_⟩
    · change ⟪x.val,E.symm (rotate (E x.val))⟫ = 0
      rw [← E.inner_map_map,E.apply_symm_apply]
      exact (field _ (unit x)).1
    · exact (field _ (unit x)).2 (E.symm.map_eq_zero_iff.mp h)
abbrev HairySphere := theorem_11_15

end
end Kinsey.TopologyOfSurfaces.Chapter11

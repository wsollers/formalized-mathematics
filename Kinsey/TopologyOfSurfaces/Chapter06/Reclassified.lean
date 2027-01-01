import Kinsey.TopologyOfSurfaces.Chapter05.Reclassified
import Kinsey.TopologyOfSurfaces.Chapter06.Betti

/-! Exercise 6.16: the surfaces of Exercises 4.16 and 4.17 from the Euler characteristic and the
second Betti number. The number is 1 when the surface is orientable and 0 when it is not. -/

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter03 Chapter04 Chapter04.Words Chapter05

/-- The boundary of a combination of triangles, one integer for each directed edge. -/
def faceBoundary (T : Fin m → Corners n) : (Fin m → ℤ) →ₗ[ℤ] (Fin n → Fin n → ℤ) :=
  integral (fun x a b => ∑ i, x i * along (T i) a b) (by
    intro x y; funext a b; simp [add_mul,Finset.sum_add_distrib])

lemma faceBoundary_zero {T : Fin m → Corners n} {x : Fin m → ℤ} :
    faceBoundary T x = 0 ↔ ∀ a b, ∑ i, x i * along (T i) a b = 0 := by
  rw [funext_iff]
  exact forall_congr' fun a => funext_iff

lemma top_one {T : Fin m → Corners n} {root par sign edge depth}
    (h : Spread T root par sign edge depth)
    (ok : ∀ a b, ∑ i, sign i * along (T i) a b = 0) :
    Betti (faceBoundary T) (0 : Null →ₗ[ℤ] (Fin m → ℤ)) = 1 := by
  have c : Computes (faceBoundary T) (0 : Null →ₗ[ℤ] (Fin m → ℤ)) ℤ := by
    apply computation_6_15 _ _ (by simp) (integral (fun x : Fin m → ℤ => x root) (by intros; rfl))
    · intro z
      refine ⟨z • sign,?_,?_⟩
      · rw [map_smul,faceBoundary_zero.mpr ok,smul_zero]
      · simp [h.start]
    · intro x hx
      constructor
      · intro hz
        change x root = 0 at hz
        refine ⟨0,?_⟩
        funext j
        have := h.solve (faceBoundary_zero.mp hx) j
        rw [hz,zero_mul] at this
        exact this.symm
      · rintro ⟨_,rfl⟩
        rfl
  obtain ⟨e⟩ := c.2
  exact e.finrank_eq.trans (by simp)

lemma top_zero {T : Fin m → Corners n} {root par sign edge depth}
    (h : Spread T root par sign edge depth) {a b : Fin n}
    (bad : ∑ i, sign i * along (T i) a b ≠ 0) :
    Betti (faceBoundary T) (0 : Null →ₗ[ℤ] (Fin m → ℤ)) = 0 := by
  have c : Computes (faceBoundary T) (0 : Null →ₗ[ℤ] (Fin m → ℤ)) Null := by
    apply injectiveTop
    intro x hx
    have eq := faceBoundary_zero.mp hx
    have e : x root * ∑ i, sign i * along (T i) a b = 0 := by
      rw [← eq a b,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h.solve eq i,mul_assoc]
    have r := (mul_eq_zero.mp e).resolve_right bad
    funext j
    rw [h.solve eq j,r,zero_mul]; rfl
  obtain ⟨e⟩ := c.2
  exact e.finrank_eq.trans (by simp [Null])

/-- The boundary of multiples of a polygon, one integer for each side name. -/
def polygonBoundary (w : Word) : ℤ →ₗ[ℤ] (ℕ → ℤ) :=
  integral (fun z a => z * tilt a w) (by intro x y; funext a; simp [add_mul])

lemma polygon_top (w : Word) :
    (Level w → Betti (polygonBoundary w) (0 : Null →ₗ[ℤ] ℤ) = 1) ∧
    (¬ Level w → Betti (polygonBoundary w) (0 : Null →ₗ[ℤ] ℤ) = 0) := by
  constructor
  · intro h
    have z (x : ℤ) : polygonBoundary w x = 0 := by
      funext a; change x * tilt a w = 0; rw [h a,mul_zero]
    have c : Computes (polygonBoundary w) (0 : Null →ₗ[ℤ] ℤ) ℤ := by
      apply computation_6_15 _ _ (by simp) LinearMap.id (fun x => ⟨x,z x,rfl⟩)
      intro x _
      constructor
      · intro hx; exact ⟨0,by simpa using hx.symm⟩
      · rintro ⟨_,rfl⟩; rfl
    obtain ⟨e⟩ := c.2
    exact e.finrank_eq.trans (by simp)
  · intro h
    obtain ⟨a,ha⟩ := not_forall.mp h
    have c : Computes (polygonBoundary w) (0 : Null →ₗ[ℤ] ℤ) Null := by
      apply injectiveTop
      intro x hx
      exact (mul_eq_zero.mp (congrFun hx a)).resolve_right ha
    obtain ⟨e⟩ := c.2
    exact e.finrank_eq.trans (by simp [Null])

/-- The standard polygon of a closed normal form. -/
def standard (a : Normal) : Word := if a.twisted then CrosscapWord a.genus else HandleWord a.genus

lemma handles_level (n : ℕ) : Level (HandleWord n) := by
  intro a
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [HandleWord,figure_4_28,List.range_succ,List.flatMap_append,tilt_append] at ih ⊢
    rw [ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,handle,tilt_cons,tilt_nil]
    split_ifs <;> simp_all

lemma crosscaps_tilt (n a : ℕ) : tilt a (CrosscapWord n) = if a < n then 2 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CrosscapWord,figure_4_31,List.range_succ,List.flatMap_append,tilt_append] at ih ⊢
    rw [ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tilt_cons,tilt_nil]
    split_ifs <;> omega

/-- The second Betti number of a closed normal form is 1 or 0 according to orientability. -/
lemma standard_top (a : Normal) :
    Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = if a.twisted then 0 else 1 := by
  cases h : a.twisted
  · simpa [standard,h] using (polygon_top _).1 (handles_level a.genus)
  · simpa [standard,h] using (polygon_top (CrosscapWord a.genus)).2 (fun k => by
      have := k 0
      rw [crosscaps_tilt,if_pos (a.positive h)] at this
      omega)

/-- The characteristic and the second Betti number leave a single closed normal form. -/
theorem settled (b : Normal) (hb : b.holes = 0) (a : Normal) (ha : a.holes = 0)
    (chi : a.chi = b.chi)
    (top : Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) =
      if b.twisted then 0 else 1) : a = b := by
  refine (theorem_5_14_normal a b ha hb).mpr ⟨chi,?_⟩
  rw [standard_top] at top
  cases h : a.twisted <;> cases k : b.twisted <;> simp_all

/-- Exercise 6.16 for the list of Exercise 4.16(1). With characteristic -1 and second Betti
number 0 the surface is the sum of three projective planes. -/
theorem exercise_6_16_16_1 :
    (census firstMesh).chi = -1 ∧
    Betti (faceBoundary firstMeshTriples) (0 : Null →ₗ[ℤ] (_ → ℤ)) = 0 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -1 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 0 → a = ⟨true,3,0,by decide⟩) ∧
    IteratedSum ProjectivePlane 3 (MeshSpace firstMesh) :=
  ⟨exercise_5_10_16_1.2.1,top_zero firstMesh_spread (a := 9) (b := 10) (by decide +kernel),
    fun a ha h k => settled ⟨true,3,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_16_1.2⟩
abbrev FirstListFromBettiNumbers := exercise_6_16_16_1

/-- Exercise 6.16 for the list of Exercise 4.16(2). With characteristic -1 and second Betti
number 0 the surface is the sum of three projective planes. -/
theorem exercise_6_16_16_2 :
    (census secondMesh).chi = -1 ∧
    Betti (faceBoundary secondMeshTriples) (0 : Null →ₗ[ℤ] (_ → ℤ)) = 0 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -1 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 0 → a = ⟨true,3,0,by decide⟩) ∧
    IteratedSum ProjectivePlane 3 (MeshSpace secondMesh) :=
  ⟨exercise_5_10_16_2.2.1,top_zero secondMesh_spread (a := 5) (b := 23) (by decide +kernel),
    fun a ha h k => settled ⟨true,3,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_16_2.2⟩
abbrev SecondListFromBettiNumbers := exercise_6_16_16_2

/-- Exercise 6.16 for the list of Exercise 4.16(3). With characteristic -2 and second Betti
number 1 the surface is the sum of two tori. -/
theorem exercise_6_16_16_3 :
    (census thirdMesh).chi = -2 ∧
    Betti (faceBoundary thirdMeshTriples) (0 : Null →ₗ[ℤ] (_ → ℤ)) = 1 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -2 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 1 → a = ⟨false,2,0,by decide⟩) ∧
    IteratedSum Torus 2 (MeshSpace thirdMesh) :=
  ⟨exercise_5_10_16_3.2.1,top_one thirdMesh_spread (by decide +kernel),
    fun a ha h k => settled ⟨false,2,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_16_3.2⟩
abbrev ThirdListFromBettiNumbers := exercise_6_16_16_3

/-- Exercise 6.16 for polygon (1) of Exercise 4.17. With characteristic -3 and second Betti
number 0 the surface is the sum of five projective planes. -/
theorem exercise_6_16_17_1 :
    euler 1 (firstPolygon.length / 2) 1 = -3 ∧
    Betti (polygonBoundary firstPolygon) (0 : Null →ₗ[ℤ] ℤ) = 0 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -3 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 0 → a = ⟨true,5,0,by decide⟩) ∧
    IteratedSum ProjectivePlane 5 (Pasted [firstPolygon]) :=
  ⟨exercise_5_10_17_1.2.1,(polygon_top _).2 (fun h => absurd (h 3) (by decide)),
    fun a ha h k => settled ⟨true,5,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_17_1⟩
abbrev FirstPolygonFromBettiNumbers := exercise_6_16_17_1

lemma secondPolygon_level : Level secondPolygon := by
  intro a
  simp only [secondPolygon,tilt_cons,tilt_nil]
  split_ifs <;> simp_all

/-- Exercise 6.16 for polygon (2) of Exercise 4.17. With characteristic -2 and second Betti
number 1 the surface is the sum of two tori. -/
theorem exercise_6_16_17_2 :
    euler 2 (secondPolygon.length / 2) 1 = -2 ∧
    Betti (polygonBoundary secondPolygon) (0 : Null →ₗ[ℤ] ℤ) = 1 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -2 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 1 → a = ⟨false,2,0,by decide⟩) ∧
    IteratedSum Torus 2 (Pasted [secondPolygon]) :=
  ⟨exercise_5_10_17_2.2.1,(polygon_top _).1 secondPolygon_level,
    fun a ha h k => settled ⟨false,2,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_17_2⟩
abbrev SecondPolygonFromBettiNumbers := exercise_6_16_17_2

/-- Exercise 6.16 for polygon (4) of Exercise 4.17. With characteristic -6 and second Betti
number 0 the surface is the sum of eight projective planes. -/
theorem exercise_6_16_17_4 :
    euler 2 (fourthPolygon.length / 2) 1 = -6 ∧
    Betti (polygonBoundary fourthPolygon) (0 : Null →ₗ[ℤ] ℤ) = 0 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -6 →
      Betti (polygonBoundary (standard a)) (0 : Null →ₗ[ℤ] ℤ) = 0 → a = ⟨true,8,0,by decide⟩) ∧
    IteratedSum ProjectivePlane 8 (Pasted [fourthPolygon]) :=
  ⟨exercise_5_10_17_4.2.1,(polygon_top _).2 (fun h => absurd (h 1) (by decide)),
    fun a ha h k => settled ⟨true,8,0,by decide⟩ rfl a ha (by rw [h]; decide) (by simpa using k),
    exercise_4_17_4⟩
abbrev FourthPolygonFromBettiNumbers := exercise_6_16_17_4

end
end Kinsey.TopologyOfSurfaces.Chapter06

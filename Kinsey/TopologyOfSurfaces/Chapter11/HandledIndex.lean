import Kinsey.TopologyOfSurfaces.Chapter11.IndexSum
import Kinsey.TopologyOfSurfaces.Chapter05.DoubleSeams
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariant

/-! The index sum on a smooth surface that is a sphere, a sum of tori or a sum
of projective planes. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter03 Chapter04 Chapter04.Words Chapter05 Counting Set
noncomputable section

variable {N : ℕ} {M : Set (Chapter02.Point N)} (h : SmoothSubmanifold 2 M)

/-- On a surface with a known polygon word the index sum and the Euler count of
every complex are the number attached to the word. -/
theorem index_named [CompactSpace M] [ConnectedSpace M] {a : Normal} (ha : a.holes = 0)
    (e : M ≃ₜ Pasted [a.word]) {v : M → Chapter02.Point N} (hv : TangentVectorField h v)
    (hi : IsolatedZeros v) : total h v = a.chi ∧
      ∀ {J : Type*} {C : Cells J M} {K : Set J} (hK : CellComplex C K), Realization C K = univ →
        (∀ i ∈ K, C.dim i ≤ 2) → CellEuler C K hK = a.chi := by
  have := h.1.1
  obtain ⟨m,n,-,⟨T⟩⟩ := surface_triangulable h.1
  have s : total h v = a.chi := by
    rw [index_sum h hv hi (simplex_complex T) (simplex_fills T) fun s hs => simplex_flat T hs,
      simplex_euler T]
    exact triangulated_chi T (closed_incidence T h.1) ha e
  exact ⟨s,fun hK hR le => (index_sum h hv hi hK hR le).symm.trans s⟩

/-- Exercise 11.21 (p. 240, PDF 246). On a smooth sum of `n` tori the indices add
up to `2 - 2n`, which is the Euler count of every complex on the surface. -/
theorem exercise_11_21 {n : ℕ} (sum : IteratedSum Torus n M) {v : M → Chapter02.Point N}
    (hv : TangentVectorField h v) (hi : IsolatedZeros v) : total h v = 2-2*(n:ℤ) ∧
      ∀ {J : Type*} {C : Cells J M} {K : Set J} (hK : CellComplex C K), Realization C K = univ →
        (∀ i ∈ K, C.dim i ≤ 2) → CellEuler C K hK = 2-2*(n:ℤ) := by
  obtain ⟨n0,_,_,⟨e⟩⟩ := tori_model sum
  let a : Normal := ⟨false,n,0,by simp⟩
  have w : a.word = HandleWord n := by simp [Normal.word,a,n0.ne']
  have c : a.chi = 2-2*(n:ℤ) := by simp [Normal.chi,a]
  have := index_named h (a := a) rfl (e.trans (w ▸ .refl _)) hv hi
  rwa [c] at this
abbrev HandledTorusIndex := @exercise_11_21

/-- Exercise 11.22 (p. 240, PDF 246). On a smooth sum of `n` projective planes the
indices add up to `2 - n`, which is the Euler count of every complex on it. -/
theorem exercise_11_22 {n : ℕ} (sum : IteratedSum ProjectivePlane n M) {v : M → Chapter02.Point N}
    (hv : TangentVectorField h v) (hi : IsolatedZeros v) : total h v = 2-(n:ℤ) ∧
      ∀ {J : Type*} {C : Cells J M} {K : Set J} (hK : CellComplex C K), Realization C K = univ →
        (∀ i ∈ K, C.dim i ≤ 2) → CellEuler C K hK = 2-(n:ℤ) := by
  obtain ⟨n0,_,_,⟨e⟩⟩ := planes_model sum
  let a : Normal := ⟨true,n,0,fun _ => n0⟩
  have w : a.word = CrosscapWord n := by simp [Normal.word,a]
  have c : a.chi = 2-(n:ℤ) := by simp [Normal.chi,a]
  have := index_named h (a := a) rfl (e.trans (w ▸ .refl _)) hv hi
  rwa [c] at this
abbrev CrosscapIndex := @exercise_11_22

/-- On a smooth sphere, in whatever space it lies, the indices add up to two. -/
theorem sphere_total (e : M ≃ₜ Chapter01.Globe) {v : M → Chapter02.Point N}
    (hv : TangentVectorField h v) (hi : IsolatedZeros v) : total h v = 2 := by
  obtain ⟨g⟩ := sphere_word 0
  have := one_connected [Mark.mk 0 true,Mark.mk 0 false]
  let u := e.trans g.symm
  have : CompactSpace M := u.symm.compactSpace
  have : ConnectedSpace M := u.symm.surjective.connectedSpace u.symm.continuous
  let a : Normal := ⟨false,0,0,by simp⟩
  have c : a.chi = 2 := by simp [Normal.chi,a]
  exact (index_named.{0} h (a := a) rfl u hv hi).1.trans c

end
end Kinsey.TopologyOfSurfaces.Chapter11

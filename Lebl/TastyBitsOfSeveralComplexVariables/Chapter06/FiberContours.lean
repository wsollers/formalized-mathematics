import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Sheets
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Integration

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 AppendixB Metric Set Filter Function
open scoped Topology
variable {n m : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

namespace FiberContours

def circles (a : Fin m → ℂ) {r : Fin m → ℝ} (pos : ∀ i, 0 < r i) : Cycle where
  n := m
  path i := AppendixB.circle (a i) (pos i)
  closed i := by
    simpa [ClosedPath,p205_l02,AppendixB.circle] using (periodic_circleMap (a i) (r i)).eq.symm

/-- A cycle of disjoint circles has index one inside any one disc,
and zero outside the union of closed discs. -/
lemma indices {a : Fin m → ℂ} {r : Fin m → ℝ} (pos : ∀ i, 0 < r i)
    (sub : ∀ i, closedBall (a i) (r i) ⊆ D)
    (sep : Pairwise (Disjoint on fun i => closedBall (a i) (r i))) :
    let Γ := circles a pos
    (Contour.ofCycle Γ).K ⊆ D ∧ (∀ z ∉ D, CycleIndex Γ z = 0) ∧
    ∀ i, ∀ z ∈ ball (a i) (r i), z ∉ (Contour.ofCycle Γ).K ∧ CycleIndex Γ z = 1 := by
  have trace (z : ℂ) : z ∈ (Contour.ofCycle (circles a pos)).K ↔
      ∃ i, z ∈ sphere (a i) (r i) := by
    change z ∈ ⋃ i, (ringPath (a i) (pos i)).K ↔ _
    simp only [mem_iUnion,ring_trace]
  have winding (z : ℂ) : CycleIndex (circles a pos) z =
      ∑ i, (ringPath (a i) (pos i)).index z := rfl
  refine ⟨fun z hz => ?_,fun z out => ?_,fun i z hz => ?_⟩
  · obtain ⟨i,hi⟩ := (trace z).mp hz
    exact sub i (sphere_subset_closedBall hi)
  · rw [winding]
    exact Finset.sum_eq_zero fun i _ => ring_index_out _ _ (fun h => out (sub i h))
  · have miss (j) (ne : j ≠ i) : z ∉ closedBall (a j) (r j) := fun hit =>
      disjoint_left.mp (sep ne) hit (ball_subset_closedBall hz)
    constructor
    · intro touch
      obtain ⟨j,hj⟩ := (trace z).mp touch
      by_cases same : j = i
      · subst j
        exact (mem_ball.mp hz).ne (mem_sphere.mp hj)
      exact miss j same (sphere_subset_closedBall hj)
    · rw [winding,Finset.sum_eq_single i]
      · exact ring_index_in _ _ hz
      · exact fun j _ ne => ring_index_out _ _ (miss j ne)
      · simp
end FiberContours
open FiberContours

/-- Use nested circle cycles for γ and λ. This avoids assuming
that the fiber domain is simply connected. Each cycle has index one
at every nearby zero and index zero on the complement of D. -/
theorem p178_l16 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    {p : Space n} (hp : p ∈ U) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (r : Fin m → ℝ) (pos : ∀ i, 0 < r i),
      Injective a ∧ range a = zerosAt F D p ∧
      (∀ i, closedBall (a i) (r i) ⊆ D) ∧
      Pairwise (Disjoint on fun i => closedBall (a i) (r i)) ∧
      let small := circles a (fun i => half_pos (pos i))
      let large := circles a pos
      (∀ Γ ∈ ({small,large} : Set Cycle), (Contour.ofCycle Γ).K ⊆ D ∧
        ∀ z ∉ D, CycleIndex Γ z = 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ z ∈ zerosAt F D x,
        (∃ i, z ∈ ball (a i) (r i / 2)) ∧
        ∀ Γ ∈ ({small,large} : Set Cycle), z ∉ (Contour.ofCycle Γ).K ∧
          CycleIndex Γ z = 1 := by
  classical
  let Z := zerosAt F D p
  have finite : Z.Finite := p178_l14 b d h e hp
  letI := finite.fintype
  let m := Fintype.card Z
  let labels : Fin m ≃ Z := (Fintype.equivFin Z).symm
  let a (i) := (labels i).val
  have inj : Injective a := Subtype.val_injective.comp labels.injective
  have all : range a = Z := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (labels i).property
    · intro hz
      exact ⟨labels.symm ⟨z,hz⟩,congrArg Subtype.val (labels.apply_symm_apply ⟨z,hz⟩)⟩
  obtain ⟨W,nbhd,dis⟩ := finite.t2_separation
  choose r pos inside using fun i => Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (d.1.mem_nhds (show a i ∈ D from (labels i).property.1))
      ((nbhd (a i)).2.mem_nhds (nbhd (a i)).1))
  have sub (i) : closedBall (a i) (r i) ⊆ D := (inside i).trans inter_subset_left
  have sep : Pairwise (Disjoint on fun i => closedBall (a i) (r i)) := by
    intro i j ne
    exact (dis (labels i).property (labels j).property (mt (@inj i j) ne)).mono
      ((inside i).trans inter_subset_right) ((inside j).trans inter_subset_right)
  have half (i) : closedBall (a i) (r i / 2) ⊆ closedBall (a i) (r i) :=
    closedBall_subset_closedBall (half_le_self (pos i).le)
  obtain ⟨smallIn,smallOut,smallIndex⟩ := indices (fun i => half_pos (pos i))
    (fun i => (half i).trans (sub i)) (fun i j ne => (sep ne).mono (half i) (half j))
  obtain ⟨largeIn,largeOut,largeIndex⟩ := indices pos sub sep
  refine ⟨m,a,r,pos,inj,all,sub,sep,?_,?_⟩
  · intro Γ mem
    rcases mem_insert_iff.mp mem with rfl | eq
    · exact ⟨smallIn,smallOut⟩
    · rw [mem_singleton_iff.mp eq]
      exact ⟨largeIn,largeOut⟩
  have cover : Z ⊆ ⋃ i, ball (a i) (r i/2) := by
    rw [← all]
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨i,mem_ball_self (half_pos (pos i))⟩
  filter_upwards [o.1.mem_nhds hp, p178_l16_confinement b h e hp
    (isOpen_iUnion fun _ => isOpen_ball) cover] with x hx near
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (near hx hz)
  refine ⟨⟨i,hi⟩,?_⟩
  intro Γ mem
  rcases mem_insert_iff.mp mem with rfl | eq
  · exact smallIndex i z hi
  · rw [mem_singleton_iff.mp eq]
    exact largeIndex i z (ball_subset_ball (half_le_self (pos i).le) hi)

abbrev NestedFiberContours := @p178_l16

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

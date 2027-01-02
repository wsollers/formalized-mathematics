import Kinsey.TopologyOfSurfaces.Chapter05.BandOrientation
import Kinsey.TopologyOfSurfaces.Chapter06.SurfaceGroups

/-! Theorem 6.20: the second homology group of a compact connected surface without boundary. -/

namespace Kinsey.TopologyOfSurfaces.Chapter06
open Chapter04 Chapter04.Words Chapter05 Chapter05.EdgeValues Module
noncomputable section
open scoped Classical

private lemma cancels {T : Fin m → Corners n} {x : Fin m → ℤ} (hx : trianglesToEdges T x = 0) :
    (fun i => (x i : ℚ)) ∈ Cancelling T ℚ := by
  refine mem_cancelling.mpr fun e => ?_
  have := congrFun hx e
  change ∑ i, x i * along (T i) e.1.1 e.1.2 = 0 at this
  exact_mod_cast this

/-- Directed triangles generate the second group. -/
theorem directed_computes {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) (root : Fin m)
    (h : ClosedSurfaceIncidence fun i => corners (T i)) (link : Linked T) (d : Directed T) :
    Computes (trianglesToEdges T) (0 : Null →ₗ[ℤ] _) ℤ := by
  obtain ⟨t,unit,sum⟩ := d
  have zero : trianglesToEdges T t = 0 := by funext e; exact sum _ _
  apply computation_6_15 _ _ (by simp) (integral (fun x : Fin m → ℤ => x root) (by intros; rfl))
  · intro z
    refine ⟨(z * t root) • t,?_,?_⟩
    · rw [map_smul,zero,smul_zero]
    · rcases unit root with h | h <;> simp [h]
  · intro x hx
    constructor
    · intro hz
      change x root = 0 at hz
      refine ⟨0,?_⟩
      funext j
      have := passes up h link (cancels hx) root j
      simp only [hz,Int.cast_zero,neg_zero,or_self,Int.cast_eq_zero] at this
      exact this.symm
    · rintro ⟨_,rfl⟩
      rfl

/-- Without a consistent direction the second group vanishes. -/
theorem undirected_computes {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) (root : Fin m)
    (h : ClosedSurfaceIncidence fun i => corners (T i)) (link : Linked T) (d : ¬ Directed T) :
    Computes (trianglesToEdges T) (0 : Null →ₗ[ℤ] _) Null := by
  apply injectiveTop
  intro x hx
  have sub : Subsingleton (Cancelling T ℚ) :=
    finrank_zero_iff.mp ((directed_rank (K := ℚ) two_ne_zero up h link root).2 d)
  funext i
  have : (x i : ℚ) = 0 := congrFun (congrArg Subtype.val
    (Subsingleton.elim (⟨_,cancels hx⟩ : Cancelling T ℚ) 0)) i
  exact_mod_cast this

/-- Theorem 6.20. The group is that of any finite triangulation, and there is one. An orientable
surface is one that contains no Möbius band.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem theorem_6_20_corrected {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) :
    (∃ m n, ∃ S : Triangulation (Fin m) (Fin n) X, ∃ s : Fin m → Corners n,
      (∀ i, Rising (s i)) ∧ S.labels = fun i => corners (s i)) ∧
    ∀ m n, ∀ S : Triangulation (Fin m) (Fin n) X, ∀ s : Fin m → Corners n,
      (∀ i, Rising (s i)) → (S.labels = fun i => corners (s i)) →
      (¬ ContainsMobiusBand X → Nonempty (Second s ≃ₗ[ℤ] ℤ)) ∧
      (ContainsMobiusBand X → Nonempty (Second s ≃ₗ[ℤ] Null)) := by
  have := h.1
  refine ⟨?_,fun m n S s us es => ?_⟩
  · obtain ⟨m,n,_,⟨S⟩⟩ := surface_triangulable h
    obtain ⟨s,us,es⟩ := rising_labels S (closed_incidence S h)
    exact ⟨m,n,S,s,us,es⟩
  have band := p143_l04 h S us es
  obtain ⟨i⟩ := surface_root S
  obtain ⟨g⟩ := meshCoordinates S
  have iS : ClosedSurfaceIncidence S.labels := closed_incidence S h
  have hc : PreconnectedSpace (MeshSpace S.labels) :=
    g.surjective.denseRange.preconnectedSpace g.continuous
  rw [es] at iS hc
  have link := space_linked iS hc
  exact ⟨fun no => (directed_computes us i iS link (not_not.mp fun d => no (band.mp d))).2,
    fun yes => (undirected_computes us i iS link (band.mpr yes)).2⟩
abbrev TopGroupDecidesOrientation := @theorem_6_20_corrected

/-- The empty surface contains no Möbius band, but its second group is zero. -/
theorem theorem_6_20_counterexample :
    ¬ ∀ (X : Type) [TopologicalSpace X], Surface X → CompactSpace X → PreconnectedSpace X →
      ¬ ContainsMobiusBand X → ∀ (m n : ℕ) (S : Triangulation (Fin m) (Fin n) X)
        (s : Fin m → Corners n), (∀ i, Rising (s i)) → (S.labels = fun i => corners (s i)) →
        Nonempty (Second s ≃ₗ[ℤ] ℤ) := by
  intro all
  letI : TopologicalSpace Empty := ⊥
  have hs : Surface Empty := ⟨inferInstance,fun x => nomatch x⟩
  obtain ⟨m,n,⟨S⟩⟩ := p083_l04 hs
  obtain ⟨s,us,es⟩ := rising_labels S (closed_incidence S hs)
  obtain ⟨e⟩ := all Empty hs inferInstance inferInstance empty_band m n S s us es
  have := no_triangles S
  have : Subsingleton (Second s) := (Submodule.Quotient.mk_surjective _).subsingleton
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1)))
abbrev EmptySurfaceHasNoTopClass := theorem_6_20_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter06

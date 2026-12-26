import Wilansky.TopologyForAnalysis.Chapter14.ClopenOrder
import Mathlib.Order.PrimeSeparator

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Order Set TopologicalSpace Chapter02
universe u
variable {B : Type u} [BooleanAlgebra B]

private def spectrum (B : Type u) [BooleanAlgebra B] : Set (B → Bool) :=
  {v | v ⊥ = false ∧ (∀ a, v aᶜ = !(v a)) ∧ ∀ a b, v (a ⊔ b) = (v a || v b)}

private theorem closedSpectrum : IsClosed (spectrum B) := by
  have complement (a : B) : Continuous (fun v : B → Bool => !(v a)) :=
    (show Continuous Bool.not from continuous_of_discreteTopology).comp (continuous_apply a)
  have join (a b : B) : Continuous (fun v : B → Bool => v a || v b) := by
    have pair : Continuous (fun v : B → Bool => (v a,v b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact (show Continuous (fun t : Bool × Bool => t.1 || t.2) from
      continuous_of_discreteTopology).comp pair
  simp only [spectrum,setOf_and,setOf_forall]
  exact (isClosed_eq (continuous_apply _) continuous_const).inter
    ((isClosed_iInter fun a => isClosed_eq (continuous_apply _) (complement a)).inter
      (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (continuous_apply _) (join a b)))

private def cylinder (a : B) : Clopens (spectrum B) := by
  have coordinate : Continuous (fun v : spectrum B => v.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  exact ⟨{v | v.val a = true},isClosed_eq coordinate continuous_const,
    (isOpen_discrete ({true} : Set Bool)).preimage coordinate⟩

private theorem complementCylinder (a : B) (v : spectrum B) :
    v ∈ cylinder aᶜ ↔ v ∉ cylinder a := by
  change v.val aᶜ = true ↔ v.val a ≠ true
  rw [v.property.2.1]
  cases v.val a <;> decide

private theorem unionCylinder (a b : B) (v : spectrum B) :
    v ∈ cylinder (a ⊔ b) ↔ v ∈ cylinder a ∨ v ∈ cylinder b := by
  change v.val (a ⊔ b) = true ↔ v.val a = true ∨ v.val b = true
  rw [v.property.2.2,Bool.or_eq_true]

private theorem cylinderOrder (a b : B) : cylinder a ≤ cylinder b ↔ a ≤ b := by
  classical
  constructor
  · intro included
    by_contra outside
    have apart : Disjoint (PFilter.principal a : Set B) (Order.Ideal.principal b : Set B) :=
      disjoint_left.mpr fun _ first second => outside
        ((PFilter.mem_principal.mp first).trans (Order.Ideal.mem_principal.mp second))
    obtain ⟨J,prime,contains,misses⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal apart
    let value := fun c : B => decide (c ∉ J)
    have code : value ∈ spectrum B := by
      refine ⟨by simp [value,J.bot_mem],?_,?_⟩
      · intro c
        have opposite : cᶜ ∈ J ↔ c ∉ J :=
          ⟨prime.toIsProper.notMem_of_compl_mem,prime.compl_mem_of_notMem⟩
        by_cases hit : c ∈ J <;> simp [value,opposite,hit]
      intro c d
      by_cases left : c ∈ J <;> by_cases right : d ∈ J <;>
        simp [value,Order.Ideal.sup_mem_iff,left,right]
    have large : a ∉ J := disjoint_left.mp misses (PFilter.mem_principal.mpr le_rfl)
    have small : b ∈ J := contains (Order.Ideal.mem_principal.mpr le_rfl)
    have impossible : value b = true :=
      included (show (⟨value,code⟩ : spectrum B) ∈ cylinder a from decide_eq_true large)
    exact of_decide_eq_true impossible small
  intro less v hit
  have either := (unionCylinder a b v).mpr (Or.inl hit)
  rwa [sup_eq_right.mpr less] at either

private theorem distinguishingCylinder {v w : spectrum B} (different : v ≠ w) :
    ∃ a, v ∈ cylinder a ∧ w ∉ cylinder a := by
  by_contra! none
  apply different
  apply Subtype.ext
  funext a
  have forward : v.val a = true → w.val a = true := none a
  have backward : v.val a ≠ true → w.val a ≠ true :=
    fun miss => (complementCylinder a w).mp (none _ ((complementCylinder a v).mpr miss))
  cases left : v.val a <;> cases right : w.val a <;> simp_all

private theorem coverByCylinder [CompactSpace (spectrum B)] {K : Set (spectrum B)}
    (compact : IsCompact K) (U : Set (spectrum B))
    (localCover : ∀ v ∈ K, ∃ a : B, v ∈ cylinder a ∧ (cylinder a : Set (spectrum B)) ⊆ U) :
    ∃ a : B, K ⊆ (cylinder a : Set (spectrum B)) ∧ (cylinder a : Set (spectrum B)) ⊆ U := by
  let choices := {a : B // (cylinder a : Set (spectrum B)) ⊆ U}
  haveI : Nonempty choices := ⟨⟨⊥,fun v hit => False.elim
    ((by decide : false ≠ true) (v.property.1.symm.trans hit))⟩⟩
  obtain ⟨a,inside⟩ := compact.elim_directed_cover
    (fun a : choices => (cylinder a.val : Set (spectrum B))) (fun a => (cylinder a.val).isOpen)
    (by
      intro v hit
      obtain ⟨a,member,small⟩ := localCover v hit
      exact mem_iUnion.mpr ⟨⟨a,small⟩,member⟩)
    (by
      intro a b
      exact ⟨⟨a.val ⊔ b.val,fun v hit =>
        ((unionCylinder _ _ v).mp hit).elim (@a.property v) (@b.property v)⟩,
        (cylinderOrder _ _).mpr le_sup_left,(cylinderOrder _ _).mpr le_sup_right⟩)
  exact ⟨a.val,inside,a.property⟩

private theorem cylinderOnto [CompactSpace (spectrum B)] : Function.Surjective (cylinder (B := B)) := by
  intro U
  have localCover (v : spectrum B) (hit : v ∈ U) :
      ∃ a, v ∈ cylinder a ∧ (cylinder a : Set (spectrum B)) ⊆ U := by
    obtain ⟨b,covers,misses⟩ := coverByCylinder U.isOpen.isClosed_compl.isCompact {v}ᶜ (by
      intro w outside
      obtain ⟨a,member,miss⟩ := distinguishingCylinder (show w ≠ v from fun eq => outside (eq.symm ▸ hit))
      exact ⟨a,member,fun y hy eq => miss ((show y = v from eq) ▸ hy)⟩)
    exact ⟨bᶜ,(complementCylinder b v).mpr (fun member => misses member rfl),
      fun w member => by_contradiction fun outside =>
        (complementCylinder b w).mp member (covers outside)⟩
  obtain ⟨a,contains,inside⟩ := coverByCylinder U.isClosed.isCompact U localCover
  exact ⟨a,le_antisymm inside contains⟩

theorem p322_l46 (B : Type u) [BooleanAlgebra B] :
    ∃ (X : Type u) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      ZeroDimensional X ∧ Nonempty (B ≃o Clopens X) := by
  haveI : CompactSpace (spectrum B) := isCompact_iff_compactSpace.mp closedSpectrum.isCompact
  have one : Function.Injective (cylinder (B := B)) := fun _ _ same =>
    le_antisymm ((cylinderOrder _ _).mp same.le) ((cylinderOrder _ _).mp same.ge)
  exact ⟨spectrum B,inferInstance,inferInstance,inferInstance,p322_l49,
    ⟨⟨Equiv.ofBijective cylinder ⟨one,cylinderOnto⟩,cylinderOrder _ _⟩⟩⟩
abbrev BooleanAlgebraRepresentedByClopens := p322_l46 -- 322:46-49 | Binary characters form a closed cube subspace. Prime ideals detect order, and compact separation makes every clopen a coordinate. | DistribLattice.prime_ideal_of_disjoint_filter_ideal,IsCompact.elim_directed_cover

end Wilansky.TopologyForAnalysis.Chapter14

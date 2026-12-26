import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter12.Category
import Wilansky.TopologyForAnalysis.Chapter12.Hyperplanes
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Separation.GDelta

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace

private def twoGenerators (r : ℝ) : AddSubgroup ℝ where
  carrier := range (fun p : ℚ × ℚ => (p.1 : ℝ) + p.2*r)
  zero_mem' := ⟨(0,0),by simp⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
    exact ⟨(a+c,b+d),by simp [add_mul]; ring⟩
  neg_mem' := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact ⟨(-a,-b),by simp; ring⟩

theorem problem_12_1_206 :
    ∃ (G : AddSubgroup (ℕ → ℝ)) (S : AddSubgroup G),
      BaireSpace G ∧ IsGδ (S : Set G) ∧ ¬ IsClosed (S : Set G) := by
  have infinite : ¬ Module.Finite ℝ (ℕ → ℝ) := by
    intro finite
    exact Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ)
  obtain ⟨H,maximal,large⟩ := problem_12_4_203 infinite
    (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  obtain ⟨f,nonzero,kernel⟩ := (problem_12_4_111_kernel H).mp maximal
  obtain ⟨v,value⟩ : ∃ v, f v ≠ 0 := by
    by_contra! vanishes
    exact nonzero (LinearMap.ext vanishes)
  let u := (f v)⁻¹ • v
  have unit : f u = 1 := by simp [u,value]
  have recover (a : ℝ) : f (a • u) = a := by simp [unit]
  obtain ⟨r,irrational⟩ := dense_irrational.nonempty
  let G := (twoGenerators r).comap f.toAddMonoidHom
  have baire : BaireSpace G := by
    apply (problem_12_1_115 (G := Multiplicative G)).mpr
    intro small
    have negligible : IsMeagre (G : Set (ℕ → ℝ)) := by
      simpa using IsInducing.subtypeVal.isMeagre_image (show IsMeagre (univ : Set G) from small)
    apply large
    apply negligible.mono
    rw [← kernel]
    intro x member
    change f x ∈ twoGenerators r
    rw [LinearMap.mem_ker.mp member]
    exact AddSubgroup.zero_mem _
  let rationals : ℚ →+ G := {
    toFun q := ⟨(q : ℝ) • u,by
      change f ((q : ℝ) • u) ∈ twoGenerators r
      rw [recover]
      exact ⟨(q,0),by simp⟩⟩
    map_zero' := Subtype.ext (by simp)
    map_add' a b := Subtype.ext (by simp [add_smul]) }
  let line := Submodule.span ℝ {u}
  let slice : Set G := Subtype.val ⁻¹' (line : Set (ℕ → ℝ))
  have sparse : slice.Countable := by
    have countable : (twoGenerators r : Set ℝ).Countable := countable_range _
    apply ((countable.image (fun a => a • u)).preimage Subtype.val_injective).mono
    rintro ⟨x,inGroup⟩ onLine
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ line from onLine)
    exact ⟨a,by rw [← recover a]; exact inGroup,rfl⟩
  refine ⟨G,rationals.range,baire,?_,?_⟩
  · have closed : IsClosed slice := line.closed_of_finiteDimensional.preimage continuous_subtype_val
    have inside : (rationals.range : Set G) ⊆ slice := by
      rintro _ ⟨q,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨(q : ℝ),rfl⟩
    have represented : (rationals.range : Set G) = slice ∩ (slice \ rationals.range)ᶜ := by
      exact Set.ext fun x => ⟨fun member => ⟨inside member,fun bad => bad.2 member⟩,
        fun member => Classical.byContradiction fun absent => member.2 ⟨member.1,absent⟩⟩
    rw [represented]
    exact closed.isGδ.inter (sparse.mono sdiff_subset).isGδ_compl
  intro closed
  let point : G := ⟨r • u,by
    change f (r • u) ∈ twoGenerators r
    rw [recover]
    exact ⟨(0,1),by simp⟩⟩
  have near : point ∈ closure (rationals.range : Set G) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have regular : Continuous (fun a : ℝ => a • u) := continuous_id.smul continuous_const
    have lifts : MapsTo (fun a : ℝ => a • u) (range ((↑) : ℚ → ℝ))
        (Subtype.val '' (rationals.range : Set G)) := by
      rintro _ ⟨q,rfl⟩
      exact ⟨rationals q,⟨q,rfl⟩,rfl⟩
    exact lifts.closure regular (Rat.denseRange_cast r)
  rw [closed.closure_eq] at near
  obtain ⟨q,equal⟩ := near
  have same : f ((q : ℝ) • u) = f (r • u) := congrArg (fun x : G => f x) equal
  rw [recover,recover] at same
  exact irrational ⟨q,same⟩
abbrev BaireGroupWithNonclosedCountableIntersectionSubgroup := problem_12_1_206 -- 271:31

end Wilansky.TopologyForAnalysis.Chapter12

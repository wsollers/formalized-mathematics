import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Confinement
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Division

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Polynomial
open scoped Topology
variable {n k i j : ℕ} {U : Set (Space n)} {D : Set ℂ} {P Q R : Space n → ℂ[X]}

namespace Cylinder

def locus (L : Space (n+1) ≃L[ℂ] Space n × ℂ)
    (U : Set (Space n)) (D : Set ℂ) (P : Space n → ℂ[X]) :=
  {y | L y ∈ U ×ˢ D ∧ (P (L y).1).eval (L y).2 = 0}

lemma analytic (L : Space (n+1) ≃L[ℂ] Space n × ℂ) (op : IsOpen D)
    (poly : definition_6_2_2 U k P) :
    Subvariety (L ⁻¹' (U ×ˢ D)) (locus L U D P) :=
  single_eqn ((poly.1.prod op).preimage L.continuous) (fun _ h => h.1)
    (fun y => (P (L y).1).eval (L y).2)
    ((weier_diff poly D).comp L.differentiable.differentiableOn (fun _ h => h))
    fun _ h => ⟨fun a => a.2,fun a => ⟨h,a⟩⟩

lemma exclusiveRoot (L : Space (n+1) ≃L[ℂ] Space n × ℂ)
    (q : definition_6_2_2 U i Q) (r : definition_6_2_2 U j R)
    (degree : i ≠ 0) {x : Space n} (hx : x ∈ U)
    (inside : ∀ w ∈ (Q x).roots, w ∈ D)
    (sep : Disjoint (Q x).roots (R x).roots) :
    ¬ locus L U D Q ⊆ locus L U D R := by
  obtain ⟨monic,deg⟩ := q.2.2.1 _ hx
  have count : (Q x).roots.card = i := (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans deg
  obtain ⟨w,hw⟩ := Multiset.card_pos_iff_exists_mem.mp (count.symm ▸ Nat.pos_of_ne_zero degree)
  intro sub
  have mem : L.symm (x,w) ∈ locus L U D Q := by
    unfold locus
    rw [mem_setOf,L.apply_symm_apply]
    exact ⟨⟨hx,inside w hw⟩,(Polynomial.mem_roots monic.ne_zero).mp hw⟩
  have hit := (sub mem).2
  rw [L.apply_symm_apply] at hit
  exact Multiset.disjoint_left.mp sep hw
    ((Polynomial.mem_roots (r.2.2.1 x hx).1.ne_zero).mpr hit)
end Cylinder

/-- At a simple fiber near the origin, each positive-degree factor
has a root that is missed by the other. Their zero sets would
therefore give a genuine decomposition of the hypersurface. -/
theorem exercise_6_6_1 (L : Space (n+1) ≃L[ℂ] Space n × ℂ)
    (op : IsOpen D) (origin : 0 ∈ D) (p : definition_6_2_2 U k P)
    (simple : (0 : Space n) ∈ closure {x ∈ U | (P x).roots.Nodup})
    (connected : IsConnected (Reg (Cylinder.locus L U D P)))
    (q : definition_6_2_2 U i Q) (r : definition_6_2_2 U j R)
    (prod : ∀ x ∈ U, P x = Q x * R x) :
    EqOn Q (fun _ => 1) U ∨ EqOn R (fun _ => 1) U := by
  by_cases left : i = 0
  · exact Or.inl fun x hx => (q.2.2.1 x hx).1.natDegree_eq_zero.mp
      ((q.2.2.1 x hx).2.trans left)
  by_cases right : j = 0
  · exact Or.inr fun x hx => (r.2.2.1 x hx).1.natDegree_eq_zero.mp
      ((r.2.2.1 x hx).2.trans right)
  obtain ⟨ρ,pos,small⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds origin)
  obtain ⟨x,⟨inQ,inR⟩,hx,distinct⟩ := mem_closure_iff_nhds.mp simple _
    ((p170_l18 q pos).and (p170_l18 r pos))
  rw [prod _ hx,roots_mul ((q.2.2.1 x hx).1.mul (r.2.2.1 x hx).1).ne_zero] at distinct
  have sep := (Multiset.nodup_add.mp distinct).2.2
  exfalso
  apply exercise_6_7_3_connected (W := L ⁻¹' (U ×ˢ D)) connected
  refine ⟨Cylinder.analytic L op p,_,_,Cylinder.analytic L op q,Cylinder.analytic L op r,?_,
    Cylinder.exclusiveRoot L q r left hx (fun w hw => small (inQ w hw)) sep,
    Cylinder.exclusiveRoot L r q right hx (fun w hw => small (inR w hw)) sep.symm⟩
  ext y
  by_cases mem : L y ∈ U ×ˢ D
  · simp only [Cylinder.locus,mem_setOf,mem_union,mem,true_and,prod _ mem.1,eval_mul,mul_eq_zero]
  · simp only [Cylinder.locus,mem_setOf,mem_union,mem,false_and,or_self]

abbrev ConnectedSimpleHypersurfaceIrreducible := @exercise_6_6_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

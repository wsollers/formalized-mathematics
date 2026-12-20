import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Obstruction
import Mathlib.LinearAlgebra.Dimension.Finite

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Function Set Filter
open scoped ContDiff Topology

private abbrev Z := exercise_4_4_4_closed puncture_domain.1 1
private abbrev H := Dolbeault puncture_domain.1 0 1
private abbrev A := punctureCover
private def pole (i : ℕ) (x : Space 2) := (x 0 ^ (i+1) * x 1)⁻¹

private lemma pole_form (i : ℕ) :
    ∃ (a : Z) (f : Bool → Space 2 → ℂ),
      (∀ j, Solves (A.W j) (fun l => a.val {l}) (f j)) ∧
      EqOn (fun x => f false x - f true x) (pole i) (A.W false ∩ A.W true) := by
  have t := good_edges puncture_domain.1 (z := fun x => x 0 ^ (i+1)) (w := fun x => x 1)
    (by fun_prop) (by fun_prop) (fun x hx => (coord_ne x hx).imp_left (fun h => pow_ne_zero _ h))
  let h := edge (fun x : Space 2 => x 0 ^ (i+1)) (fun x => x 1)
  have d : definition_4_6_1 A h := by
    have e : ∀ j, A.W j = {x ∈ puncture | (if j then x 1 else x 0 ^ (i+1)) ≠ 0} := by
      intro j; cases j <;> ext x <;> simp [A,punctureCover,twoPatches]
    unfold definition_4_6_1 additive
    simp_rw [e]
    exact t
  obtain ⟨f,r,l⟩ := lemma_4_6_4 A d.2 fun j k =>
    holo_smooth ((A.op j).inter (A.op k)) (d.1 j k)
  obtain ⟨g,s,w,q⟩ := p154_l06 A r fun j k => (d.1 j k).congr (l j k)
  obtain ⟨a,b,u⟩ := one_column s
  have c : Cycle puncture 1 a := (cycle_one puncture_domain.1 b).mpr (by simp_rw [u]; exact w)
  exact ⟨⟨a,c⟩,f,fun j => by simpa only [u] using q j,l false true⟩

private lemma no_relation {s : Finset ℕ} {c : ℕ → ℂ} {f : Bool → Space 2 → ℂ}
    (d : ∀ j, DifferentiableOn ℂ (f j) (A.W j))
    (e : ∀ x ∈ A.W false ∩ A.W true,
      f false x - f true x = ∑ i ∈ s, c i * pole i x) : ∀ i ∈ s, c i = 0 := by
  intro i hi
  by_contra h
  let T := s.filter (fun j => c j ≠ 0)
  have ne : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  let k := T.max' ne
  obtain ⟨hk,nk⟩ := Finset.mem_filter.mp (show k ∈ T from Finset.max'_mem _ _)
  let r (j : ℕ) (x : Space 2) := c j * x 0 ^ (k - (j+1)) / x 1
  let R (x) := ∑ j ∈ s.erase k, r j x
  have dr : DifferentiableOn ℂ R (A.W true) := by
    unfold R r
    simp only [div_eq_mul_inv]
    apply DifferentiableOn.fun_sum
    intro j _
    apply DifferentiableOn.mul (by fun_prop)
    exact DifferentiableOn.inv (by fun_prop) (fun _ m => m.2)
  have eq (x) (hx : x ∈ A.W false ∩ A.W true) :
      x 0 ^ k * (f false x - f true x) = c k * (x 0 * x 1)⁻¹ + R x := by
    have z : x 0 ≠ 0 := hx.1.2
    have w : x 1 ≠ 0 := hx.2.2
    rw [e _ hx,← Finset.add_sum_erase _ _ hk,mul_add,Finset.mul_sum]
    congr 1
    · unfold pole; rw [pow_succ]; field_simp
    apply Finset.sum_congr rfl
    intro j hj
    by_cases b : c j = 0
    · simp [b,r]
    obtain ⟨u,v⟩ := Finset.mem_erase.mp hj
    have t : j < k := lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_filter.mpr ⟨v,b⟩)) u
    have m : x 0 ^ k = x 0 ^ (k - (j+1)) * x 0 ^ (j+1) := by
      rw [← pow_add,Nat.sub_add_cancel t]
    unfold pole r
    rw [m]; field_simp
  let g (j : Bool) (x : Space 2) :=
    (x 0 ^ k * f j x + if j then R x else 0) / c k
  have dg (j) : DifferentiableOn ℂ (g j) (A.W j) := by
    unfold g
    simp only [div_eq_mul_inv]
    apply DifferentiableOn.mul_const
    apply DifferentiableOn.add
    · exact (show DifferentiableOn ℂ (fun x : Space 2 => x 0 ^ k) (A.W j) by fun_prop).mul (d j)
    cases j
    · exact differentiableOn_const _
    exact dr
  have ee (x) (hx : x ∈ A.W false ∩ A.W true) :
      g false x - g true x = (x 0 * x 1)⁻¹ := by
    simp only [g,if_true,if_false,Bool.false_eq_true,add_zero,← sub_div]
    rw [div_eq_iff nk]
    linear_combination eq x hx
  apply example_4_6_3.2
  refine ⟨g,dg,fun j k x hx => ?_⟩
  cases j <;> cases k
  · simp [edge]
  · exact ee x hx
  · exact (neg_sub _ _).symm.trans (congrArg Neg.neg (ee x ⟨hx.2,hx.1⟩))
  simp [edge]

theorem exercise_4_4_12 : ¬ Module.Finite ℂ (Dolbeault puncture_domain.1 0 1) := by
  choose a f d t using pole_form
  let Q := (coboundaries puncture_domain.1 1).mkQ
  let v : ℕ → H := fun j _ => Q (a j)
  have independent : LinearIndependent ℂ v := by
    apply linearIndependent_iff'.mpr
    intro s c e
    have zero : Q (∑ i ∈ s, c i • a i) = 0 := by
      simpa [v,map_sum,Finset.sum_apply] using congrFun e (⟨∅,rfl⟩ : Slot 2 0)
    have m : (∑ i ∈ s, c i • a i) ∈ coboundaries puncture_domain.1 1 :=
      (Submodule.Quotient.mk_eq_zero _).mp zero
    obtain ⟨u,l,b⟩ := m.2
    let g (j : Bool) (x) := ∑ i ∈ s, c i * f i j x
    apply no_relation (f := fun j z => g j z - u ∅ z)
    · intro j
      have s₁ : ContDiffOn ℝ ∞ (g j) (A.W j) :=
        ContDiffOn.sum fun i _ => contDiffOn_const.mul (d i j).1
      apply holomorphic_difference (A.op j) s₁ ((l.1 ∅).mono (A.sub j))
      intro r x hx
      have der (i) := ((d i j).1.contDiffAt ((A.op j).mem_nhds hx)).differentiableAt (by simp)
      have eq := b {r} (A.sub j hx)
      rw [db_single] at eq
      unfold g
      rw [bar_sum s (fun i y => c i * f i j y) (fun i _ => (differentiableAt_const (c i)).mul (der i)),eq]
      simp only [map_sum,map_smul,Submodule.subtype_apply,Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [bar_smul (der i),(d i j).2 r hx]
    intro x hx
    rw [sub_sub_sub_cancel_right]
    unfold g
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub]; exact congrArg (c i * ·) (t i hx)
  intro finite
  exact Module.Finite.not_linearIndependent_of_infinite v independent
abbrev PunctureInfiniteFirstCohomology := exercise_4_4_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

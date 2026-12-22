import Kinsey.TopologyOfSurfaces.Chapter09.Loops
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Set Function MulOpposite
noncomputable section

namespace Config

abbrev Labels := Fin 3
abbrev Relabel := Equiv.Perm Labels
def triples : Set (Labels → ℂ) := {x | Injective x}
abbrev Ordered := ↥triples

def initial : Ordered :=
  ⟨fun i => (i.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)⟩

instance : LocallyCompactSpace Ordered := by
  apply IsOpen.locallyCompactSpace
  let J := {p : Labels × Labels // p.1 ≠ p.2}
  have e : triples = ⋂ p : J, {x : Labels → ℂ | x p.val.1 ≠ x p.val.2} := by
    ext x
    change Injective x ↔ _
    exact ⟨fun h => mem_iInter.mpr fun p => h.ne p.property,
      fun h i j hij => Classical.byContradiction fun hn => (mem_iInter.mp h ⟨(i,j),hn⟩) hij⟩
  rw [e]
  exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply _) (continuous_apply _)

instance : MulAction Relabel Ordered where
  smul g x := ⟨x.val ∘ g.symm,(show Injective x.val from x.property).comp g.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul Relabel Ordered where
  continuous_const_smul g := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : Ordered => fun i => x.val (g.symm i))
    apply continuous_pi
    intro i
    exact (continuous_apply (A := fun _ : Labels => ℂ) (g.symm i)).comp
      (show Continuous (fun x : Ordered => x.val) from continuous_subtype_val)

instance : IsCancelSMul Relabel Ordered := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x e
  apply Equiv.ext
  intro i
  have h : x.val (g.symm (g i)) = x.val (g i) := congrFun (congrArg Subtype.val e) (g i)
  rw [g.symm_apply_apply] at h
  exact (show Injective x.val from x.property) h.symm

/-- A complex affine segment can be detoured around the finitely many
parameter values at which a pair of coordinates collides. -/
instance : PathConnectedSpace Ordered where
  nonempty := ⟨initial⟩
  joined x y := by
    let d (i) := y.val i - x.val i
    let line (z : ℂ) (i) := x.val i + z*d i
    let bad := {z | ¬ Injective (line z)}
    have small : bad.Countable := by
      apply (finite_range (fun p : Labels × Labels =>
        (x.val p.2 - x.val p.1)/(d p.1 - d p.2))).countable.mono
      intro z hz
      change ¬ ∀ ⦃i j⦄, line z i = line z j → i = j at hz
      push Not at hz
      obtain ⟨i,j,h,ne⟩ := hz
      unfold line at h
      have hn : d i - d j ≠ 0 := by
        intro he
        rw [sub_eq_zero.mp he] at h
        exact ne ((show Injective x.val from x.property) (add_right_cancel h))
      exact ⟨(i,j),(div_eq_iff hn).mpr (by dsimp; linear_combination -h)⟩
    have conn := small.isPathConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide))
    have a : line 0 = x.val := by funext; simp [line]
    have b : line 1 = y.val := by funext; simp [line,d]
    obtain ⟨p,hp⟩ := conn.joinedIn 0 (fun h => h (by rw [a]; exact x.property))
      1 (fun h => h (by rw [b]; exact y.property))
    exact ⟨{
      toFun := fun t => ⟨line (p t),Classical.byContradiction (hp t)⟩
      continuous_toFun := by unfold line; fun_prop
      source' := Subtype.ext ((congrArg line p.source).trans a)
      target' := Subtype.ext ((congrArg line p.target).trans b) }⟩

abbrev Unordered := Quotient (MulAction.orbitRel Relabel Ordered)
def forget : Ordered → Unordered := Quotient.mk _

end Config

open Config in
theorem theorem_9_14_nonabelian :
    T2Space Unordered ∧ ∃ p q : definition_9_13 (forget initial), p*q ≠ q*p := by
  have cov : IsQuotientCoveringMap forget Relabel :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let e : ↥(forget ⁻¹' {forget initial}) := ⟨initial,rfl⟩
  let a : Relabel := Equiv.swap 0 1
  let b : Relabel := Equiv.swap 1 2
  obtain ⟨p,hp⟩ := cov.fundamentalGroupToMulOpposite_surjective e (op a)
  obtain ⟨q,hq⟩ := cov.fundamentalGroupToMulOpposite_surjective e (op b)
  refine ⟨inferInstance,op p,op q,fun h => ?_⟩
  have he : q*p = p*q := congrArg unop h
  have h' := congrArg (cov.fundamentalGroupToMulOpposite e) he
  rw [map_mul,map_mul,hp,hq] at h'
  have ne : a*b ≠ b*a := by
    intro e
    exact (by decide : (1 : Fin 3) ≠ 2) (DFunLike.congr_fun e 0)
  exact ne (congrArg unop h')
abbrev NoncommutingLoopsOfUnorderedTriples := theorem_9_14_nonabelian

end
end Kinsey.TopologyOfSurfaces.Chapter09

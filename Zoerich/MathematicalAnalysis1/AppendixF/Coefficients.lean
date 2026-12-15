import Zoerich.MathematicalAnalysis1.AppendixF.Regularity
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Order.WellFounded

namespace Zoerich.MathematicalAnalysis1.AppendixF
noncomputable section
open Filter Topology Function

private def whole {n : ℕ} (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ h := False.elim (h (Subsingleton.elim _ _))
  cover j := ⟨0,j,rfl⟩

private lemma lowerOrder {n : ℕ} (hn : 0 < n) (c : OrderedFinpartition n)
    (ne : c ≠ whole hn) (i : Fin c.length) : c.partSize i < n := by
  refine lt_of_le_of_ne (c.partSize_le i) ?_
  intro full
  have onto : Surjective (c.emb i) := by
    exact ((Fintype.bijective_iff_injective_and_card (c.emb i)).mpr
      ⟨(c.emb_strictMono i).injective, by simpa using full⟩).surjective
  have same (j : Fin c.length) : j = i := by
    by_contra h
    obtain ⟨b,hb⟩ := onto (c.emb j ⟨0,c.partSize_pos j⟩)
    exact c.emb_ne_emb_of_ne h hb.symm
  have size (j : Fin c.length) : c.partSize j = n := (same j).symm ▸ full
  have len : c.length = 1 := by
    have h : Injective (fun _ : Fin c.length => (0:Fin 1)) :=
      fun j k _ => (same j).trans (same k).symm
    exact le_antisymm (by simpa using Fintype.card_le_of_injective _ h) (c.length_pos hn)
  apply ne
  rcases c with ⟨l,s,h,e,m,o,d,u⟩
  dsimp only at len size
  subst l
  obtain rfl : s = fun _ => n := funext size
  have he : e = fun _ => id := funext fun j => le_antisymm (m j).le_id (m j).id_le
  subst e
  rfl

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

-- The Taylor convention here is Dʲ, not Dʲ/j!. Zero out unknown orders *before*
-- composing. The surviving sum uses only derivatives already computed.
def truncatedGraph (a : X) (n : ℕ) (P : FormalMultilinearSeries ℝ X Y) :
    FormalMultilinearSeries ℝ X (X × Y) :=
  fun j => if j < n then (iteratedFDeriv ℝ j id a).prod (P j) else 0

def lowerTerms (a : X) {n : ℕ} (hn : 0 < n) (Q : FormalMultilinearSeries ℝ (X × Y) Z)
    (P : FormalMultilinearSeries ℝ X Y) :=
  ∑ c ∈ Finset.univ.erase (whole hn), Q.compAlongOrderedFinpartition (truncatedGraph a n P) c

theorem problem_f_5 [CompleteSpace Y] {a : X} {F : X × Y → Z} {f : X → Y}
    (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    {n : ℕ} (hn : 0 < n) (c : ContDiffAt ℝ n F (a,f a)) (v : Fin n → X) :
    let Q := ftaylorSeries ℝ F (a,f a)
    let P := ftaylorSeries ℝ f a
    P n v = -(vertical F (a,f a)).inverse
      (horizontal F (a,f a) (iteratedFDeriv ℝ n id a v) + lowerTerms a hn Q P v) := by
  classical
  intro Q P
  let g := fun x => (x,f x)
  let S := ftaylorSeries ℝ g a
  have d := p614_l05 b i hn c
  have dg : ContDiffAt ℝ n g a := contDiffAt_id.prodMk d
  have jets (j : ℕ) (hj : j ≤ n) :
      S j = (iteratedFDeriv ℝ j id a).prod (P j) :=
    iteratedFDeriv_prodMk contDiffAt_id d (by exact_mod_cast hj)
  have r : F ∘ g =ᶠ[𝓝 a] fun _ => 0 := b.roots
  have zero : Q.taylorComp S n = 0 := by
    have eq := (r.iteratedFDeriv ℝ n).eq_of_nhds
    rw [iteratedFDeriv_const_of_ne hn.ne'] at eq
    exact (iteratedFDeriv_comp (f := g) c dg (i := n) le_rfl).symm.trans eq
  have tail : (∑ p ∈ Finset.univ.erase (whole hn), Q.compAlongOrderedFinpartition S p)
      = lowerTerms a hn Q P := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have e : (fun j => S (p.partSize j)) =
        (fun j => truncatedGraph a n P (p.partSize j)) := by
      funext j
      have hj := lowerOrder hn p (Finset.mem_erase.mp hp).1 j
      rw [truncatedGraph, if_pos hj, jets _ hj.le]
    unfold FormalMultilinearSeries.compAlongOrderedFinpartition
    rw [e]
  have split : Q.compAlongOrderedFinpartition S (whole hn) + lowerTerms a hn Q P = 0 := by
    rw [← tail, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact zero
  have main : fderiv ℝ F (a,f a) (S n v) + lowerTerms a hn Q P v = 0 := by
    have one : Q.compAlongOrderedFinpartition S (whole hn) v =
        fderiv ℝ F (a,f a) (S n v) := by
      change iteratedFDeriv ℝ 1 F (a,f a) (fun _ => S n v) = _
      exact iteratedFDeriv_one_apply _
    rw [← one]
    exact DFunLike.congr_fun split v
  rw [jets n le_rfl, (splitDerivative (c.differentiableAt (by exact_mod_cast hn.ne'))).fderiv]
    at main
  change horizontal F (a,f a) (iteratedFDeriv ℝ n id a v) +
    vertical F (a,f a) (P n v) + lowerTerms a hn Q P v = 0 at main
  rw [← map_neg, eq_comm, i.inverse_apply_eq]
  rw [add_comm (horizontal F (a,f a) _), add_assoc] at main
  exact (eq_neg_of_add_eq_zero_left main).symm
abbrev ImplicitJetByUndeterminedCoefficients := @problem_f_5

theorem p614_l28 (n : ℕ) (u : Y) :
    (n.factorial : ℝ) • ((n.factorial : ℝ)⁻¹ • u) = u :=
  smul_inv_smul₀ (by positivity) u
abbrev RecoverRawJetFromTaylorCoefficient := @p614_l28

end
end Zoerich.MathematicalAnalysis1.AppendixF

import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Polynomials
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SymmetricInduction
open MvPolynomial
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
variable {k n : ℕ}

def build (m : ℕ) : Poly k →ₐ[ℂ] Poly m :=
  aeval (fun i : Fin k => esymm (Fin m) ℂ (i.val+1))

def drop : Poly (k+1) →ₐ[ℂ] Poly k := aeval (Fin.cases 0 X)

lemma dropCoeff (P : Poly (k+1)) : drop P = (finSuccEquiv ℂ k P).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [drop, aeval_C]
    change C a = Polynomial.eval 0 (finSuccEquiv ℂ k (algebraMap ℂ _ a))
    rw [AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.eval_C]
    rfl
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Polynomial.eval_mul]
    cases i using Fin.cases <;> simp [drop, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

lemma dropDegree (P : Poly (k+1)) : (drop P).totalDegree ≤ P.totalDegree := by
  by_cases h : drop P = 0
  · simp [h]
  rw [dropCoeff] at h ⊢
  exact totalDegree_coeff_finSuccEquiv_add_le P 0 h

lemma dropSymmetric {P : Poly (k+1)} (s : P.IsSymmetric) : (drop P).IsSymmetric := by
  intro e
  let lift : Equiv.Perm (Fin (k+1)) :=
    { toFun := Fin.cases 0 (fun i => (e i).succ)
      invFun := Fin.cases 0 (fun i => (e.symm i).succ)
      left_inv := by intro i; cases i using Fin.cases <;> simp
      right_inv := by intro i; cases i using Fin.cases <;> simp }
  have commute : (rename e).comp drop = drop.comp (rename lift) := by
    ext i
    cases i using Fin.cases <;> simp [lift, drop]
  exact (DFunLike.congr_fun commute P).trans (congrArg drop (s lift))

lemma dropElementary (j : ℕ) :
    drop (esymm (Fin (k+1)) ℂ (j+1)) = esymm (Fin k) ℂ (j+1) := by
  rw [drop, aeval_esymm_eq_multiset_esymm, Fin.univ_succ]
  have eq : (Finset.univ.val.map (X : Fin k → Poly k)).esymm (j+1) =
      esymm (Fin k) ℂ (j+1) := by
    rw [← aeval_esymm_eq_multiset_esymm (Fin k) ℂ, aeval_X_left]
    rfl
  rw [← eq]
  have addZero (S : Multiset (Poly k)) : (0 ::ₘ S).esymm (j+1) = S.esymm (j+1) := by
    simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map]
  convert addZero (Finset.univ.val.map (X : Fin k → Poly k)) using 2
  simp [Function.comp_def]

lemma divisible {P : Poly (k+1)} (s : P.IsSymmetric) (zero : drop P = 0) :
    (∏ i : Fin (k+1), X i) ∣ P := by
  have first : (X 0 : Poly (k+1)) ∣ P := by
    have dvd : finSuccEquiv ℂ k (X 0) ∣ finSuccEquiv ℂ k P := by
      rw [finSuccEquiv_X_zero, Polynomial.X_dvd_iff, ← dropCoeff, zero]
    simpa using map_dvd (finSuccEquiv ℂ k).symm dvd
  have every (i : Fin (k+1)) : X i ∣ P := by
    have d := map_dvd (rename (Equiv.swap 0 i)) first
    rwa [s, rename_X, Equiv.swap_apply_left] at d
  suffices ∀ (S : Finset (Fin (k+1))) (Q : Poly (k+1)),
      (∀ i ∈ S, X i ∣ Q) → (∏ i ∈ S, X i) ∣ Q from this _ P fun i _ => every i
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S fresh ih =>
    intro Q all
    obtain ⟨R, rfl⟩ := all i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert fresh]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    exact (X_dvd_mul_iff.mp (all j (Finset.mem_insert_of_mem hj))).resolve_left
      fun h => fresh ((X_dvd_X.mp h) ▸ hj)

lemma buildSymmetric (m : ℕ) (q : Poly k) : (build m q).IsSymmetric := by
  intro e
  have eq : (rename e).comp (build m : Poly k →ₐ[ℂ] Poly m) = build m := by
    ext i
    simp [build, rename_esymm]
  exact DFunLike.congr_fun eq q

lemma liftBuild (m : ℕ) (q : Poly k) :
    build m (rename Fin.castSucc q) = build m q := by
  have eq : (build m).comp (rename (R := ℂ) (Fin.castSucc : Fin k → Fin (k+1))) = build m := by
    ext i
    simp [build]
  exact DFunLike.congr_fun eq q

lemma specialize (q : Poly k) : drop (build (k+1) q) = build k q := by
  have eq : drop.comp (build (k+1) : Poly k →ₐ[ℂ] Poly (k+1)) = build k := by
    ext i
    simp [build, dropElementary]
  exact DFunLike.congr_fun eq q

lemma topFactor : esymm (Fin (k+1)) ℂ (k+1) = ∏ i : Fin (k+1), X i := by
  have all := Finset.powersetCard_self (Finset.univ : Finset (Fin (k+1)))
  rw [Finset.card_univ, Fintype.card_fin] at all
  rw [esymm, all, Finset.sum_singleton]

lemma elementaryDegree (m j : ℕ) : (esymm (Fin m) ℂ j).totalDegree ≤ j := by
  apply totalDegree_finsetSum_le
  intro S hS
  apply (totalDegree_finsetProd S X).trans
  simp [Finset.mem_powersetCard.mp hS |>.2]

lemma topDegree : (∏ i : Fin (k+1), (X i : Poly (k+1))).totalDegree = k+1 := by
  have aux (S : Finset (Fin (k+1))) :
      (∏ i ∈ S, (X i : Poly (k+1))).totalDegree = S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S h ih =>
      have nz : ∏ i ∈ S, (X i : Poly (k+1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
      rw [Finset.prod_insert h, totalDegree_mul_of_isDomain (X_ne_zero _) nz, totalDegree_X,
        ih, Finset.card_insert_of_notMem h, add_comm]
  simpa using aux Finset.univ

/-- The degree bound must survive lifting the same expression to a
larger set of variables. Keep it for every target size simultaneously. -/
lemma doubleInduction (k : ℕ) (P : Poly k) (s : P.IsSymmetric) :
    ∃ q : Poly k, build k q = P ∧ ∀ m, (build m q).totalDegree ≤ P.totalDegree := by
  induction k with
  | zero =>
    have constant : ∃ a : ℂ, P = C a := by
      clear s
      induction P using MvPolynomial.induction_on with
      | C a => exact ⟨a, rfl⟩
      | add p q hp hq =>
        obtain ⟨a, rfl⟩ := hp
        obtain ⟨b, rfl⟩ := hq
        exact ⟨a+b, (map_add C _ _).symm⟩
      | mul_X p i => exact Fin.elim0 i
    obtain ⟨a, rfl⟩ := constant
    exact ⟨C a, by simp [build], by simp [build]⟩
  | succ k smaller =>
    generalize degree : P.totalDegree = d
    induction d using Nat.strong_induction_on generalizing P with
    | h d lower =>
      obtain ⟨q, expression, size⟩ := smaller (drop P) (dropSymmetric s)
      let L := build (k+1) q
      have same : drop L = drop P := (specialize q).trans expression
      have bound (m) : (build m q).totalDegree ≤ d :=
        ((size m).trans (dropDegree P)).trans_eq degree
      have symm : (P - L).IsSymmetric := by
        intro e
        rw [map_sub, s e, show rename e L = L from buildSymmetric _ _ e]
      obtain ⟨Q, decompose⟩ := divisible symm (by rw [map_sub, same, sub_self])
      by_cases zero : Q = 0
      · rw [zero, mul_zero, sub_eq_zero] at decompose
        exact ⟨rename Fin.castSucc q, (liftBuild _ _).trans decompose.symm,
          fun m => by rw [liftBuild]; exact bound m⟩
      have nz : ∏ i : Fin (k+1), (X i : Poly (k+1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
      have small : k+1 + Q.totalDegree ≤ d := by
        have le := (totalDegree_sub P L).trans (max_le degree.le (bound (k+1)))
        rwa [decompose, totalDegree_mul_of_isDomain nz zero, topDegree] at le
      have invariant : Q.IsSymmetric := by
        intro e
        have eq := symm e
        rw [decompose, map_mul, ← topFactor, rename_esymm] at eq
        exact mul_left_cancel₀ (topFactor.symm ▸ nz) eq
      obtain ⟨u, recover, smallU⟩ := lower Q.totalDegree (by omega) Q invariant rfl
      refine ⟨rename Fin.castSucc q + X (Fin.last k) * u, ?_, ?_⟩
      · rw [map_add, liftBuild, map_mul, recover, show build (k+1) (X (Fin.last k)) =
          ∏ i : Fin (k+1), X i by rw [build, aeval_X]; exact topFactor, ← decompose]
        change L + (P - L) = P
        abel
      intro m
      rw [map_add, liftBuild, map_mul]
      apply (totalDegree_add _ _).trans
      refine max_le (bound m) ((totalDegree_mul _ _).trans ?_)
      have factor : (build m (X (Fin.last k))).totalDegree ≤ k+1 := by
        rw [build, aeval_X]
        exact elementaryDegree _ _
      exact (Nat.add_le_add factor (smallU m)).trans small

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SymmetricInduction
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

theorem exercise_6_2_2 {k : ℕ} {p : MvPolynomial (Fin k) ℂ} (s : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin k) ℂ,
      MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.val+1)) q = p := by
  obtain ⟨q, h, _⟩ := SymmetricInduction.doubleInduction k p s
  exact ⟨q, h⟩

abbrev SymmetricGenerationByDoubleInduction := @exercise_6_2_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

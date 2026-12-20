import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Series
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Polynomial
open scoped Topology
variable {n k : ℕ}

def definition_6_2_2 (U : Set (Space n)) (k : ℕ) (P : Space n → ℂ[X]) :=
  IsOpen U ∧ (0 : Space n) ∈ U ∧ (∀ z ∈ U, (P z).Monic ∧ (P z).natDegree = k) ∧
    P 0 = X^k ∧ ∀ i < k, DifferentiableOn ℂ (fun z => (P z).coeff i) U
abbrev WeierstrassPolynomial := @definition_6_2_2

def definition_6_2_2_germ (k : ℕ) (P : Polynomial (O (0 : Space n))) :=
  P.Monic ∧ P.natDegree = k ∧ P.map (atPoint 0) = X^k
abbrev DistinguishedGerm := @definition_6_2_2_germ

theorem p170_l03 {U : Set (Space 0)} {P : Space 0 → ℂ[X]}
    (h : definition_6_2_2 U k P) (z : Space 0) : P z = X^k := by
  rw [Subsingleton.elim z 0]; exact h.2.2.2.1
abbrev SingleVariableDistinguished := @p170_l03

theorem p170_l05 {U : Set (Space n)} {P : Space n → ℂ[X]}
    (h : definition_6_2_2 U 0 P) : EqOn P 1 U := by
  intro z hz
  obtain ⟨m,k⟩ := h.2.2.1 z hz
  rw [eq_C_of_natDegree_eq_zero k,← k,coeff_natDegree,m.leadingCoeff,C_1]
  rfl
abbrev DistinguishedConstant := @p170_l05

theorem exercise_6_2_6 {P Q : ℂ[X]} (m : P.Monic) (l : Q.Monic)
    (h : P.roots = Q.roots) : P = Q := by
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic m).trans
    (by rw [h,← (IsAlgClosed.splits _).eq_prod_roots_of_monic l])
abbrev RootMultisetDeterminesMonic := @exercise_6_2_6

theorem p171_l40 {P : ℂ[X]} (m : P.Monic) {i : ℕ} (h : i ≤ P.natDegree) :
    P.coeff i = (-1)^(P.natDegree-i) * P.roots.esymm (P.natDegree-i) := by
  rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) h,m.leadingCoeff,one_mul]
abbrev CoefficientsFromUnorderedRoots := @p171_l40

def p173_l09 (f : Space k → ℂ) :=
  ∀ (σ : Equiv.Perm (Fin k)) z, f (z ∘ σ) = f z
abbrev SymmetricFunction := @p173_l09

abbrev p173_l10 (a : Space k) := (Finset.univ.val.map a).esymm
abbrev ElementarySymmetricValues := @p173_l10

theorem p173_l19 (a : Space k) (i : ℕ) :
    p173_l10 a i = ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard i, ∏ j ∈ S, a j := by
  rw [p173_l10,← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) ℂ i a]
  simp [MvPolynomial.esymm]
abbrev SumOfSquarefreeProducts := @p173_l19

theorem p173_l25 (x y : ℂ) : x*y = ((x+y)^2 - (x^2+y^2))/2 := by ring
abbrev NewtonPair := p173_l25

open MvPolynomial in
theorem exercise_6_2_1 (k : ℕ) (j : ℕ) (hj : j ≤ k) :
    esymm (Fin k) ℂ j ∈ Algebra.adjoin ℂ
      (range fun i : Fin k => psum (Fin k) ℂ (i.val+1)) := by
  let A := Algebra.adjoin ℂ (range fun i : Fin k => psum (Fin k) ℂ (i.val+1))
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases z : j = 0
    · rw [z,MvPolynomial.esymm_zero]; exact A.one_mem
    have m : (j : MvPolynomial (Fin k) ℂ) * esymm (Fin k) ℂ j ∈ A := by
      rw [MvPolynomial.mul_esymm_eq_sum]
      refine A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (A.sum_mem ?_)
      intro a ha
      obtain ⟨e,l⟩ := Finset.mem_filter.mp ha
      have s : a.1+a.2 = j := Finset.mem_antidiagonal.mp e
      refine A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
        (ih _ l (by omega))) (Algebra.subset_adjoin ?_)
      refine ⟨⟨a.2-1,by omega⟩,?_⟩
      simp [Nat.sub_add_cancel (by omega : 1 ≤ a.2)]
    have u := A.mul_mem (A.algebraMap_mem ((j:ℂ)⁻¹)) m
    rw [← map_natCast (algebraMap ℂ (MvPolynomial (Fin k) ℂ)),← mul_assoc,← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast z),map_one,one_mul] at u
    exact u
abbrev ElementaryGeneratedByPowerSums := exercise_6_2_1

theorem exercise_6_2_2_alternative {p : MvPolynomial (Fin k) ℂ} (s : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin k) ℂ,
      MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.val+1)) q = p := by
  obtain ⟨q,h⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℂ k).2 ⟨p,s⟩
  exact ⟨q,by rw [← MvPolynomial.esymmAlgHom_apply,h]⟩
abbrev SymmetricGenerationByLeadingTerms := @exercise_6_2_2_alternative

theorem example_6_2_4 (z : ℂ) :
    ∃ a : ℂ, (∀ w, w^2-z = 0 ↔ w = a ∨ w = -a) ∧
      (a = -a ↔ z = 0) ∧ a+(-a) = 0 ∧ a*(-a) = -z ∧
      ∀ w, w^2-z = (w-a)*(w-(-a)) := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  refine ⟨a,fun w => by rw [sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg],
    ?_,add_neg_cancel _,by ring,fun w => by ring⟩
  constructor
  · intro h
    have q : a = 0 := by linear_combination h / 2
    simp [q]
  · intro h
    simp [eq_zero_of_pow_eq_zero h]
abbrev QuadraticTwoSheets := example_6_2_4

theorem p173_l03 (z w : ℂ) :
    -(z^2-w) = w-z^2 ∧ (w-z^2 = 0 ↔ w = z^2) ∧
      Function.Injective (fun t : ℂ => (t^2,t)) :=
  ⟨by ring,sub_eq_zero,fun _ _ e => congrArg Prod.snd e⟩
abbrev LinearAfterInterchange := p173_l03

theorem p174_l16 (x y w ε : ℂ) :
    x*w + (y+ε*w)*w = x*w + y*w + ε*w^2 ∧
    (0:ℂ)*w + (0+ε*w)*w = ε*w^2 := by constructor <;> ring
abbrev ShearProducesQuadratic := p174_l16

theorem p174_l36 {ε : ℂ} (e : ε ≠ 0) :
    analyticOrderAt (fun z : ℂ => (0:ℂ)^2+z^3) 0 = 3 ∧
    analyticOrderAt (fun z : ℂ => (ε*z)^2+z^3) 0 = 2 := by
  constructor
  · change _ = ((3 : ℕ) : ℕ∞)
    exact (show AnalyticAt ℂ (fun z : ℂ => (0:ℂ)^2+z^3) 0 by fun_prop).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => 1,analyticAt_const,one_ne_zero,Eventually.of_forall fun z => by simp⟩
  · change _ = ((2 : ℕ) : ℕ∞)
    exact (show AnalyticAt ℂ (fun z : ℂ => (ε*z)^2+z^3) 0 by fun_prop).analyticOrderAt_eq_natCast.mpr
      ⟨fun z => ε^2+z,by fun_prop,by simp [e],Eventually.of_forall fun z => by
        simp only [smul_eq_mul]; ring⟩
abbrev OrderDropsAfterTilting := @p174_l36

theorem p174_l41 {u c w : ℂ} (h : u ≠ 0) :
    u*(w+c) = 0 ↔ w = -c := by simp [h,eq_neg_iff_add_eq_zero]
abbrev LinearFactorGraph := @p174_l41

abbrev p175_l05 := @AnalyticAt.exists_eventuallyEq_sum_add_pow_mul
abbrev OneVariableTaylorDivision := @p175_l05

theorem p176_l03 (z w : ℂ) :
    Complex.exp z + z^4*Complex.exp w + z*w^2*Complex.exp w + z*w =
      z*Complex.exp w*(w^2+z^3) + (z*w+Complex.exp z) ∧
      (0:ℂ) ≠ 1 ∧ Complex.exp 0 ≠ 0 :=
  ⟨by ring,zero_ne_one,Complex.exp_ne_zero _⟩
abbrev NonmonicRemainder := p176_l03

theorem p176_l30 (p q : ℂ[X]) (h : q ≠ 0) :
    p = q * (p / q) + p % q ∧ (p % q).degree < q.degree :=
  ⟨(EuclideanDomain.div_add_mod p q).symm,Polynomial.degree_mod_lt p h⟩
abbrev PolynomialFieldDivision := p176_l30

theorem p176_l34 {R : Type*} [CommRing R] [Nontrivial R] (p q : R[X]) (h : q.Monic) :
    p = q * (p /ₘ q) + p %ₘ q ∧ (p %ₘ q).degree < q.degree :=
  ⟨by rw [add_comm,modByMonic_add_div],degree_modByMonic_lt _ h⟩
abbrev MonicPolynomialDivision := @p176_l34

abbrev remark_6_2_6_preparation := @PowerSeries.exists_isWeierstrassFactorization
abbrev FormalPreparation := @remark_6_2_6_preparation
abbrev remark_6_2_6_division := @PowerSeries.exists_isWeierstrassDivision
abbrev FormalDivision := @remark_6_2_6_division

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

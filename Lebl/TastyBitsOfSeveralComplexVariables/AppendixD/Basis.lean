import Lebl.TastyBitsOfSeveralComplexVariables.AppendixD.Ideals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Data.Nat.Find

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
open Polynomial Set

variable {R : Type*} [CommRing R]

def initial (v : ℕ → R) (k : ℕ) : Ideal R :=
  Ideal.span (range fun i : Fin k => v i.val)

private lemma initial_mono (v : ℕ → R) : Monotone (initial v) := by
  intro i j hij
  apply Ideal.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.val, a.isLt.trans_le hij⟩, rfl⟩

private lemma mem_initial (v : ℕ → R) {i j : ℕ} (h : i < j) :
    v i ∈ initial v j :=
  Ideal.subset_span ⟨⟨i, h⟩, rfl⟩

-- The first zero marks termination. Padding lets us use the chain condition on ℕ.
def step (I J : Ideal R[X]) (p : R[X]) : Prop :=
  p ∈ I ∧ ((I ≤ J ∧ p = 0) ∨
    (p ∉ J ∧ ∀ q ∈ I, q ∉ J → p.natDegree ≤ q.natDegree))

def Greedy (I : Ideal R[X]) (f : ℕ → R[X]) : Prop :=
  ∀ n, step I (initial f n) (f n)

private lemma next_exists (I J : Ideal R[X]) : ∃ p, step I J p := by
  classical
  by_cases h : I ≤ J
  · exact ⟨0, I.zero_mem, Or.inl ⟨h, rfl⟩⟩
  have ex : ∃ n : ℕ, ∃ p ∈ I, p ∉ J ∧ p.natDegree = n := by
    obtain ⟨p, hp, out⟩ := Set.not_subset.mp (show ¬ (I : Set R[X]) ⊆ J from h)
    exact ⟨_, p, hp, out, rfl⟩
  obtain ⟨p, hp, out, e⟩ := Nat.find_spec ex
  refine ⟨p, hp, Or.inr ⟨out, fun q hq hq' => ?_⟩⟩
  rw [e]
  exact Nat.find_min' ex ⟨q, hq, hq', rfl⟩

private def selectTerms (I : Ideal R[X]) (n : ℕ) : R[X] :=
  (next_exists I (Ideal.span (range fun i : Fin n => selectTerms I i.val))).choose
termination_by n
decreasing_by exact i.isLt

variable [nt : Nontrivial R]
include nt

theorem p227_l26 (I : Ideal R[X]) : ∃ f : ℕ → R[X], Greedy I f := by
  refine ⟨selectTerms I, fun n => ?_⟩
  have e : selectTerms I n = (next_exists I (initial (selectTerms I) n)).choose := by
    rw [selectTerms] <;> rfl
  rw [e]
  exact (next_exists I _).choose_spec
abbrev GreedyPolynomialSequence := @p227_l26

variable {I : Ideal R[X]} {f : ℕ → R[X]}

private lemma initial_le (h : Greedy I f) (n : ℕ) : initial f n ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (h i.val).1

theorem p227_l30 (h : Greedy I f) {j : ℕ} (out : f j ∉ initial f j) :
    ∀ i ≤ j, f i ≠ 0 ∧ (f i).natDegree ≤ (f j).natDegree := by
  intro i hij
  have o : f j ∉ initial f i := fun m => out (initial_mono f hij m)
  rcases (h i).2 with halt | pick
  · exact (o (halt.1 (h j).1)).elim
  exact ⟨fun z => pick.1 (z.symm ▸ (initial f i).zero_mem), pick.2 _ (h j).1 o⟩
abbrev NondecreasingChosenDegrees := @p227_l30

theorem p227_l31 [IsNoetherianRing R] (v : ℕ → R) :
    ∃ k, ∀ m, initial v m ≤ initial v k := by
  let c : ℕ →o Ideal R := ⟨initial v, initial_mono v⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian R R from inferInstance) c
  refine ⟨k, fun m => ?_⟩
  rcases le_total m k with l | l
  · exact c.monotone l
  · exact (hk m l).ge
abbrev CoefficientIdealsStabilize := @p227_l31

theorem p227_l34 (v : ℕ → R) {k : ℕ} (h : ∀ m, initial v m ≤ initial v k) :
    ∃ a : Fin k → R, ∑ i, a i * v i.val = v k :=
  (p227_l17 (fun i : Fin k => v i.val) (v k)).mp
    (h (k + 1) (mem_initial v (Nat.lt_succ_self k)))
abbrev NextCoefficientCombination := @p227_l34

def aligned {k : ℕ} (v : Fin k → R[X]) (a : Fin k → R) (d : ℕ) : R[X] :=
  ∑ i, C (a i) * (X ^ (d - (v i).natDegree) * v i)

theorem p227_l35 {k d : ℕ} (v : Fin k → R[X]) (a : Fin k → R)
    (bound : ∀ i, (v i).natDegree ≤ d) :
    (aligned v a d).natDegree ≤ d ∧
    (aligned v a d).coeff d = ∑ i, a i * (v i).leadingCoeff ∧
    aligned v a d ∈ Ideal.span (range v) := by
  unfold aligned
  refine ⟨?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, Nat.sub_add_cancel (bound i)] <;> exact le_rfl
  · rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self (bound i)] <;> rfl
  · apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_range_self))
abbrev AlignGeneratorDegrees := @p227_l35

theorem p227_l38 {k : ℕ} (v : Fin k → R[X]) (a : Fin k → R) {p : R[X]}
    (nz : p ≠ 0) (bound : ∀ i, (v i).natDegree ≤ p.natDegree)
    (e : ∑ i, a i * (v i).leadingCoeff = p.leadingCoeff) :
    let g := aligned v a p.natDegree
    g.degree = p.degree ∧ g.leadingCoeff = p.leadingCoeff ∧ g ∈ Ideal.span (range v) := by
  let g := aligned v a p.natDegree
  obtain ⟨b, c, m⟩ := p227_l35 v a bound
  have top : g.coeff p.natDegree = p.leadingCoeff := c.trans e
  have deg : g.degree = ↑p.natDegree := degree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_degree_le.mp b) (top.trans_ne (leadingCoeff_ne_zero.mpr nz))
  refine ⟨deg.trans (degree_eq_natDegree nz).symm, ?_, m⟩
  change g.coeff g.natDegree = p.leadingCoeff
  rw [natDegree_eq_of_degree_eq_some deg, top]
abbrev MatchLeadingTermInIdeal := @p227_l38

theorem p228_l03 (J : Ideal R[X]) {p g : R[X]} (out : p ∉ J) (m : g ∈ J)
    (d : g.degree = p.degree) (c : g.leadingCoeff = p.leadingCoeff) :
    g - p ∉ J ∧ (g - p).degree < p.degree := by
  have nz : p ≠ 0 := fun z => out (z.symm ▸ J.zero_mem)
  have gn : g ≠ 0 := leadingCoeff_ne_zero.mp (c.trans_ne (leadingCoeff_ne_zero.mpr nz))
  refine ⟨fun h => out (by simpa using J.sub_mem m h), ?_⟩
  exact (degree_sub_lt d gn c).trans_eq d
abbrev CancellationOutsideEarlierSpan := @p228_l03

theorem p228_l05 (h : Greedy I f) {k : ℕ}
    (stable : ∀ m, initial (fun i => (f i).leadingCoeff) m ≤
      initial (fun i => (f i).leadingCoeff) k) :
    initial f k = I ∧ f k = 0 := by
  rcases (h k).2 with halt | pick
  · exact ⟨le_antisymm (initial_le h k) halt.1, halt.2⟩
  let v := fun i : Fin k => f i.val
  obtain ⟨a, ha⟩ := p227_l34 _ stable
  have b := p227_l30 h pick.1
  obtain ⟨d, c, m⟩ := p227_l38 v a (b k le_rfl).1 (fun i => (b _ i.isLt.le).2) ha
  let g := aligned v a (f k).natDegree
  have gm : g ∈ initial f k := m
  obtain ⟨out, smaller⟩ := p228_l03 _ pick.1 gm d c
  have nz : g - f k ≠ 0 := fun z => out (z.symm ▸ (initial f k).zero_mem)
  exact ((natDegree_lt_natDegree nz smaller).not_ge
    (pick.2 _ (I.sub_mem (initial_le h k gm) (h k).1) out)).elim
abbrev StablePrefixGenerates := @p228_l05

theorem theorem_D_4 [IsNoetherianRing R] : IsNoetherianRing R[X] := by
  apply (p227_l14 (R := R[X])).mpr
  intro J
  obtain ⟨v, hv⟩ := p227_l26 J
  obtain ⟨k, hk⟩ := p227_l31 fun i => (v i).leadingCoeff
  exact (p227_l11 J).mpr ⟨k, fun i => v i.val, (p228_l05 hv hk).1⟩
abbrev HilbertBasisTheorem := @theorem_D_4

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD

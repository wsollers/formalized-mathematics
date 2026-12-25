import Tao.Analysis2.Chapter04.RealAnalytic

/-! Definition 4.2.4 and Proposition 4.2.6 (PDF 82–83), Exercise 4.2.3 (PDF 85). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter10
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

def definition_4_2_4_derivative (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  (fun u : ℝ → ℝ => derivWithin u E)^[k] f

abbrev DerivativeOn := definition_4_2_4_derivative

def definition_4_2_4 (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  ∀ j < k, ∀ x ∈ E, DifferentiableHere E (DerivativeOn E f j) x

abbrev DifferentiableTimes := definition_4_2_4

def definition_4_2_4_smooth (E : Set ℝ) (f : ℝ → ℝ) := ∀ k, DifferentiableTimes E f k

abbrev SmoothOn := definition_4_2_4_smooth

theorem p082_l34 (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :
    DerivativeOn E f 0 = f ∧ DifferentiableTimes E f 0 ∧
    DerivativeOn E f (k+1) = derivWithin (DerivativeOn E f k) E ∧
    (DifferentiableTimes E f (k+1) ↔
      (∀ x ∈ E, DifferentiableHere E f x) ∧ DifferentiableTimes E (derivWithin f E) k) := by
  refine ⟨rfl,fun _ h => by omega,Function.iterate_succ_apply' _ k _,?_⟩
  constructor
  · exact fun h => ⟨h 0 (by omega),fun j hj => h (j+1) (by omega)⟩
  · rintro ⟨h,h'⟩ (_|j) hj
    · exact h
    · exact h' j (by omega)

abbrev RecursiveDerivativeRules := p082_l34

theorem Expansion.restrict (h : Expansion E f a r c) :
    Expansion (centered a r) f a r c := ⟨h.1,Subset.rfl,h.2.2⟩

theorem Expansion.hasSlope (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    HasSlope E f x (PowerSeriesSum a (derivativeCoefficients c) x) := by
  have hc := openCluster hx
  have hE : Tao.Analysis1.Chapter09.Cluster E x := by
    intro ε hε
    obtain ⟨_,y,⟨hy,hn⟩,he⟩ := hc ε hε
    exact ⟨hε,y,⟨h.2.1 hy,hn⟩,he⟩
  exact exercise_10_1_1 (wholeD.mpr (h.derivative hx)) (subset_univ _) (h.2.1 hx) hE

theorem Expansion.derive (h : Expansion E f a r c) :
    Expansion E (derivWithin f E) a r (derivativeCoefficients c) := by
  apply expansionOfSums h.1 h.2.1
  intro x hx
  have hh : Absolute (terms a (derivativeCoefficients c) x) := by
    have habs := derivativeSeriesAbsolute a (abs_nonneg _) (h.inside hx)
    unfold Chapter03.AbsolutelyConvergentNumericalSeries at habs
    change Chapter03.NumericalSeriesConverges (fun n => |terms a (derivativeCoefficients c) x n|)
    simpa [terms,PowerTerm,definition_4_1_1,abs_mul,abs_pow] using habs
  have hd : derivWithin f E x = PowerSeriesSum a (derivativeCoefficients c) x := by
    have hm : E ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) h.2.1
    rw [derivWithin_of_mem_nhds hm]
    exact (h.derivative hx).deriv
  have ht := (proposition_7_2_9 hh).choose
  rw [hd]
  exact orderedPowerSeriesSum ht

theorem Expansion.iterate (h : Expansion E f a r c) (k : ℕ) :
    Expansion E (DerivativeOn E f k) a r (derivativeCoefficients^[k] c) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [(p082_l34 _ _ k).2.2.1,Function.iterate_succ_apply']
    exact ih.derive

theorem iteratedCoefficients (c : ℕ → ℝ) (k n : ℕ) :
    derivativeCoefficients^[k] c n = c (n+k) * ∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih,derivativeCoefficients,Finset.prod_range_succ]
    rw [Nat.add_assoc n k 1]
    ring

theorem risingProduct (n k : ℕ) :
    (∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ)) =
      ((n+k).factorial:ℝ)/(n.factorial:ℝ) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,← Nat.add_assoc,Nat.factorial_succ]
    push_cast
    ring

def derivedCoefficient (c : ℕ → ℝ) (k n : ℕ) :=
  c (n+k) * (((n+k).factorial:ℝ)/(n.factorial:ℝ))

theorem derivativeCoefficientFormula (c : ℕ → ℝ) (k : ℕ) :
    derivativeCoefficients^[k] c = derivedCoefficient c k :=
  funext fun n => by rw [iteratedCoefficients,risingProduct,derivedCoefficient]

theorem proposition_4_2_6 (h : Expansion E f a r c) (k : ℕ) :
    DifferentiableTimes (centered a r) f k ∧
    Expansion (centered a r) (DerivativeOn (centered a r) f k) a r
      (fun n => c (n+k) * ∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ)) ∧
    Expansion (centered a r) (DerivativeOn (centered a r) f k) a r (derivedCoefficient c k) := by
  have hh := h.restrict.iterate k
  refine ⟨fun j _ _ hx => ⟨_,(h.restrict.iterate j).hasSlope hx⟩,?_,?_⟩
  · rwa [← funext (iteratedCoefficients c k)]
  · rwa [← derivativeCoefficientFormula c k]

abbrev DifferentiatedExpansion := @proposition_4_2_6
abbrev exercise_4_2_3 := @proposition_4_2_6
abbrev VerifyDifferentiatedExpansion := @exercise_4_2_3

theorem corollary_4_2_7 (h : RealAnalyticOn E f) :
    SmoothOn E f ∧ ∀ k, RealAnalyticOn E (DerivativeOn E f k) := by
  constructor
  · intro k j _ x hx
    obtain ⟨r,c,he⟩ := h.2 x hx
    exact ⟨_,(he.iterate j).hasSlope (memCentered.mpr (by simpa using he.1))⟩
  · refine fun k => ⟨h.1,fun x hx => ?_⟩
    obtain ⟨r,c,he⟩ := h.2 x hx
    exact ⟨r,_,he.iterate k⟩

abbrev AnalyticFunctionsSmoothWithAnalyticDerivatives := @corollary_4_2_7

end

end Tao.Analysis2.Chapter04

import Tao.Analysis2.Chapter04.TaylorCoefficients
import Tao.Analysis2.Chapter03.IntervalPolynomials
import Tao.Analysis1.Chapter07.Products

/-! Exercises 4.2.5–6 (PDF 85). Translate monomials by the binomial formula
before identifying their Taylor coefficients. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set Filter Topology Tao.Analysis1.Chapter07

variable {a b r x : ℝ} {E : Set ℝ} {c d : ℕ → ℝ} {f g : ℝ → ℝ}

def translated (a b : ℝ) (n m : ℕ) :=
  (n.factorial:ℝ) / ((m.factorial:ℝ) * ((n-m).factorial:ℝ)) * (b-a)^(n-m)

theorem exercise_4_2_5 (a b x : ℝ) (n : ℕ) :
    (x-a)^n = ∑ m ∈ Finset.range (n+1), translated a b n m * (x-b)^m := by
  rw [show x-a = x-b+(b-a) by ring,exercise_7_1_4]
  exact Finset.sum_congr rfl fun m _ => by unfold translated; ring

abbrev TranslatePowerAtNewCenter := exercise_4_2_5

def truncated (n : ℕ) (c : ℕ → ℝ) (m : ℕ) := if m ≤ n then c m else 0

theorem finiteExpansion (hr : 0 < r) (hs : centered b r ⊆ E) (n : ℕ)
    (h : ∀ x ∈ centered b r, f x = ∑ m ∈ Finset.range (n+1), c m * (x-b)^m) :
    Expansion E f b r (truncated n c) := by
  refine expansionOfSums hr hs fun x hx => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  rw [h x hx,Prefix,definition_7_2_2_prefix]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono hk)
    (f := terms b (truncated n c) x) ?_)
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp [terms,PowerTerm,definition_4_1_1,truncated,Nat.le_of_lt_succ (Finset.mem_range.mp hm)]
  · intro m _ hm
    rw [Finset.mem_range] at hm
    simp [terms,PowerTerm,definition_4_1_1,truncated,show ¬ m ≤ n by omega]

theorem translatedExpansion (a b : ℝ) (n : ℕ) (hr : 0 < r) :
    Expansion univ (fun x => (x-a)^n) b r (truncated n (translated a b n)) :=
  finiteExpansion hr (subset_univ _) n (fun x _ => exercise_4_2_5 a b x n)

theorem Expansion.add (hf : Expansion E f b r c) (hg : Expansion E g b r d) :
    Expansion E (fun x => f x+g x) b r (fun i => c i+d i) := by
  apply expansionOfSums hf.1 hf.2.1
  intro x hx
  have he : terms b (fun i => c i + d i) x = fun i => terms b c x i + terms b d x i :=
    funext fun i => add_mul _ _ _
  rw [he]
  exact proposition_7_2_14_a (hf.2.2.2 x hx) (hg.2.2.2 x hx)

theorem Expansion.scale (hf : Expansion E f b r c) (u : ℝ) :
    Expansion E (fun x => u*f x) b r (fun i => u*c i) := by
  apply expansionOfSums hf.1 hf.2.1
  intro x hx
  have he : terms b (fun i => u*c i) x = fun i => u*terms b c x i :=
    funext fun i => mul_assoc _ _ _
  rw [he]
  exact proposition_7_2_14_b (hf.2.2.2 x hx) _

theorem exercise_4_2_6 (hp : PolynomialOn univ f) : RealAnalyticOn univ f := by
  obtain ⟨n,c,hc⟩ := hp
  refine ⟨isOpen_univ,fun b _ => ?_⟩
  let F (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, c i * x^i
  have h (k : ℕ) : ∃ d, Expansion univ (F k) b 1 d := by
    induction k with
    | zero =>
      refine ⟨truncated 0 (fun _ => 0),finiteExpansion zero_lt_one (subset_univ _) 0 ?_⟩
      intro x _
      simp [F]
    | succ k ih =>
      obtain ⟨d,hd⟩ := ih
      have ht := hd.add ((translatedExpansion 0 b k zero_lt_one).scale (c k))
      have he : F (k+1) = fun x => F k x + c k * (x-0)^k := by
        funext x
        simp [F,Finset.sum_range_succ]
      rw [he]
      exact ⟨_,ht⟩
  have he : f = F (n+1) := funext fun x => hc (mem_univ x)
  rw [he]
  exact ⟨1,h (n+1)⟩

abbrev EveryPolynomialRealAnalytic := @exercise_4_2_6

theorem exercise_4_2_5_taylor (a b : ℝ) (n : ℕ) :
    TaylorCoefficients univ (fun x => (x-a)^n) b = truncated n (translated a b n) ∧
    ∀ m ≤ n, translated a b n m =
      DerivativeOn univ (monomial a 1 n) m b / (m.factorial:ℝ) := by
  refine ⟨(translatedExpansion a b n zero_lt_one).taylor,fun m hm => ?_⟩
  rw [exercise_4_2_1 a 1 n m hm]
  unfold monomial translated
  ring

abbrev BinomialCoefficientsAgreeWithTaylor := exercise_4_2_5_taylor

end

end Tao.Analysis2.Chapter04

import Tao.Analysis1.Chapter07.Ordered
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Finset Filter
open scoped Topology
variable {a b : Stream} {x y : ℝ}

-- 183:45-49 Absolute convergence tests the ordered sum of magnitudes.
def definition_7_2_8 (a : Stream) := SeriesConverges (fun i => |a i|)
abbrev Absolute := definition_7_2_8

-- 183:50-51 In this book conditional convergence alone means ordinary ordered convergence.
abbrev p183_l50 := SeriesConverges
abbrev Conditional := p183_l50

-- 184:23-34 Only conditional explicitly excludes absolute convergence.
def remark_7_2_11 (a : Stream) := Conditional a ∧ ¬Absolute a
abbrev OnlyConditional := remark_7_2_11

-- 186:50-52 Apply the finite triangle inequality to every inclusive tail.
theorem exercise_7_2_4_hint (a : Stream) (p q : ℕ) :
    |window a p q| ≤ |window (fun i => |a i|) p q| :=
  (abs_sum_le_sum_abs _ _).trans (le_abs_self _)
abbrev AbsoluteTailControl := exercise_7_2_4_hint

-- 186:49-52 Small absolute tails give small signed tails; pass the finite triangle bound to the limit.
theorem exercise_7_2_4 (h : SumsTo (fun i => |a i|) y) : ∃ x, SumsTo a x ∧ |x| ≤ y := by
  have c : SeriesConverges a := by
    apply (SmallTailCriterion a).mpr
    intro ε he
    obtain ⟨N,H⟩ := (SmallTailCriterion (fun i => |a i|)).mp ⟨_,h⟩ ε he
    exact ⟨N,fun p hp q hq => (AbsoluteTailControl a p q).trans (H p hp q hq)⟩
  obtain ⟨x,hx⟩ := c
  exact ⟨x,hx,le_of_tendsto_of_tendsto' hx.abs h fun n => abs_sum_le_sum_abs _ _⟩
abbrev AbsoluteLimitBound := @exercise_7_2_4

-- 184:4-19 Absolute convergence implies convergence and bounds the absolute value of the sum.
theorem proposition_7_2_9 (h : Absolute a) :
    ∃ k : Conditional a, |SeriesValue a k| ≤ SeriesValue (fun i => |a i|) h := by
  obtain ⟨x,hx,b⟩ := exercise_7_2_4 (a := a) (valueSums h)
  refine ⟨⟨x,hx⟩,?_⟩
  rwa [remark_7_2_3 (valueSums (a := a) ⟨x,hx⟩) hx]
abbrev AbsoluteSeriesTriangle := @proposition_7_2_9

-- 185:26-44 Add two convergent series in the same order.
theorem proposition_7_2_14_a (h : SumsTo a x) (k : SumsTo b y) :
    SumsTo (fun n => a n+b n) (x+y) :=
  (theorem_6_1_19_a h k).congr fun _ => sum_add_distrib.symm
abbrev AddOrderedSums := @proposition_7_2_14_a

-- 185:45-57 Multiply every summand by a real scalar, including zero.
theorem proposition_7_2_14_b (h : SumsTo a x) (c : ℝ) :
    SumsTo (fun n => c*a n) (c*x) :=
  (theorem_6_1_19_c h c).congr fun _ => mul_sum ..
abbrev ScaleOrderedSum := @proposition_7_2_14_b

theorem subSums (h : SumsTo a x) (k : SumsTo b y) : SumsTo (fun i => a i-b i) (x-y) :=
  (theorem_6_1_19_d h k).congr fun n => (sum_sub_distrib (s := range n) (f := a) (g := b)).symm

-- 186:53-53 Split each prefix after k terms and use the limit laws in both directions.
theorem exercise_7_2_5_hint (a : Stream) (k : ℕ) (L : ℝ) :
    SumsTo a L ↔ SumsTo (fun i => a (k+i)) (L - Prefix a k) := by
  rw [SumsTo,definition_7_2_2,ShiftLimit _ _ k]
  have decomp (n : ℕ) : Prefix a (n+k) = Prefix a k + Prefix (fun i => a (k+i)) n := by
    rw [add_comm n k]; exact sum_range_add a k n
  constructor
  · intro h
    exact (h.sub_const (Prefix a k)).congr fun n => by simp [decomp]
  · intro h
    have t := h.const_add (Prefix a k)
    rw [show Prefix a k + (L - Prefix a k) = L by ring] at t
    exact t.congr fun n => (decomp n).symm
abbrev DropPrefixLimit := exercise_7_2_5_hint

-- 186:4-21 For k nonnegative, convergence on either side yields the common prefix-plus-tail decomposition.
theorem proposition_7_2_14_c (a : Stream) (k : ℕ)
    (h : SeriesConverges a ∨ SeriesConverges (fun i => a (k+i))) :
    ∃ L, SumsTo a (Prefix a k + L) ∧ SumsTo (fun i => a (k+i)) L := by
  rcases h with ⟨x,hx⟩|⟨y,hy⟩
  · refine ⟨x - Prefix a k,?_,(DropPrefixLimit a k x).mp hx⟩
    rwa [show Prefix a k + (x - Prefix a k) = x by ring]
  · exact ⟨y,(DropPrefixLimit a k _).mpr (by simpa using hy),hy⟩
abbrev PrefixPlusTail := proposition_7_2_14_c

-- 186:4-21 The first k offsets are exactly the labels from m through m+k−1, including the empty case.
theorem proposition_7_2_14_c_labels (m k : ℤ) (hk : 0 ≤ k) (a : ℤ → ℝ) (L : ℝ) :
    SumsTo (fun i => a (m+i)) L ↔
    SumsTo (fun i => a (m+k+i)) (L - IntervalTotal m (m+k-1) a) := by
  have e : (fun i : ℕ => a (m+((k.toNat+i:ℕ):ℤ))) = (fun i : ℕ => a (m+k+i)) :=
    funext fun i => congrArg a (by omega)
  rw [DropPrefixLimit _ k.toNat L,e]
  unfold IntervalTotal definition_7_1_1
  rw [show m+k-1+1-m=k by omega]
  rfl
abbrev DropIntegerPrefix := proposition_7_2_14_c_labels

-- 186:22-26 Translating the entire series shifts the starting label by an arbitrary signed integer.
theorem proposition_7_2_14_d (m k : ℤ) (a : ℤ → ℝ) (h : SumsTo (fun i => a (m+i)) x) :
    SumsTo (fun i => a (m+k+i-k)) x := by
  have e : (fun i : ℕ => a (m+k+i-k)) = (fun i : ℕ => a (m+i)) :=
    funext fun i => congrArg a (by omega)
  rwa [e]
abbrev TranslateOrderedSum := @proposition_7_2_14_d

-- 186:27-31 Finite changes preserve convergence and change the value by precisely their finite total.
theorem p186_l27 (k : ℕ) (h : ∀ i ≥ k, a i = b i) :
    SumsTo a x ↔ SumsTo b (x - Prefix a k + Prefix b k) := by
  rw [DropPrefixLimit a k,DropPrefixLimit b k,add_sub_cancel_right]
  simp_rw [fun i => h (k+i) (Nat.le_add_right _ _)]
abbrev FinitePrefixCorrection := @p186_l27

-- 186:53-53 Assemble addition, scaling, deletion and translation, with no absolute convergence premise.
theorem exercise_7_2_5 (h : SumsTo a x) (g : SumsTo b y) (c : ℝ) (k : ℕ) :
    SumsTo (fun i => a i+b i) (x+y) ∧ SumsTo (fun i => c*a i) (c*x) ∧
    (∀ s : Stream, SeriesConverges s ∨ SeriesConverges (fun i => s (k+i)) →
      ∃ L, SumsTo s (Prefix s k + L) ∧ SumsTo (fun i => s (k+i)) L) ∧
    (∀ (m j : ℤ) (f : ℤ → ℝ) (z : ℝ), SumsTo (fun i => f (m+i)) z →
      SumsTo (fun i => f (m+j+i-j)) z) :=
  ⟨proposition_7_2_14_a h g,proposition_7_2_14_b h c,fun s => proposition_7_2_14_c s k,
    fun m j f _ => proposition_7_2_14_d m j f⟩
abbrev OrderedSumRules := @exercise_7_2_5

-- 187:4-6 Successive differences cancel by induction, leaving the two endpoints.
theorem exercise_7_2_6_hint (a : Stream) (N : ℕ) :
    Prefix (fun i => a i-a (i+1)) N = a 0 - a N := by
  induction N with
  | zero => simp
  | succ n ih => rw [prefix_succ,ih]; ring
abbrev TelescopingPrefixes := exercise_7_2_6_hint

-- 187:7-8 A finite limiting value L is subtracted from the initial term.
theorem exercise_7_2_6_general (h : Approaches a x) :
    SumsTo (fun i => a i-a (i+1)) (a 0-x) :=
  (h.const_sub (a 0)).congr fun n => (TelescopingPrefixes a n).symm
abbrev TelescopeToFiniteLimit := @exercise_7_2_6_general

-- 187:4-6 At limit zero there is no residual subtraction.
theorem exercise_7_2_6 (h : Approaches a 0) : SumsTo (fun i => a i-a (i+1)) (a 0) := by
  simpa using exercise_7_2_6_general h
abbrev TelescopeToZero := @exercise_7_2_6

-- 186:34-40 The telescoping series starts with index zero and sums to its initial datum.
theorem lemma_7_2_15 (a : Stream) (h : Approaches a 0) :
    SumsTo (fun i => a i-a (i+1)) (a 0) := exercise_7_2_6 h
abbrev TelescopingSeries := lemma_7_2_15

end Tao.Analysis1.Chapter07

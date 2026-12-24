import Tao.Analysis2.Chapter01.CompleteSpaces
import Tao.Analysis2.Chapter02.Continuity
import Tao.Analysis1.Chapter07.Positive

/-! Definitions 6.6.1 and 6.6.3, Theorem 6.6.4, Exercises
6.6.6–8 (PDF 146–149). Follow the suggested iteration. Bound
each step inductively and each finite tail by a difference of
scaled geometric sums from Analysis I, Lemma 7.3.3. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter01 Chapter02 Filter Topology Tao.Analysis1.Chapter07

variable {X : Type*} {d : X → X → ℝ} {f g : X → X} {x y : X} {c c' ε : ℝ}

def definition_6_6_1 (d : X → X → ℝ) (f : X → X) := ∀ x y, d (f x) (f y) ≤ d x y

abbrev Contraction := @definition_6_6_1

def p147_l04 (d : X → X → ℝ) (f : X → X) (c : ℝ) :=
  0 < c ∧ c < 1 ∧ ∀ x y, d (f x) (f y) ≤ c * d x y

abbrev ContractionConstant := @p147_l04

def definition_6_6_1_strict (d : X → X → ℝ) (f : X → X) := ∃ c, ContractionConstant d f c

abbrev StrictContraction := @definition_6_6_1_strict

def definition_6_6_3 (f : X → X) (x : X) := f x = x

abbrev FixedPoint := @definition_6_6_3

theorem strictImpliesContraction (hd : MetricLaws d) (hf : StrictContraction d f) :
    Contraction d f := by
  obtain ⟨c,_,hc,h⟩ := hf
  exact fun x y => (h x y).trans (mul_le_of_le_one_left (hd.nonneg x y) hc.le)

theorem exercise_6_6_6 (hf : Contraction d f) : ContinuousIn d d f :=
  fun _ ε hε => ⟨ε,hε,fun _ h => (hf _ _).trans_lt h⟩

abbrev ContractionContinuous := @exercise_6_6_6

theorem p147_l17 (hd : MetricLaws d) (hf : StrictContraction d f)
    (hx : FixedPoint f x) (hy : FixedPoint f y) : x = y := by
  by_contra h
  obtain ⟨c,_,hc,hc'⟩ := hf
  have he := hc' x y
  rw [show f x = x from hx,show f y = y from hy] at he
  exact (mul_lt_of_lt_one_left (hd.pos x y h) hc).not_ge he

abbrev UniqueContractionFixedPoint := @p147_l17

def p149_l06 (f : X → X) (x : X) : ℕ → X
  | 0 => x
  | n+1 => f (p149_l06 f x n)

abbrev orbit := @p149_l06

theorem p149_l07 (hf : ContractionConstant d f c) (x : X) (n : ℕ) :
    d (orbit f x (n+1)) (orbit f x n) ≤ c^n * d (f x) x := by
  induction n with
  | zero => simp [orbit,p149_l06]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (hf.2.2 _ _).trans (mul_le_mul_of_nonneg_left ih hf.1.le)

abbrev IterationStepBound := @p149_l07

theorem geometricTail (hd : MetricLaws d) (hf : ContractionConstant d f c) (x : X)
    {m n : ℕ} (hm : m ≤ n) :
    d (orbit f x n) (orbit f x m) ≤
      Prefix (fun i => c^i) n * d (f x) x - Prefix (fun i => c^i) m * d (f x) x := by
  induction n, hm using Nat.le_induction with
  | base => rw [hd.self,sub_self]
  | succ n _ ih =>
    rw [prefix_succ]
    exact (hd.triangle _ (orbit f x n) _).trans
      ((add_le_add (p149_l07 hf x n) ih).trans (le_of_eq (by ring)))

theorem p149_l08 (hd : MetricLaws d) (hf : ContractionConstant d f c) (x : X) :
    CauchyIn d (orbit f x) := by
  have hs : Tendsto (Prefix (fun i => c^i)) atTop (𝓝 (1/(1-c))) :=
    ((lemma_7_3_3 c).2 (by rw [abs_of_pos hf.1]; exact hf.2.1)).2
  have ht := cauchyBridge.mpr (hs.mul_const (d (f x) x)).cauchySeq
  intro ε hε
  obtain ⟨N,hN⟩ := ht ε hε
  refine ⟨N,fun j hj k hk => ?_⟩
  have h (a b) (ha : N ≤ a) (hb : N ≤ b) (hab : a ≤ b) :
      d (orbit f x b) (orbit f x a) < ε := by
    have hu := hN b hb a ha
    rw [Real.dist_eq] at hu
    exact (geometricTail hd hf x hab).trans_lt ((le_abs_self _).trans_lt hu)
  rcases le_total j k with hjk|hkj
  · rw [hd.symm]
    exact h _ _ hj hk hjk
  · exact h _ _ hk hj hkj

abbrev GeometricCauchyIteration := @p149_l08

theorem p149_l10 (hd : MetricLaws d) (hf : StrictContraction d f)
    (h : ConvergesIn d 0 (orbit f x) y) : FixedPoint f y := by
  have hc := exercise_6_6_6 (strictImpliesContraction hd hf)
  have ht := (theorem_2_1_4 hd hd f y).1.mp (hc y) _
    (remark_1_1_16 (show (0:ℤ) ≤ 1 by norm_num) h)
  apply proposition_1_1_20 hd ht
  intro ε hε
  obtain ⟨N,_,hN⟩ := h ε hε
  exact ⟨N+1,by omega,fun n hn => hN (n+1) (by omega)⟩

abbrev LimitIsFixed := @p149_l10

theorem theorem_6_6_4 (hd : MetricLaws d) (hf : StrictContraction d f) :
    (∀ x y, FixedPoint f x → FixedPoint f y → x = y) ∧
    (Nonempty X → CompleteIn d → ∃! x, FixedPoint f x) := by
  refine ⟨fun _ _ => p147_l17 hd hf,fun ⟨x⟩ hc => ?_⟩
  obtain ⟨c,h⟩ := hf
  obtain ⟨y,hy⟩ := hc _ (p149_l08 hd h x)
  have he := p149_l10 hd ⟨c,h⟩ hy
  exact ⟨y,he,fun _ hz => p147_l17 hd ⟨c,h⟩ hz he⟩

abbrev ContractionMapping := @theorem_6_6_4
abbrev exercise_6_6_7 := @theorem_6_6_4
abbrev ProveContractionMapping := @exercise_6_6_7

theorem exercise_6_6_8 (hd : MetricLaws d) (hf : ContractionConstant d f c)
    (hg : ContractionConstant d g c') (hx : FixedPoint f x) (hy : FixedPoint g y)
    (_hε : 0 < ε) (h : ∀ z, d (f z) (g z) ≤ ε) :
    d x y ≤ ε/(1-min c c') := by
  rw [le_div_iff₀ (sub_pos.mpr ((min_le_left _ _).trans_lt hf.2.1))]
  have hu := (hd.triangle (f x) (f y) (g y)).trans (add_le_add (hf.2.2 x y) (h y))
  have hv := (hd.triangle (f x) (g x) (g y)).trans (add_le_add (h x) (hg.2.2 x y))
  rw [show f x = x from hx,show g y = y from hy] at hu hv
  rcases le_total c c' with he|he
  · rw [min_eq_left he]
    linarith
  · rw [min_eq_right he]
    linarith

abbrev CloseContractionsCloseFixedPoints := @exercise_6_6_8

end

end Tao.Analysis2.Chapter06

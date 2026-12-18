import Trench.IntroductionToRealAnalysis.Chapter03.Partitions
import Lebl.BasicAnalysis1.Chapter05.Steps

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set
variable {a b c d M ε v : ℝ} {f g : ℝ → ℝ}

inductive InsertCut : {a b : ℝ} → Part a b → Part a b → Prop
  | split {x y z} (l : x < y) (r : y < z) :
      InsertCut (.cell (l.trans r)) ((Part.cell l).join (.cell r))
  | left {x y z} {p q : Part x y} (r : Part y z) :
      InsertCut p q → InsertCut (p.join r) (q.join r)
  | right {x y z} (p : Part x y) {q r : Part y z} :
      InsertCut q r → InsertCut (p.join q) (p.join r)

inductive AddCuts : {a b : ℝ} → Part a b → Part a b → ℕ → Prop
  | zero {x y} (p : Part x y) : AddCuts p p 0
  | next {x y n} {p q r : Part x y} : AddCuts p q n → InsertCut q r → AddCuts p r (n+1)

theorem p137_l22 {p q : Part a b} (h : Bounds f a b (-M) M) (i : InsertCut p q) :
    p123_l17 q ≤ p123_l17 p ∧ p.U f - q.U f ∈ Icc 0 (2*M*p123_l17 p) ∧
    q.L f - p.L f ∈ Icc 0 (2*M*p123_l17 p) := by
  have m : 0 ≤ M := by
    obtain ⟨l,r⟩ := h a (left_mem_Icc.mpr p.le); linarith
  induction i with
  | @split x y z l r =>
    have k := l.trans r
    have b : Bd f x z := ⟨_,_,h⟩
    have u := (h.sub le_rfl r.le).extrema l.le
    have v := (h.sub l.le le_rfl).extrema r.le
    have s := (b.localBounds.sub le_rfl r.le).extrema l.le
    have t := (b.localBounds.sub l.le le_rfl).extrema r.le
    have A := h.extrema k.le
    have bu := (h.sub le_rfl r.le) x (left_mem_Icc.mpr l.le)
    have y₁ := (b.sub le_rfl r.le).localBounds x (left_mem_Icc.mpr l.le)
    have y₂ := (b.sub l.le le_rfl).localBounds z (right_mem_Icc.mpr r.le)
    have bz := h z (right_mem_Icc.mpr k.le)
    have cut {x y z X Y Z : ℝ} (i : x < y) (j : y < z)
        (a : X ≤ Y) (b : X ≤ Z) (c : Y-X ≤ 2*M) (d : Z-X ≤ 2*M) :
        (Y*(y-x)+Z*(z-y))-X*(z-x) ∈ Icc 0 (2*M*(z-x)) := by
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr i.le),
        mul_le_mul_of_nonneg_right b (sub_nonneg.mpr j.le),
        mul_le_mul_of_nonneg_right c (sub_nonneg.mpr i.le),
        mul_le_mul_of_nonneg_right d (sub_nonneg.mpr j.le)]
    refine ⟨max_le (by change y-x ≤ z-x; linarith) (by change z-y ≤ z-x; linarith),?_,
      cut l r s.1 t.1 (by linarith [A.1,y₁.1,bu.2]) (by linarith [A.1,y₂.1,bz.2])⟩
    have w := cut l r (neg_le_neg s.2) (neg_le_neg t.2)
      (by linarith [A.2,y₁.2,bu.1]) (by linarith [A.2,y₂.2,bz.1])
    simp only [Part.U,Part.sum,p123_l17,mem_Icc] at *
    constructor <;> linarith [w.1,w.2]
  | @left x y z p q r _ ih =>
    obtain ⟨w,s,t⟩ := ih (h.sub le_rfl r.le)
    have k := mul_le_mul_of_nonneg_left (le_max_left (p123_l17 p) (p123_l17 r))
      (show 0 ≤ 2*M by positivity)
    simp only [p123_l17,Part.joinU,Part.joinL]
    exact ⟨max_le_max w le_rfl,⟨by linarith [s.1],by linarith [s.2]⟩,
      ⟨by linarith [t.1],by linarith [t.2]⟩⟩
  | @right x y z p q r _ ih =>
    obtain ⟨w,s,t⟩ := ih (h.sub p.le le_rfl)
    have k := mul_le_mul_of_nonneg_left (le_max_right (p123_l17 p) (p123_l17 q))
      (show 0 ≤ 2*M by positivity)
    simp only [p123_l17,Part.joinU,Part.joinL]
    exact ⟨max_le_max le_rfl w,⟨by linarith [s.1],by linarith [s.2]⟩,
      ⟨by linarith [t.1],by linarith [t.2]⟩⟩
abbrev SingleInsertionControlsBothSums := @p137_l22 -- 137:22-43

theorem lemma_3_2_1 {p q : Part a b} {n : ℕ} (h : Bounds f a b (-M) M) (i : AddCuts p q n) :
    p123_l17 q ≤ p123_l17 p ∧ p.U f - q.U f ∈ Icc 0 (2*M*n*p123_l17 p) ∧
    q.L f - p.L f ∈ Icc 0 (2*M*n*p123_l17 p) := by
  induction i with
  | zero => simp
  | @next x y n p q r _ cut ih =>
    obtain ⟨i,u,v⟩ := ih h
    obtain ⟨j,w,z⟩ := p137_l22 h cut
    obtain ⟨l,t⟩ := h x (left_mem_Icc.mpr p.le)
    have m := mul_le_mul_of_nonneg_left i (show 0 ≤ 2*M by linarith)
    rw [Nat.cast_succ]
    exact ⟨j.trans i,⟨by linarith [u.1,w.1],by linarith [u.2,w.2]⟩,
      ⟨by linarith [v.1,z.1],by linarith [v.2,z.2]⟩⟩
abbrev MeshCostOfRepeatedInsertions := @lemma_3_2_1 -- 137:9-138:9

theorem exercise_3_2_1 {p q : Part a b} {n : ℕ} (h : Bounds f a b (-M) M) (i : AddCuts p q n) :
    p.L f ≤ q.L f ∧ q.L f ≤ p.L f + 2*M*n*p123_l17 p := by
  obtain ⟨l,r⟩ := (lemma_3_2_1 h i).2.2
  constructor <;> linarith
abbrev LowerSumIncrementBound := @exercise_3_2_1 -- 144:12-13

abbrev theorem_3_2_2 := @Bd.order
abbrev LowerEnvelopeBelowUpper := @theorem_3_2_2 -- 138:10-36
theorem theorem_3_2_3 (e : a ≤ b) (h : TaggedLimit f a b v) :
    lower f a b = v ∧ upper f a b = v := by
  obtain ⟨i,rfl⟩ := (exercise_5_1_13 e _).mpr h
  exact ⟨(p185_l36 i).1.symm,(p185_l36 i).2.symm⟩
abbrev TaggedLimitDeterminesBothEnvelopes := @theorem_3_2_3 -- 138:37-139:82

theorem exercise_3_2_2 (e : a ≤ b) (h : TaggedLimit f a b v) : lower f a b = v :=
  (theorem_3_2_3 e h).1
abbrev LowerIntegralEqualsMeshLimit := @exercise_3_2_2 -- 144:14-21

theorem lemma_3_2_4 (e : a ≤ b) (h : Bd f a b) (t : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
      p.L f ∈ Ioc (lower f a b-ε) (lower f a b) ∧
      p.U f ∈ Ico (upper f a b) (upper f a b+ε) := by
  obtain ⟨d,k,H⟩ := h.mesh e t
  exact ⟨d,k,fun p i => ⟨⟨(H p i).1,(h.inside p).1⟩,⟨(h.inside p).2,(H p i).2⟩⟩⟩
abbrev UniformApproachToSeparateEnvelopes := @lemma_3_2_4 -- 140:3-50

theorem exercise_3_2_3 (e : a ≤ b) (h : Bd f a b) (t : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
      p.L f ∈ Ioc (lower f a b-ε) (lower f a b) := by
  obtain ⟨d,k,H⟩ := lemma_3_2_4 e h t
  exact ⟨d,k,fun p i => (H p i).1⟩
abbrev FineLowerSumsApproachFromBelow := @exercise_3_2_3 -- 144:22-30

theorem theorem_3_2_5 (e : a ≤ b) (h : Bd f a b) (l : lower f a b = v)
    (r : upper f a b = v) : TaggedLimit f a b v :=
  (exercise_5_1_13 e _).mp ⟨⟨e,h,l.trans r.symm⟩,(area_of_le e).trans l⟩
abbrev CommonEnvelopeImpliesTaggedLimit := @theorem_3_2_5 -- 141:3-142:16

theorem theorem_3_2_6 (e : a ≤ b) (h : Bd f a b) :
    (∃ v, TaggedLimit f a b v) ↔ lower f a b = upper f a b :=
  (p124_l03 e).trans ⟨fun i => i.2.2,fun w => ⟨e,h,w⟩⟩
abbrev DarbouxEqualityCriterion := @theorem_3_2_6 -- 142:18-25

theorem theorem_3_2_7 (e : a ≤ b) (h : Bd f a b) :
    (∃ v, TaggedLimit f a b v) ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, p.U f-p.L f < ε :=
  (p124_l03 e).trans (proposition_5_1_13 h)
abbrev OneSmallGapPerTolerance := @theorem_3_2_7 -- 142:26-58

theorem exercise_3_2_4 (e : a ≤ b) (h : TaggedLimit f a b v) (t : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d → p.U f-p.L f < ε := by
  have B := ((exercise_5_1_13 e _).mpr h).1.2.1
  obtain ⟨d,hd,H⟩ := h (ε/3) (by positivity)
  refine ⟨d,hd,fun p i => ?_⟩
  have l := (theorem_3_1_4_b B p).2 (show v-ε/3 ∈ lowerBounds {r | p.tag f r}
    from fun r hr => by linarith [(abs_lt.mp (H p i r hr)).1])
  have u := (theorem_3_1_4_a B p).2 (show v+ε/3 ∈ upperBounds {r | p.tag f r}
    from fun r hr => by linarith [(abs_lt.mp (H p i r hr)).2])
  linarith
abbrev EveryFinePartitionHasSmallGap := @exercise_3_2_4 -- 144:31-33

abbrev theorem_3_2_8 := @lemma_5_2_7
abbrev ContinuousFunctionsIntegrable := @theorem_3_2_8 -- 143:3-39
abbrev theorem_3_2_9 := @proposition_5_2_11
abbrev MonotoneFunctionsIntegrable := @theorem_3_2_9 -- 143:40-144:8

def cellTotal : {a b : ℝ} → Part a b → (ℝ → ℝ → ℝ) → ℝ
  | _, _, .point _, _ => 0
  | x, y, .cell _, w => w x y
  | _, _, .join p q, w => cellTotal p w + cellTotal q w

theorem exercise_3_2_6_a (h : Bd g a b) (p : Part a b) :
    lower g a b = cellTotal p (lower g) := by
  induction p with
  | point x => exact (area_of_le le_rfl).symm.trans (point g x).2
  | cell => rfl
  | join p q i j =>
    rw [(lemma_5_2_1 p.le q.le h).1,i (h.sub le_rfl q.le),j (h.sub p.le le_rfl)]; rfl
abbrev LowerIntegralOverFixedSubdivision := @exercise_3_2_6_a -- 144:46-58

theorem exercise_3_2_6_b (h : Bd g a b) (p : Part a b) :
    upper g a b = cellTotal p (upper g) := by
  induction p with
  | point x => exact (p185_l36 (point g x).1).2.symm.trans (point g x).2
  | cell => rfl
  | join p q i j =>
    rw [(lemma_5_2_1 p.le q.le h).2,i (h.sub le_rfl q.le),j (h.sub p.le le_rfl)]; rfl
abbrev UpperIntegralOverFixedSubdivision := @exercise_3_2_6_b -- 144:46-68

end Trench.IntroductionToRealAnalysis.Chapter03

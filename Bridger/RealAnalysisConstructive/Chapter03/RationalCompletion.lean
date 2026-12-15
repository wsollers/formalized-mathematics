import Bridger.RealAnalysisConstructive.Chapter03.SequenceOrder

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter
open scoped Topology

structure QSeq where
  term : ℕ → ℚ
  cauchy : CauchySeq (fun n => (term n : ℝ))

abbrev exercise_3_1_16_a := QSeq
def exercise_3_1_16_b (s : ℕ → ℚ) :=
  ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ n > K, |(s n:ℝ)| < e
def exercise_3_1_16_c (a b : QSeq) := exercise_3_1_16_b (fun n => a.term n - b.term n)

namespace QSeq
def seq (a : QSeq) : SeqR := fun i => a.term i
def value (a : QSeq) := (p120_l63.mp a.cauchy).choose
lemma tends (a : QSeq) : Lim a.seq a.value := (p120_l63.mp a.cauchy).choose_spec
def index (a : QSeq) := (pair_iff.mpr a.cauchy).choose
lemma modulus (a : QSeq) : Mod a.seq a.value a.index :=
  proposition_3_1_15 (pair_iff.mpr a.cauchy).choose_spec a.tends
end QSeq

lemma same_iff (a b : QSeq) : exercise_3_1_16_c a b ↔ a.value = b.value := by
  have h := a.tends.sub b.tends
  rw [← sub_eq_zero]
  constructor
  · intro k
    apply tendsto_nhds_unique h
    apply Metric.tendsto_atTop.mpr
    intro e p
    obtain ⟨K,u⟩ := k e p
    exact ⟨K+1,fun n l => by simpa [Real.dist_eq,QSeq.seq] using u n l⟩
  · intro t e p
    rw [t] at h
    obtain ⟨K,u⟩ := Metric.tendsto_atTop.mp h e p
    exact ⟨K,fun n l => by simpa [Real.dist_eq,QSeq.seq] using u n l.le⟩

def lift2 (f : ℚ → ℚ → ℚ) (g : ℝ → ℝ → ℝ) (a b : QSeq)
    (cast : ∀ x y : ℚ, (f x y:ℝ) = g x y)
    (t : Lim (fun n => g (a.seq n) (b.seq n)) (g a.value b.value)) : QSeq :=
  ⟨fun n => f (a.term n) (b.term n),by simp only [cast]; exact t.cauchySeq⟩

def qa (a b : QSeq) := lift2 (·+·) (·+·) a b Rat.cast_add (a.tends.add b.tends)
def qs (a b : QSeq) := lift2 (·-·) (·-·) a b Rat.cast_sub (a.tends.sub b.tends)
def qm (a b : QSeq) := lift2 (·*·) (·*·) a b Rat.cast_mul (a.tends.mul b.tends)
theorem exercise_3_1_16_d (a b : QSeq) (i : ℕ) :
    (qa a b).term i = a.term i+b.term i ∧ (qs a b).term i = a.term i-b.term i ∧
    (qm a b).term i = a.term i*b.term i := ⟨rfl,rfl,rfl⟩

lemma evalLift (f : ℚ → ℚ → ℚ) (g : ℝ → ℝ → ℝ) (a b : QSeq)
    (cast : ∀ x y : ℚ, (f x y:ℝ) = g x y)
    (t : Lim (fun n => g (a.seq n) (b.seq n)) (g a.value b.value)) :
    (lift2 f g a b cast t).value = g a.value b.value := by
  apply tendsto_nhds_unique (lift2 f g a b cast t).tends
  change Lim (fun n => ((f (a.term n) (b.term n) : ℚ) : ℝ)) _
  simpa only [cast, QSeq.seq] using t

@[simp] lemma evalA (a b : QSeq) : (qa a b).value = a.value+b.value := evalLift _ _ _ _ _ _
@[simp] lemma evalS (a b : QSeq) : (qs a b).value = a.value-b.value := evalLift _ _ _ _ _ _
@[simp] lemma evalM (a b : QSeq) : (qm a b).value = a.value*b.value := evalLift _ _ _ _ _ _
theorem exercise_3_1_16_e (a b c d : QSeq)
    (h : exercise_3_1_16_c a b) (k : exercise_3_1_16_c c d) :
    exercise_3_1_16_c (qa a c) (qa b d) ∧ exercise_3_1_16_c (qs a c) (qs b d) ∧
      exercise_3_1_16_c (qm a c) (qm b d) := by simp_all [same_iff]

def exercise_3_1_16_f (a b : QSeq) := Gap a.seq b.seq a.index b.index
def qle (a b : QSeq) := ¬exercise_3_1_16_f b a
theorem exercise_3_1_16_g (a b : QSeq) :
    (qle a b ↔ Weak a.seq b.seq) ∧ (qle a b ↔ a.value ≤ b.value) ∧
    (qle a b ↔ ∀ e : ℚ, 0 < e → ∃ K, ∀ i ≥ K, a.seq i ≤ b.seq i + e) := by
  rw [qle,exercise_3_1_16_f,proposition_3_1_16 b.modulus a.modulus,not_lt,
    (proposition_3_1_17 a.modulus b.modulus).2.1,(proposition_3_1_17 a.modulus b.modulus).2.2]
  simp

def qdiv (a b : QSeq) (p : b.value ≠ 0) :=
  lift2 (·/·) (·/·) a b (by intros; simp) (a.tends.div b.tends p)
def qabs (a : QSeq) :=
  lift2 (fun x _ => |x|) (fun x _ => |x|) a a (by intros; simp) a.tends.abs
def qmax (a b : QSeq) := lift2 max max a b (by intros; simp) (a.tends.max b.tends)
def qmin (a b : QSeq) := lift2 min min a b (by intros; simp) (a.tends.min b.tends)
theorem exercise_3_1_16_h (a b : QSeq) (p : b.value ≠ 0) :
    (qdiv a b p).value = a.value/b.value ∧ (qabs a).value = |a.value| ∧
    (qmax a b).value = max a.value b.value ∧ (qmin a b).value = min a.value b.value :=
  ⟨evalLift _ _ _ _ _ _,evalLift _ _ _ _ _ _,evalLift _ _ _ _ _ _,evalLift _ _ _ _ _ _⟩
theorem exercise_3_1_16_i (a b c : QSeq) :
    exercise_3_1_16_c (qa a b) (qa b a) ∧
    exercise_3_1_16_c (qm a (qa b c)) (qa (qm a b) (qm a c)) ∧
    (qle a b → qle (qa a c) (qa b c)) := by
  simp [same_iff,(exercise_3_1_16_g _ _).2.1,add_comm,mul_add]

def rowCauchy (a : ℕ → QSeq) (N : ℝ → ℕ) := PairMod (fun i => (a i).value) N
def diagonal (a : ℕ → QSeq) (n : ℕ) :=
  (a n).term ((a n).index (1/((n:ℝ)+1)))

theorem exercise_3_1_16_j (a : ℕ → QSeq) {N : ℝ → ℕ} (h : rowCauchy a N) :
    ∃ z : QSeq, z.term = diagonal a ∧ Mod (fun i => (a i).value) z.value N := by
  obtain ⟨x,_,t⟩ := theorem_3_1_14 h
  have d : Lim (fun n => (diagonal a n:ℝ)) (Chapter01.val x) := by
    apply Metric.tendsto_atTop.mpr
    intro e p
    obtain ⟨K,k⟩ := Metric.tendsto_atTop.mp t _ (half_pos p)
    obtain ⟨J,j⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos p))
    refine ⟨max K J,fun n l => ?_⟩
    have u : |(diagonal a n:ℝ)-(a n).value| ≤ 1/((n:ℝ)+1) :=
      (a n).modulus _ (by positivity) _ le_rfl
    apply lt_of_le_of_lt (dist_triangle _ (a n).value _)
    rw [Real.dist_eq (diagonal a n:ℝ)]
    have v : dist (a n).value (Chapter01.val x) < e/2 := k n (le_of_max_le_left l)
    linarith [j n (le_of_max_le_right l)]
  let z : QSeq := ⟨diagonal a,d.cauchySeq⟩
  refine ⟨z,rfl,?_⟩
  rw [tendsto_nhds_unique z.tends d]
  exact proposition_3_1_15 h t

abbrev RationalCauchyPresentation := @exercise_3_1_16_a
abbrev NullRationalSequence := @exercise_3_1_16_b
abbrev PresentationEquality := @exercise_3_1_16_c
abbrev RationalPointwise := @exercise_3_1_16_d
abbrev PointwiseCongruence := @exercise_3_1_16_e
abbrev PositiveSeparation := @exercise_3_1_16_f
abbrev NegativeOrder := @exercise_3_1_16_g
abbrev FurtherOperations := @exercise_3_1_16_h
abbrev PresentationLaws := @exercise_3_1_16_i
abbrev DiagonalCompletion := @exercise_3_1_16_j

end
end Bridger.RealAnalysisConstructive.Chapter03

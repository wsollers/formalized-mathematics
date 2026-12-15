import Bridger.RealAnalysisConstructive.Chapter06.Uniform
import Bridger.RealAnalysisConstructive.Chapter03.Trigonometric
import Bridger.RealAnalysisConstructive.Chapter04.Mesh
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Chapter01 Chapter03 Chapter04 Chapter06

abbrev definition_7_1_1 := ℕ → ℝ → ℝ
abbrev FS := definition_7_1_1

def definition_7_1_2 (u : FS) (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, Lim (fun n => u n x) (f x)
abbrev PW := definition_7_1_2

variable {u v : FS} {f g : ℝ → ℝ} {S T : Set ℝ} {a b e x : ℝ}

theorem example_7_1_3 : PW (fun n x => x^n) (fun _ => 0) (Ico 0 1) ∧
    ∀ n : ℕ, (1 : ℝ)^n = 1 :=
  ⟨fun _ i => tendsto_pow_atTop_nhds_zero_of_lt_one i.1 i.2, one_pow⟩

theorem example_7_1_4 : PW (fun n x => (1+x/n)^n) Real.exp univ :=
  fun x _ => exercise_3_2_6 x

def geo (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1), x^k
def pole (x : ℝ) := 1/(1-x)

theorem example_7_1_5 : PW geo pole (Ioo (-1) 1) := by
  intro x i
  change Lim (definition_3_3_1 (fun n => x^n)) (1/(1-x))
  rw [one_div]
  exact ordered.mpr (ofSum (hasSum_geometric_of_abs_lt_one (abs_lt.mpr i)))

def Rate (u : FS) (f : ℝ → ℝ) (S : Set ℝ) (N : ℝ → ℕ) :=
  ∀ e > 0, ∀ n ≥ N e, ∀ x ∈ S, |u n x-f x| ≤ e

def definition_7_1_6 (u : FS) (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ S, |u n x-f x| ≤ e
abbrev U := definition_7_1_6

lemma uniform_iff : U u f S ↔ TendstoUniformlyOn u f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h e p
    obtain ⟨N,t⟩ := h _ (half_pos p)
    exact eventually_atTop.2 ⟨N,fun n i x j => by
      rw [dist_comm,Real.dist_eq]; exact (t n i x j).trans_lt (half_lt_self p)⟩
  · intro h e p
    obtain ⟨N,t⟩ := eventually_atTop.1 (h e p)
    exact ⟨N,fun n i x j => by simpa [Real.dist_eq,abs_sub_comm] using (t n i x j).le⟩

lemma point (h : U u f S) : PW u f S :=
  fun _ i => (uniform_iff.mp h).tendsto_at i

lemma restrictU (h : U u f S) (s : T ⊆ S) : U u f T :=
  uniform_iff.mpr ((uniform_iff.mp h).mono s)

lemma rate_iff : U u f S ↔ ∃ N, Rate u f S N := by
  constructor
  · intro h; unfold U definition_7_1_6 at h; choose! N t using h; exact ⟨N,t⟩
  · rintro ⟨N,t⟩ e p; exact ⟨_,t e p⟩

theorem p241_l11 (p : 0 < e) (x : ℝ) :
    (|g x-f x| ≤ e ↔ g x ∈ Icc (f x-e) (f x+e)) ∧
    f x+2*e ∉ Icc (f x-e) (f x+e) ∧ f x+e/2 ∈ Icc (f x-e) (f x+e) := by
  simp only [abs_le,mem_Icc]; constructor
  · constructor <;> intro h <;> constructor <;> linarith
  · exact ⟨fun h => by linarith [h.2],by constructor <;> linarith⟩

def definition_7_1_8 (u : FS) (S : Set ℝ) :=
  ∀ e > 0, ∃ N, ∀ n > N, ∀ m > N, ∀ x ∈ S, |u n x-u m x| ≤ e
abbrev CauchyU := definition_7_1_8

-- The same reciprocal-radius panels work at every input, not just pointwise.
theorem p241_l28 (h : CauchyU u S) :
    ∃ N : ℝ → ℕ, ∀ x ∈ S, ∃ z : Number,
      Chapter02.Common (panels (fun n => u n x) N) (val z) ∧
      Lim (fun n => u n x) (val z) ∧ Mod (fun n => u n x) (val z) N := by
  unfold CauchyU definition_7_1_8 at h
  choose! N t using h
  refine ⟨fun e => N e+1,fun x i => ?_⟩
  have k : PairMod (fun n => u n x) (fun e => N e+1) :=
    fun e p => ⟨Nat.succ_pos _,fun n j m l => t e p n j m l x i⟩
  obtain ⟨z,w,l⟩ := theorem_3_1_14 k
  exact ⟨z,w,l,proposition_3_1_15 k l⟩

theorem proposition_7_1_9 (h : U u f S) : CauchyU u S := by
  intro e p
  obtain ⟨N,k⟩ := h _ (half_pos p)
  refine ⟨N,fun n i m j x l => ?_⟩
  linarith [abs_sub_le (u n x) (f x) (u m x),abs_sub_comm (f x) (u m x),
    k n i.le x l,k m j.le x l]

theorem proposition_7_1_10 (h : CauchyU u S) : ∃ f, U u f S := by
  obtain ⟨N,k⟩ := p241_l28 h
  have w : ∀ x ∈ S, ∃ y, Mod (fun n => u n x) y N := by
    intro x i; obtain ⟨z,_,_,r⟩ := k x i; exact ⟨_,r⟩
  choose! f t using w
  exact ⟨f,fun e p => ⟨N e,fun n l x i => t x i e p n l⟩⟩

def p242_l39 (r : ℕ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ N, ∀ n > N, ∀ x ∈ S, ∀ y ∈ S, |r n x y-R x y| < e

theorem lemma_7_1_11 {r R} (h : ∀ n, Small (r n) S) (k : p242_l39 r R S) : Small R S := by
  intro e p
  obtain ⟨N,t⟩ := k _ (half_pos p)
  obtain ⟨d,q,l⟩ := h (N+1) _ (half_pos p)
  refine ⟨d,q,fun x i y j z w => ?_⟩
  have a := abs_lt.mp (t _ (Nat.lt_succ_self _) x i y j)
  have b := abs_le.mp (l x i y j z w)
  rw [abs_le]; constructor <;> linarith

theorem lemma_7_1_12 (h : U u f S) :
    p242_l39 (fun n x y => u n y-u n x) (fun x y => f y-f x) S := by
  intro e p
  obtain ⟨N,k⟩ := h (e/4) (by positivity)
  refine ⟨N,fun n t x i y j => ?_⟩
  rw [abs_lt]; constructor <;> linarith [abs_le.mp (k n t.le x i),abs_le.mp (k n t.le y j)]

theorem theorem_7_1_13 (h : U u f S) (k : ∀ n, UC (u n) S) : UC f S := by
  have w := lemma_7_1_11 (fun n e p => by
    obtain ⟨d,q,l⟩ := k n e p; exact ⟨d,q,fun x i y j _ => l y j x i⟩) (lemma_7_1_12 h)
  intro e p
  obtain ⟨d,q,l⟩ := w e p
  refine ⟨d,q,fun x i y j r => ?_⟩
  by_cases z : x = y
  · simpa [z] using p.le
  exact l y j x i z r

theorem exercise_7_1_21_hint (o : a ≤ b) (p : 0 < e) :
    ∃ n : ℕ, ∃ L R : ℕ → ℝ, (∀ i ≤ n, L i ∈ Icc a b ∧ R i ∈ Icc a b) ∧
      ∀ x ∈ Icc a b, ∃ i ≤ n, L i ≤ x ∧ x ≤ R i ∧ |L i-x| < e ∧ |R i-x| < e := by
  obtain ⟨n,_,_,k,l⟩ := p161_l26 o (half_pos p)
  refine ⟨n,fun i => max a (grid a b n i-e/2),fun i => min b (grid a b n i+e/2),
    fun i j => ⟨⟨le_max_left _ _,max_le o (by linarith [(k i j).2])⟩,
      ⟨le_min o (by linarith [(k i j).1]),min_le_left _ _⟩⟩,fun x j => ?_⟩
  obtain ⟨i,t,w⟩ := l x j
  refine ⟨i,t,?_⟩
  simp only [abs_lt] at w ⊢
  have h₁ := j.1; have h₂ := j.2
  simp only [max_def,min_def]; split <;> split <;> repeat' first | constructor | linarith

theorem proposition_7_1_14_1 (h : PW u f S) (k : ∀ n, MonotoneOn (u n) S) :
    MonotoneOn f S :=
  fun x i y j l => le_of_tendsto_of_tendsto (h x i) (h y j)
    (Eventually.of_forall fun n => k n i j l)

theorem proposition_7_1_14_2 (h : PW u f (Icc a b)) (k : ∀ n, MonotoneOn (u n) (Icc a b))
    (c : UC f (Icc a b)) : U u f (Icc a b) := by
  intro e p
  by_cases o : a ≤ b
  · obtain ⟨d,q,r⟩ := c _ (half_pos p)
    obtain ⟨m,L,R,w,l⟩ := exercise_7_1_21_hint o q
    have t : ∀ᶠ n in atTop, ∀ i : Fin (m+1),
        dist (u n (L i)) (f (L i)) < e/2 ∧ dist (u n (R i)) (f (R i)) < e/2 :=
      eventually_all.2 fun i =>
        ((h _ (w i (Nat.le_of_lt_succ i.isLt)).1).eventually (Metric.ball_mem_nhds _ (half_pos p))).and
        ((h _ (w i (Nat.le_of_lt_succ i.isLt)).2).eventually (Metric.ball_mem_nhds _ (half_pos p)))
    obtain ⟨N,s⟩ := eventually_atTop.1 t
    refine ⟨N,fun n j x b' => ?_⟩
    obtain ⟨i,z,A,B,C,D⟩ := l x b'
    obtain ⟨I,J⟩ := w i z
    have H := s n j ⟨i,Nat.lt_succ_of_le z⟩
    simp only [Real.dist_eq,abs_lt] at H
    rw [abs_le]; constructor <;> linarith [k n I b' A,k n b' J B,
      abs_le.mp (r _ I _ b' C),abs_le.mp (r _ J _ b' D)]
  exact ⟨0,fun _ _ _ i => (o (i.1.trans i.2)).elim⟩

theorem remark_7_1_15 (h : PW u f (Icc a b)) (k : ∀ n, AntitoneOn (u n) (Icc a b))
    (c : UC f (Icc a b)) : AntitoneOn f (Icc a b) ∧ U u f (Icc a b) := by
  have t : PW (fun n x => -u n x) (fun x => -f x) (Icc a b) := fun x i => (h x i).neg
  have l := proposition_7_1_14_2 t (fun n _ i _ j r => neg_le_neg (k n i j r))
    (by simpa using proposition_4_1_11_2 c (-1))
  exact ⟨fun x i y j r => le_of_tendsto_of_tendsto (h y j) (h x i)
    (Eventually.of_forall fun n => k n i j r),by
      simpa [U,definition_7_1_6,neg_sub_neg,neg_add_eq_sub,abs_sub_comm] using l⟩

theorem proposition_7_1_16 (h : DenseIn S T) (l : U u f S)
    (k : ∀ n, UC (v n) T) (c : UC g T) (r : ∀ n, EqOn (v n) (u n) S) (s : EqOn g f S) :
    U v g T := by
  intro e p
  have q : 0 < e/3 := by positivity
  obtain ⟨N,t⟩ := l _ q
  obtain ⟨d,w,y⟩ := c _ q
  refine ⟨N,fun n j x i => ?_⟩
  obtain ⟨D,z,Y⟩ := k n _ q
  obtain ⟨b,m,a⟩ := near h x i _ (lt_min w z)
  have A := y b (h.1 m) x i (lt_min_iff.mp a).1
  have B := Y b (h.1 m) x i (lt_min_iff.mp a).2
  rw [s m] at A; rw [r n m] at B
  rw [abs_le]; constructor <;> linarith [abs_le.mp A,abs_le.mp B,abs_le.mp (t n j b m)]

theorem p244_l36 (k : ∀ n, UC (u n) S) (c : ¬UC f S) : ¬U u f S :=
  fun h => c (theorem_7_1_13 h k)

abbrev exercise_7_1_21_a := @proposition_7_1_14_1
abbrev exercise_7_1_21_b := @proposition_7_1_14_2
abbrev exercise_7_1_2 := @proposition_7_1_9

abbrev FunctionSequence := @definition_7_1_1
abbrev PointwiseLimit := @definition_7_1_2
abbrev PowerPointwise := @example_7_1_3
abbrev EulerPointwise := @example_7_1_4
abbrev GeometricPointwise := @example_7_1_5
abbrev UniformLimit := @definition_7_1_6
abbrev GraphStrip := @p241_l11
abbrev UniformCauchy := @definition_7_1_8
abbrev IntervalPointLimits := @p241_l28
abbrev UniformImpliesCauchy := @proposition_7_1_9
abbrev UniformCompleteness := @proposition_7_1_10
abbrev PairLimit := @p242_l39
abbrev SmallLimit := @lemma_7_1_11
abbrev DifferenceLimit := @lemma_7_1_12
abbrev UniformContinuityLimit := @theorem_7_1_13
abbrev ClampedMeshHint := @exercise_7_1_21_hint
abbrev IncreasingLimit := @proposition_7_1_14_1
abbrev IncreasingUniform := @proposition_7_1_14_2
abbrev DecreasingUniform := @remark_7_1_15
abbrev DenseUniformExtension := @proposition_7_1_16
abbrev DiscontinuousObstruction := @p244_l36
abbrev IncreasingExercise := @exercise_7_1_21_a
abbrev MeshExercise := @exercise_7_1_21_b
abbrev UniformCauchyExercise := @exercise_7_1_2

end
end Bridger.RealAnalysisConstructive.Chapter07

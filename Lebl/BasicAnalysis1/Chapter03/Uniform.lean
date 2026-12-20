import Lebl.BasicAnalysis1.Chapter03.IntermediateValues
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set Real
open scoped Topology NNReal
variable {f g : ℝ → ℝ} {S A B : Set ℝ} {a b c K : ℝ}

theorem definition_3_4_1 : UniformContinuousOn f S ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
    0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, |x-y| < δ → |f x-f y| < ε := by
  simp only [Metric.uniformContinuousOn_iff,Real.dist_eq]
abbrev UniformRadius := @definition_3_4_1
theorem p138_l20 (h : UniformContinuousOn f S) : ContinuousOn f S := h.continuousOn
abbrev UniformImpliesContinuous := @p138_l20
theorem theorem_3_4_4 (h : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous h
abbrev CompactUniformContinuity := @theorem_3_4_4
theorem p139_l08 : ¬UniformContinuousOn f S ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ x ∈ S, ∃ y ∈ S, |x-y| < δ ∧ ε ≤ |f x-f y| := by
  rw [definition_3_4_1]; push Not; rfl
abbrev UniformFailure := @p139_l08
theorem lemma_3_4_5 (h : UniformContinuousOn f S) {u : ℕ → ℝ} (m : ∀ n, u n ∈ S)
    (v : CauchySeq u) : CauchySeq (f ∘ u) := by
  refine Metric.cauchySeq_iff.mpr fun ε e => ?_
  obtain ⟨δ,d,t⟩ := Metric.uniformContinuousOn_iff.mp h ε e
  obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp v δ d
  exact ⟨N,fun i l j r => t _ (m i) _ (m j) (k i l j r)⟩
abbrev PreserveCauchySequences := @lemma_3_4_5
theorem boundaryLimit (h : UniformContinuousOn f S) (m : Cluster S c) : ∃ L, Limit S f c L :=
  exercise_3_1_11 m fun u k t => cauchySeq_tendsto_of_complete
    (lemma_3_4_5 h (fun n => (k n).1) t.cauchySeq)
theorem proposition_3_4_6 (ab : a < b) : UniformContinuousOn f (Ioo a b) ↔
    ∃ g : ℝ → ℝ, EqOn g f (Ioo a b) ∧ Limit (Ioo a b) f a (g a) ∧
      Limit (Ioo a b) f b (g b) ∧ ContinuousOn g (Icc a b) := by
  constructor
  · intro h
    obtain ⟨L,l⟩ := boundaryLimit h (clusterIoo ab ⟨le_rfl,ab.le⟩)
    obtain ⟨R,r⟩ := boundaryLimit h (clusterIoo ab ⟨ab.le,le_rfl⟩)
    let g := fun x => if x = a then L else if x = b then R else f x
    have eq : EqOn g f (Ioo a b) := fun x hx => by simp [g,hx.1.ne',hx.2.ne]
    have u : Limit (Ioo a b) f a (g a) := by simpa [g] using l
    have v : Limit (Ioo a b) f b (g b) := by simpa [g,ab.ne'] using r
    exact ⟨g,eq,u,v,extendInterval ab (h.continuousOn.congr eq)
      ((p114_l15 (eq.mono diff_subset)).mpr u) ((p114_l15 (eq.mono diff_subset)).mpr v)⟩
  · rintro ⟨g,eq,_,_,k⟩
    exact ((theorem_3_4_4 k).mono Ioo_subset_Icc_self).congr eq
abbrev ClosedIntervalExtension := @proposition_3_4_6

theorem p140_l19 (ab : a < b) : UniformContinuousOn f (Ioo a b) ↔
    ∃ g : ℝ → ℝ, EqOn g f (Ioo a b) ∧ ContinuousOn g (Icc a b) := by
  constructor
  · intro h
    obtain ⟨g,e,_,_,k⟩ := (proposition_3_4_6 ab).mp h
    exact ⟨g,e,k⟩
  · rintro ⟨g,e,k⟩
    exact ((theorem_3_4_4 k).mono Ioo_subset_Icc_self).congr e
abbrev ExistenceOfContinuousExtension := @p140_l19

theorem p141_l03 (h : UniformContinuousOn f (Ioo (-1) 0 ∪ Ioo 0 1)) :
    ∃ L, Limit (Ioo (-1) 0 ∪ Ioo 0 1) f 0 L ∧ ContinuousOn (Function.update f 0 L) (Ioo (-1) 1) := by
  have d : Ioo (-1:ℝ) 0 ∪ Ioo 0 1 = Ioo (-1) 1 \ {0} := by
    ext x; simp only [mem_union,mem_Ioo,mem_diff,mem_singleton_iff]; grind
  obtain ⟨L,t⟩ := boundaryLimit h (clusterMono subset_union_right (p113_l20.mpr ⟨le_rfl,zero_le_one⟩))
  refine ⟨L,t,?_⟩
  rw [d] at t h
  simp only [Limit,punct,diff_diff,union_self] at t
  intro x hx
  by_cases e : x = 0
  · subst x
    apply punctContinuous.mpr
    rw [Function.update_self]
    exact t.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (Function.update_of_ne hy.2 _ _).symm)
  have k := (h.continuousOn x ⟨hx,e⟩).continuousAt
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) (eventually_ne_nhds e))
  exact (k.congr_of_eventuallyEq ((eventually_ne_nhds e).mono fun _ hy =>
    Function.update_of_ne hy _ _)).continuousWithinAt
abbrev FillUniformPuncture := @p141_l03

def SlopeBound (f : ℝ → ℝ) (S : Set ℝ) (K : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*|x-y|
def definition_3_4_7 (f : ℝ → ℝ) (S : Set ℝ) := ∃ K, SlopeBound f S K
abbrev Lip := definition_3_4_7
theorem slopeNN (K : ℝ≥0) : SlopeBound f S K ↔ LipschitzOnWith K f S := by
  simp only [SlopeBound,lipschitzOnWith_iff_dist_le_mul,Real.dist_eq]
theorem p141_l24_counterexample : SlopeBound (fun _ => 0) univ 0 ∧
    ¬(0 < (1:ℝ)/0) := by simp [SlopeBound]
abbrev ZeroLipschitzWitness := p141_l24_counterexample
theorem p141_l24_corrected (h : Lip f S) : ∃ K, 0 < K ∧ SlopeBound f S K := by
  obtain ⟨k,t⟩ := h
  exact ⟨max k 1,zero_lt_one.trans_le (le_max_right ..),fun x hx y hy =>
    (t x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))⟩
abbrev PositiveLipschitzWitness := @p141_l24_corrected
theorem proposition_3_4_8 (h : Lip f S) : UniformContinuousOn f S := by
  obtain ⟨K,p,k⟩ := p141_l24_corrected h
  exact ((slopeNN ⟨K,p.le⟩).mp k).uniformContinuousOn
abbrev LipschitzUniform := @proposition_3_4_8
theorem p141_l41 : SlopeBound f S K ↔
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |(f x-f y)/(x-y)| ≤ K := by
  constructor
  · intro h x m y n e
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))]; exact h x m y n
  · intro h x m y n
    by_cases e : x = y
    · simp [e]
    simpa [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))] using h x m y n e
abbrev SecantCriterion := @p141_l41
theorem example_3_4_9 : SlopeBound sin univ 1 ∧ SlopeBound cos univ 1 :=
  ⟨fun x _ y _ => by simpa using abs_sin_sub_sin_le x y,
   fun x _ y _ => by simpa using abs_cos_sub_cos_le x y⟩
abbrev UnitTrigConstants := example_3_4_9
theorem example_3_4_2 : SlopeBound (fun x => x^2) (Icc 0 1) 2 ∧
    UniformContinuousOn (fun x => x^2) (Icc (0:ℝ) 1) ∧ ¬UniformContinuous (fun x : ℝ => x^2) := by
  refine ⟨?_,theorem_3_4_4 p123_l118.continuousOn,?_⟩
  · intro x hx y hy
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;>
      linarith [hx.1,hx.2,hy.1,hy.2])) (abs_nonneg _)
  intro h
  obtain ⟨δ,d,k⟩ := definition_3_4_1.mp (h.uniformContinuousOn (s := univ)) 1 zero_lt_one
  have w := k (1/δ+δ/2) trivial (1/δ) trivial (by rw [add_sub_cancel_left,abs_of_pos (half_pos d)]; linarith)
  have r := (abs_lt.mp w).2
  nlinarith [one_div_mul_cancel d.ne',sq_nonneg δ]
abbrev UniformityOfSquareByDomain := example_3_4_2
theorem p138_l38 {x y ε : ℝ} (u : 0 < x) (v : 0 < y) :
    |invFun x-invFun y| < ε ↔ |x-y| < x*y*ε := by
  rw [show invFun x-invFun y = (y-x)/(x*y) by unfold invFun; field_simp,
    abs_div,abs_sub_comm,abs_of_pos (mul_pos u v),div_lt_iff₀ (mul_pos u v),mul_comm ε]
abbrev ReciprocalRadiusCriterion := @p138_l38
theorem example_3_4_3 : ¬UniformContinuousOn invFun (Ioo 0 1) := by
  intro h
  obtain ⟨g,q,_,_,t⟩ := (proposition_3_4_6 zero_lt_one).mp h
  obtain ⟨B,k⟩ := lemma_3_3_1 t
  obtain ⟨x,m,l⟩ := invHigh B
  rw [← q m] at l
  exact l.not_ge ((le_abs_self _).trans (k _ (Ioo_subset_Icc_self m)))
abbrev ReciprocalNotUniform := example_3_4_3
theorem p139_l03 :
    (ContinuousOn invFun (Ioo 0 1) ∧ ¬UniformContinuousOn invFun (Ioo 0 1)) ∧
    (Continuous (fun x : ℝ => x^2) ∧ ¬UniformContinuous (fun x : ℝ => x^2)) :=
  ⟨⟨example_3_3_5.1,example_3_4_3⟩,p123_l118,example_3_4_2.2.2⟩
abbrev FailureWithoutCompactness := p139_l03
abbrev p122_l36 := p139_l03
abbrev PointDependentRadius := p122_l36
theorem example_3_4_10 : SlopeBound sqrt (Ici 1) (1/2) ∧ ¬ Lip sqrt (Ici 0) := by
  constructor
  · intro x hx y hy
    have u : 1 ≤ √x := by simpa using sqrt_le_sqrt (show 1 ≤ x from hx)
    have v : 1 ≤ √y := by simpa using sqrt_le_sqrt (show 1 ≤ y from hy)
    have k : |x-y| = |√x-√y| * (√x+√y) := by
      rw [← abs_of_pos (by linarith : 0 < √x+√y),← abs_mul,mul_comm,← sq_sub_sq,
        sq_sqrt (zero_le_one.trans hx),sq_sqrt (zero_le_one.trans hy)]
    rw [k]; nlinarith [mul_nonneg (abs_nonneg (√x-√y)) (show 0 ≤ √x+√y-2 by linarith)]
  · intro h
    obtain ⟨K,p,k⟩ := p141_l24_corrected h
    let t := 1/(K+1)
    have e : 0 < t := by unfold t; positivity
    have q := k (t^2) (mem_Ici.mpr (sq_nonneg t)) 0 (mem_Ici.mpr le_rfl)
    rw [sqrt_sq e.le,sqrt_zero,sub_zero,sub_zero,abs_of_pos e,abs_of_nonneg (sq_nonneg _)] at q
    have w : t*(K+1) = 1 := one_div_mul_cancel (by positivity)
    nlinarith [congrArg (fun s : ℝ => t*s) w,sq_pos_of_pos e]
abbrev SquareRootSlopeBoundary := example_3_4_10
theorem p142_l83 : Tendsto (fun x : ℝ => (√x - √0)/(x-0)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  let t := 1/(|B|+1)
  have p : 0 < t := by unfold t; positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (pow_pos p 2))] with x hx h
  have k : 0 < x := hx
  have u : √x < t := by nlinarith [sq_sqrt k.le,show x < t^2 from h]
  rw [sqrt_zero,sub_zero,sub_zero,le_div_iff₀ k]
  have v := (lt_div_iff₀ (by positivity : 0 < |B|+1)).mp u
  have w := mul_lt_mul_of_pos_right v (sqrt_pos.2 k)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) k.le,
    congrArg (fun y : ℝ => y*(|B|+1)) (sq_sqrt k.le)]
abbrev VerticalRootSecants := p142_l83

theorem exercise_3_4_1 (h : UniformContinuousOn f S) (s : A ⊆ S) : UniformContinuousOn f A := h.mono s
abbrev RestrictUniform := @exercise_3_4_1
theorem exercise_3_4_2 (e : a < b) (h : UniformContinuousOn f (Ioo a b)) :
    ∃ L, Limit (Ioo a b) f b L := boundaryLimit h (clusterIoo e ⟨e.le,le_rfl⟩)
abbrev RightExtensionLimit := @exercise_3_4_2
theorem exercise_3_4_3 (e : 0 < c) : SlopeBound invFun (Ioi c) (1/(c*c)) := by
  intro x hx y hy
  have u := e.trans (show c < x from hx)
  have v := e.trans (show c < y from hy)
  rw [show invFun x-invFun y = (y-x)/(x*y) by unfold invFun; field_simp,abs_div,abs_sub_comm,
    abs_of_pos (mul_pos u v),one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos e e) (mul_le_mul hx.le hy.le e.le u.le)
abbrev ReciprocalAwayFromZero := @exercise_3_4_3
theorem exercise_3_4_4 : ¬ Lip invFun (Ioi 0) :=
  fun h => example_3_4_3 ((proposition_3_4_8 h).mono fun _ m => m.1)
abbrev ReciprocalNotLipschitz := exercise_3_4_4

theorem overlap (ha : OrdConnected A) (hb : OrdConnected B) (m : (A ∩ B).Nonempty)
    (u : UniformContinuousOn f A) (v : UniformContinuousOn f B) : UniformContinuousOn f (A ∪ B) := by
  obtain ⟨c,a,b⟩ := m
  refine definition_3_4_1.mpr fun ε e => ?_
  obtain ⟨δ,d,l⟩ := definition_3_4_1.mp u _ (half_pos e)
  obtain ⟨η,t,r⟩ := definition_3_4_1.mp v _ (half_pos e)
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ B) (k : |x-y| < min δ η) : |f x-f y| < ε := by
    by_cases p : y ∈ A
    · exact (l x hx y p (lt_min_iff.mp k).1).trans (by linarith)
    by_cases q : x ∈ B
    · exact (r x q y hy (lt_min_iff.mp k).2).trans (by linarith)
    have w : x ≤ c ∧ c ≤ y ∨ y ≤ c ∧ c ≤ x := by
      have n₁ : ¬(x ≤ y ∧ y ≤ c) := fun h => p (ha.out hx a h)
      have n₂ : ¬(c ≤ y ∧ y ≤ x) := fun h => p (ha.out a hx h)
      have n₃ : ¬(y ≤ x ∧ x ≤ c) := fun h => q (hb.out hy b h)
      have n₄ : ¬(c ≤ x ∧ x ≤ y) := fun h => q (hb.out b hy h)
      grind
    obtain ⟨i,j⟩ := lt_min_iff.mp k
    have s := l x hx c a (by rw [abs_lt]; rcases w with w|w <;>
      constructor <;> linarith [w.1,w.2,(abs_lt.mp i).1,(abs_lt.mp i).2])
    have z := r c b y hy (by rw [abs_lt]; rcases w with w|w <;>
      constructor <;> linarith [w.1,w.2,(abs_lt.mp j).1,(abs_lt.mp j).2])
    linarith [abs_sub_le (f x) (f c) (f y)]
  refine ⟨min δ η,lt_min d t,?_⟩
  rintro x (hx|hx) y (hy|hy) k
  · exact (l x hx y hy (lt_min_iff.mp k).1).trans (by linarith)
  · exact cross x hx y hy k
  · rw [abs_sub_comm]; exact cross y hy x hx (by rwa [abs_sub_comm])
  · exact (r x hx y hy (lt_min_iff.mp k).2).trans (by linarith)
theorem p143_l03 : UniformContinuousOn sqrt (Ici 0) ∧ ¬Lip sqrt (Ici 0) := by
  have t := overlap (A := Icc 0 1) (B := Ici 1) ordConnected_Icc ordConnected_Ici
    ⟨1,⟨zero_le_one,le_rfl⟩,mem_Ici.mpr le_rfl⟩ (theorem_3_4_4 continuous_sqrt.continuousOn)
    (proposition_3_4_8 ⟨_,example_3_4_10.1⟩)
  exact ⟨t.mono (fun x m => (le_total x 1).imp_left fun k => ⟨m,k⟩),example_3_4_10.2⟩
abbrev UniformButNotLipschitz := p143_l03
open Classical in
def glue (A : Set ℝ) (f g : ℝ → ℝ) := fun x => if x ∈ A then f x else g x
theorem exercise_3_4_5_a (ha : OrdConnected A) (hb : OrdConnected B) (m : (A ∩ B).Nonempty)
    (u : UniformContinuousOn f A) (v : UniformContinuousOn g B) (q : EqOn f g (A ∩ B)) :
    UniformContinuousOn (glue A f g) (A ∪ B) := by
  refine overlap ha hb m (u.congr fun _ hx => (if_pos hx).symm) (v.congr ?_)
  intro x hx
  unfold glue; split
  · exact (q ⟨by assumption,hx⟩).symm
  rfl
abbrev GlueUniformIntervals := @exercise_3_4_5_a
theorem exercise_3_4_5_b :
    Disjoint (Iio (0:ℝ)) (Ici 0) ∧ UniformContinuousOn (fun _ => (1:ℝ)) (Iio (0:ℝ)) ∧
    UniformContinuousOn (fun _ => (0:ℝ)) (Ici (0:ℝ)) ∧
    ¬ContinuousOn (glue (Iio 0) (fun _ => 1) (fun _ => 0)) (Iio 0 ∪ Ici 0) := by
  refine ⟨Set.disjoint_left.mpr (fun _ l r => not_lt_of_ge (mem_Ici.mp r) (mem_Iio.mp l)),
    uniformContinuous_const.uniformContinuousOn,uniformContinuous_const.uniformContinuousOn,?_⟩
  have eq : glue (Iio 0) (fun _ => 1) (fun _ => 0) = jump := by funext x; simp [glue,jump]
  rw [eq,Iio_union_Ici]
  intro h
  exact p119_l67.2.2 ⟨_,punctContinuous.mp (h 0 trivial)⟩
abbrev DisjointGlueFails := exercise_3_4_5_b

end Lebl.BasicAnalysis1.Chapter03

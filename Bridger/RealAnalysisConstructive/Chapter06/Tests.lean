import Bridger.RealAnalysisConstructive.Chapter06.Waves
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05
variable {S : Set ℝ} {f F G : ℝ → ℝ} {a b c x y p d e : ℝ}

def remark_6_4_1 (S : Set ℝ) := ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ∀ d > 0,
  ∃ n P, Partition x y n P ∧ Short P n d ∧ ∀ i ≤ n, P i ∈ S

theorem p221_l11 (s : remark_6_4_1 S) (i : x ∈ S) (j : y ∈ S) (k : p ∈ Icc x y)
    (q : 0 < d) : ∃ z ∈ S, |z-p| < d := by
  obtain ⟨n,P,m,h,w⟩ := s x i y j (k.1.trans k.2) d q
  have l : ∃ t : ℕ, t ≤ n ∧ p ≤ P t := ⟨n,le_rfl,by rw [m.2.1]; exact k.2⟩
  have z := Nat.find_spec l
  refine ⟨_,w _ z.1,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr z.2)]
  cases H : Nat.find l with
  | zero => rw [m.1]; linarith [k.1]
  | succ r =>
    rw [H] at z
    have L := Nat.find_min l (show r < Nat.find l by omega)
    have W := h r z.1
    unfold stepSize at W
    linarith [lt_of_not_ge (fun t => L ⟨by omega,t⟩ : ¬ p ≤ P r)]

theorem p221_l06 (s : remark_6_4_1 S) (u : UD f F S) (h : ∀ t ∈ S, F t ≤ c)
    (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) : f y-f x ≤ c*(y-x) := by
  rcases o.eq_or_lt with rfl|l
  · simp
  by_contra! k
  have q := sub_pos.mpr l
  obtain ⟨d,r⟩ := u _ (div_pos (sub_pos.mpr k) (show 0 < 2*(y-x) by positivity))
  obtain ⟨n,P,m,t,w⟩ := s x i y j l.le d r.1
  let E := (f y-f x-c*(y-x))/(2*(y-x))
  have L (a : ℕ) (z : a ≤ n) : f (P a)-f x ≤ (c+E)*(P a-x) := by
    induction a with
    | zero => simp [m.1]
    | succ a ih =>
      have O := sub_nonneg.mpr (m.2.2 a z)
      have H := remBound r (w a (by omega)) (w _ z) (by rw [abs_of_nonneg O]; exact t a z)
      rw [abs_of_nonneg O] at H
      unfold E at *
      linarith [(abs_le.mp H).2,mul_le_mul_of_nonneg_right (h _ (w a (by omega))) O,ih (by omega)]
  have A := L n le_rfl
  rw [m.2.1,add_mul,show E*(y-x) = (f y-f x-c*(y-x))/2 by unfold E; field_simp <;> ring] at A
  linarith

theorem p221_l06_lower (s : remark_6_4_1 S) (u : UD f F S) (h : ∀ t ∈ S, c ≤ F t)
    (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) : c*(y-x) ≤ f y-f x := by
  linarith [p221_l06 s (scaleD (-1) u) (c := -c) (fun _ k => by linarith [h _ k]) i j o]

theorem proposition_6_4_2 (u : UD f F S) (i : p ∈ S) (k : 0 < F p) :
    ∃ d > 0, StrictMonoOn f (S ∩ Ioo (p-d) (p+d)) := by
  have q : 0 < F p/4 := by positivity
  obtain ⟨d,l,r⟩ := u _ q
  obtain ⟨b,t,h⟩ := proposition_6_1_11 u _ q
  refine ⟨_,lt_min (half_pos l) t,fun x X y Y o => ?_⟩
  have a := h x X.1 p i (abs_lt.mpr ⟨by linarith [X.2.1,min_le_right (d/2) b],
    by linarith [X.2.2,min_le_right (d/2) b]⟩)
  have z := r x X.1 y Y.1 o.ne' (by
    rw [abs_of_pos (sub_pos.mpr o)]
    linarith [X.2.1,Y.2.2,min_le_left (d/2) b])
  have D : 0 < dq f x y := by linarith [(abs_le.mp a).1,(abs_le.mp z).1]
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr o)).mp D)

abbrev definition_6_4_3_1 (f : ℝ → ℝ) (p : ℝ) := IsLocalMax f p
abbrev definition_6_4_3_2 (f : ℝ → ℝ) (p : ℝ) := IsLocalMin f p

def definition_6_4_3_3 (r : ℝ → ℝ → Prop) (f : ℝ → ℝ) (p : ℝ) :=
  ∃ d > 0, ∀ x ∈ Ioo (p-d) (p+d), x ≠ p → r (f x) (f p)

theorem p221_l27_counterexample (f : ℝ → ℝ) (p : ℝ) (q : 0 < d) :
    p ∈ Ioo (p-d) (p+d) ∧ ¬ f p < f p ∧ ¬ f p > f p :=
  ⟨⟨by linarith,by linarith⟩,lt_irrefl _,lt_irrefl _⟩
abbrev p221_l27_corrected := definition_6_4_3_3

theorem proposition_6_4_4 (u : UD f F (Ioo a b)) (i : p ∈ Ioo a b) (h : IsLocalExtr f p) : F p = 0 :=
  h.hasDerivAt_eq_zero ((withinD u i).hasDerivAt (isOpen_Ioo.mem_nhds i))

def definition_6_4_5 (S : Set ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0, f, g => EqOn f g S
  | n+1, f, g => ∃ h, UD f h S ∧ definition_6_4_5 S n h g

theorem exercise_6_4_5_a_hint (s : OrdConnected S) (u : UD f F S) (k : AntitoneOn F S)
    (i : p ∈ S) (j : x ∈ S) : f x ≤ f p+F p*(x-p) := by
  rcases le_total p x with o|o
  · have m := s.out i j
    linarith [theorem_6_3_2_1 ordConnected_Icc (restrictD u m)
      (fun t l => k i (m l) l.1) (left_mem_Icc.mpr o) (right_mem_Icc.mpr o) o]
  · have m := s.out j i
    linarith [theorem_6_3_2_2 ordConnected_Icc (restrictD u m)
      (fun t l => k (m l) i l.2) (left_mem_Icc.mpr o) (right_mem_Icc.mpr o) o]

theorem proposition_6_4_6_1 (s : OrdConnected S) (u : UD f F S) (v : UD F G S)
    (k : ∀ z ∈ S, G z ≤ c) (i : p ∈ S) (j : x ∈ S) :
    f x-f p-F p*(x-p) ≤ c/2*(x-p)^2 := by
  have A := subD u (scaleD (c/2) (restrictD example_6_1_5 (subset_univ S)))
  have H : AntitoneOn (fun z => F z-c/2*(2*z)) S := by
    intro a l b m o
    linarith [theorem_6_3_2_1 s v k l m o]
  linarith [exercise_6_4_5_a_hint s A H i j]

theorem proposition_6_4_6_2 (s : OrdConnected S) (u : UD f F S) (v : UD F G S)
    (k : ∀ z ∈ S, c ≤ G z) (i : p ∈ S) (j : x ∈ S) :
    c/2*(x-p)^2 ≤ f x-f p-F p*(x-p) := by
  linarith [proposition_6_4_6_1 s (scaleD (-1) u) (scaleD (-1) v) (c := -c)
    (fun z l => by linarith [k z l]) i j]

theorem corollary_6_4_7_neg (s : OrdConnected S) (u : UD f F S) (v : UD F G S)
    (k : ∀ z ∈ S, G z ≤ c) (h : c < 0) (i : p ∈ S) (j : x ∈ S) (n : x ≠ p) :
    f x < f p+F p*(x-p) := by
  linarith [proposition_6_4_6_1 s u v k i j,mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr n))]

theorem corollary_6_4_7_pos (s : OrdConnected S) (u : UD f F S) (v : UD F G S)
    (k : ∀ z ∈ S, c ≤ G z) (h : 0 < c) (i : p ∈ S) (j : x ∈ S) (n : x ≠ p) :
    f p+F p*(x-p) < f x := by
  linarith [proposition_6_4_6_2 s u v k i j,mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr n))]

theorem corollary_6_4_8_1_corrected (o : IsOpen S) (u : UD f F S) (v : UD F G S)
    (i : p ∈ S) (z : F p = 0) (h : 0 < G p) : definition_6_4_3_3 (· > ·) f p := by
  obtain ⟨d,q,k⟩ := (Metric.mem_nhds_iff (s := S ∩ {x | G p/2 < G x})).mp
    (inter_mem (o.mem_nhds i) ((((p156_l04.mp (proposition_6_1_11 v)).continuousOn).continuousAt (o.mem_nhds i)).tendsto
      (lt_mem_nhds (half_lt_self h))))
  have r : Ioo (p-d) (p+d) ⊆ S ∩ {x | G p/2 < G x} := fun x j =>
    k (by rw [Metric.mem_ball,Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [j.1],by linarith [j.2]⟩)
  have m := r.trans inter_subset_left
  refine ⟨d,q,fun x j n => ?_⟩
  simpa [z] using corollary_6_4_7_pos ordConnected_Ioo (restrictD u m) (restrictD v m)
    (fun _ l => (r l).2.le) (half_pos h) (show p ∈ Ioo (p-d) (p+d) from ⟨by linarith,by linarith⟩) j n

theorem corollary_6_4_8_2_corrected (o : IsOpen S) (u : UD f F S) (v : UD F G S)
    (i : p ∈ S) (z : F p = 0) (h : G p < 0) : definition_6_4_3_3 (· < ·) f p := by
  obtain ⟨d,q,k⟩ := corollary_6_4_8_1_corrected o (scaleD (-1) u) (scaleD (-1) v) i
    (by simp [z]) (by linarith)
  exact ⟨d,q,fun x j n => by linarith [k x j n]⟩

theorem corollary_6_4_8_1_counterexample :
    UD (fun x => x^2) (fun x => 2*x) univ ∧ UD (fun x => 2*x) (fun _ => 2) univ ∧
    (2:ℝ)*0 = 0 ∧ (0:ℝ)<2 ∧ ¬ definition_6_4_3_3 (· < ·) (fun x => x^2) 0 := by
  refine ⟨example_6_1_5,exercise_6_1_1_b 2,by norm_num,by norm_num,?_⟩
  rintro ⟨d,q,k⟩
  nlinarith [k (d/2) ⟨by linarith,by linarith⟩ (by linarith)]

theorem corollary_6_4_8_2_counterexample :
    UD (fun x => -1*x^2) (fun x => -1*(2*x)) univ ∧
    UD (fun x => -1*(2*x)) (fun _ => -1*2) univ ∧ (-1:ℝ)*(2*0) = 0 ∧ (-1:ℝ)*2 < 0 ∧
    ¬ definition_6_4_3_3 (· > ·) (fun x => -1*x^2) 0 := by
  refine ⟨scaleD _ example_6_1_5,scaleD _ (exercise_6_1_1_b 2),by norm_num,by norm_num,?_⟩
  rintro ⟨d,q,k⟩
  nlinarith [k (d/2) ⟨by linarith,by linarith⟩ (by linarith)]

theorem exercise_6_4_1 (u : UD f F S) (m : S ⊆ Icc a b) : UC f S := by
  obtain ⟨_,_,k⟩ := p193_l33 (proposition_6_1_11 u) m
  exact proposition_6_1_13 u k

theorem exercise_6_4_2 (u : UD f F (Ioi a)) (l : Tendsto f atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  obtain ⟨d,q,k⟩ := proposition_6_1_3.1.mpr u _ (half_pos p)
  have L := ((l.comp (tendsto_atTop_add_const_right atTop (d/2) tendsto_id)).sub l).div_const (d/2)
  rw [sub_self,zero_div] at L
  filter_upwards [Metric.tendsto_nhds.mp L _ (half_pos p),eventually_gt_atTop a] with x h i
  have z := k x i (d/2) (show a < x+d/2 by linarith) (half_pos q).ne'
    (by rw [abs_of_pos (half_pos q)]; exact half_lt_self q)
  simp only [Real.dist_eq,Function.comp_apply,id_eq,sub_zero] at h ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h).1,(abs_le.mp z).2],
    by linarith [(abs_lt.mp h).2,(abs_le.mp z).1]⟩

theorem exercise_6_4_3 (u : UD f F (Ioo a b)) (i : c ∈ Ioo a b) (h : 0 < d)
    (l : ∀ x ∈ Ioo (c-d) c, 0 < F x) (r : ∀ x ∈ Ioo c (c+d), F x < 0) :
    IsLocalMax f c := by
  have D (x) (k : x ∈ Ioo a b) := (withinD u k).hasDerivAt (isOpen_Ioo.mem_nhds k)
  filter_upwards [isOpen_Ioo.mem_nhds i,Ioo_mem_nhds (show c-d < c by linarith)
    (show c < c+d by linarith)] with x j w
  rcases lt_trichotomy x c with o|o|o
  · obtain ⟨z,k,t⟩ := exists_hasDerivAt_eq_slope f F o
      ((continuousD u).mono (ordConnected_Ioo.out j i))
      (fun _ m => D _ (ordConnected_Ioo.out j i (Ioo_subset_Icc_self m)))
    have H := (lt_div_iff₀ (sub_pos.mpr o)).mp ((l z ⟨w.1.trans k.1,k.2⟩).trans_eq t)
    linarith
  · exact le_of_eq (congrArg f o)
  · obtain ⟨z,k,t⟩ := exists_hasDerivAt_eq_slope f F o
      ((continuousD u).mono (ordConnected_Ioo.out i j))
      (fun _ m => D _ (ordConnected_Ioo.out i j (Ioo_subset_Icc_self m)))
    have A := r z ⟨k.1,k.2.trans w.2⟩
    rw [t,div_neg_iff] at A
    rcases A with A|A <;> linarith [A.1,A.2]

theorem exercise_6_4_4 : UD (fun _ => 0) (fun _ => 0) (Icc (-1) 1) ∧
    IsLocalMax (fun _ : ℝ => (0:ℝ)) 0 ∧ ¬ ∃ d > (0:ℝ),
      (∀ _ ∈ Ioo (-d) 0, (0:ℝ)<0) ∧ (∀ _ ∈ Ioo 0 d, (0:ℝ)<0) := by
  refine ⟨restrictD (exercise_6_1_1_a _) (subset_univ _),Eventually.of_forall (fun _ => le_rfl),?_⟩
  rintro ⟨d,q,h,_⟩
  exact lt_irrefl _ (h (-d/2) ⟨by linarith,by linarith⟩)

abbrev FineChains := @remark_6_4_1
abbrev ChainDensity := @p221_l11
abbrev ChainBoundedChange := @p221_l06
abbrev LocalPositiveSlope := @proposition_6_4_2
abbrev LocalMaximum := @definition_6_4_3_1
abbrev LocalMinimum := @definition_6_4_3_2
abbrev StrictExtrema := @definition_6_4_3_3
abbrev StrictCenterFailure := @p221_l27_counterexample
abbrev DeletedStrictExtrema := @p221_l27_corrected
abbrev InteriorExtremumSlope := @proposition_6_4_4
abbrev IteratedUniformDerivative := @definition_6_4_5
abbrev TangentByBoundedChange := @exercise_6_4_5_a_hint
abbrev QuadraticUpper := @proposition_6_4_6_1
abbrev QuadraticLower := @proposition_6_4_6_2
abbrev StrictUpperTangent := @corollary_6_4_7_neg
abbrev StrictLowerTangent := @corollary_6_4_7_pos
abbrev PositiveCurvatureMinimum := @corollary_6_4_8_1_corrected
abbrev NegativeCurvatureMaximum := @corollary_6_4_8_2_corrected
abbrev UpwardParabola := @corollary_6_4_8_1_counterexample
abbrev DownwardParabola := @corollary_6_4_8_2_counterexample
abbrev FiniteDomainGeneralization := @exercise_6_4_1
abbrev VanishingSlopeAtInfinity := @exercise_6_4_2
abbrev FirstDerivativeMaximum := @exercise_6_4_3
abbrev PlateauMaximum := @exercise_6_4_4

abbrev ChainLowerBound := @p221_l06_lower

end
end Bridger.RealAnalysisConstructive.Chapter06

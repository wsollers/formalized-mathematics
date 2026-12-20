import Lebl.BasicAnalysis1.Chapter05.Continuity

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set
open scoped NNReal
variable {a b M : ℝ} {f g : ℝ → ℝ}

theorem exercise_5_2_4 (e : a < b) (h : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, area f a b = f c*(b-a) := by
  obtain ⟨x,hx,i⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e.le) h
  obtain ⟨y,hy,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e.le) h
  obtain ⟨l,r⟩ := proposition_5_1_10 (lemma_5_2_7 e.le h) (m := f x) (M := f y)
    fun z hz => ⟨i hz,j hz⟩
  obtain ⟨z,hz,t⟩ := isPreconnected_Icc.intermediate_value hx hy h
    (show area f a b/(b-a) ∈ Icc (f x) (f y) from
      ⟨(le_div_iff₀ (sub_pos.mpr e)).mpr l,(div_le_iff₀ (sub_pos.mpr e)).mpr r⟩)
  exact ⟨z,hz,(div_eq_iff (sub_pos.mpr e).ne').mp t.symm⟩
abbrev IntegralMeanValue := @exercise_5_2_4

theorem exercise_5_2_5 (e : a < b) (h : ContinuousOn f (Icc a b))
    (n : ∀ x ∈ Icc a b, 0 ≤ f x) (k : area f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra t
  rw [continuousBridge e.le h] at k
  exact (intervalIntegral.integral_pos e h (fun y hy => n y (Ioc_subset_Icc_self hy))
    ⟨x,hx,lt_of_le_of_ne (n x hx) (Ne.symm t)⟩).ne k.symm
abbrev NonnegativeZeroIntegral := @exercise_5_2_5

theorem exercise_5_2_6 (e : a < b) (h : ContinuousOn f (Icc a b)) (k : area f a b = 0) :
    ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨c,i,j⟩ := exercise_5_2_4 e h
  exact ⟨c,i,(mul_eq_zero.mp (j.symm.trans k)).resolve_right (sub_pos.mpr e).ne'⟩
abbrev ZeroMeanRoot := @exercise_5_2_6

theorem exercise_5_2_7 (e : a < b) (h : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b))
    (w : area f a b = area g a b) : ∃ x ∈ Icc a b, f x = g x := by
  obtain ⟨x,i,j⟩ := exercise_5_2_6 e (h.sub k)
    (((lemma_5_2_7 e.le h).sub (lemma_5_2_7 e.le k)).2.trans (sub_eq_zero.mpr w))
  exact ⟨x,i,sub_eq_zero.mp j⟩
abbrev EqualIntegralsCoincideSomewhere := @exercise_5_2_7

theorem absoluteBound (h : Bd f a b) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, |f x| ≤ K := by
  obtain ⟨m,M,t⟩ := h
  refine ⟨|m|+|M|+1,by positivity,fun x hx => abs_le.mpr ?_⟩
  obtain ⟨i,j⟩ := t x hx
  constructor <;> linarith [le_abs_self M,neg_le_abs m,abs_nonneg m,abs_nonneg M]

theorem RI.mono (h : RI f a b) (k : RI g a b) (t : ∀ x ∈ Icc a b, f x ≤ g x) :
    area f a b ≤ area g a b := (proposition_5_2_6 h.1 h.2.1 k.2.1 t).2.2 h k

theorem exercise_5_2_15 (h : RI f a b) :
    RI (fun x => |f x|) a b ∧ |area f a b| ≤ area (fun x => |f x|) a b := by
  let g := fun x => |f x|
  obtain ⟨K,_,w⟩ := absoluteBound h.2.1
  have t : Bd g a b := ⟨0,K,fun x hx => ⟨abs_nonneg _,w x hx⟩⟩
  have k : RI g a b := by
    refine integrableOfSmallGaps t fun ε u => ?_
    obtain ⟨p,i,j,_,_⟩ := simultaneous h.1 h.2.1 h.2.1 (half_pos u)
    refine ⟨p,lt_of_le_of_lt ?_ (show p.U f-p.L f < ε by linarith [h.2.2])⟩
    rw [(p182_l03 p (f := g)).2,(p182_l03 p (f := f)).2]
    apply Part.mono; apply Part.test
    intro x y l e r
    apply oscillation e.le (t.sub l r)
    intro s hs z hz
    have m := (h.2.1.sub l r).localBounds
    apply (abs_sub_abs_le_abs_sub (f s) (f z)).trans
    rw [abs_le]; constructor <;> linarith [(m s hs).1,(m s hs).2,(m z hz).1,(m z hz).2]
  have i := exercise_5_2_1 h
  have j := i.1.mono k fun x _ => neg_le_abs _
  rw [i.2] at j
  exact ⟨k,abs_le.mpr ⟨by linarith,h.mono k fun _ _ => le_abs_self _⟩⟩
abbrev AbsoluteValuePreservesIntegrability := @exercise_5_2_15

theorem exercise_5_2_10 (e : a ≤ b) (h : Bd f a b) (k : FiniteDiscontinuities f a b) :
    Bd (fun x => |f x|) a b ∧ FiniteDiscontinuities (fun x => |f x|) a b ∧
    RI (fun x => |f x|) a b ∧ |area f a b| ≤ area (fun x => |f x|) a b := by
  have i := exercise_5_2_15 (theorem_5_2_9 e h k)
  exact ⟨i.1.2.1,Set.Finite.subset k (fun _ hx => ⟨hx.1,fun t => hx.2 t.abs⟩),i⟩
abbrev AbsoluteValueFiniteExceptions := @exercise_5_2_10

theorem exercise_5_2_17 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) {K : ℝ≥0}
    (l : LipschitzWith K g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      |area (fun t => g (t-x)*f t) a b - area (fun t => g (t-y)*f t) a b| ≤ C*|x-y| := by
  obtain ⟨M,i,j⟩ := absoluteBound (compactBounds e h)
  have w (x : ℝ) := lemma_5_2_7 e ((l.continuous.comp
    (continuous_id.sub continuous_const : Continuous fun t : ℝ => t-x)).continuousOn.mul h)
  refine ⟨K*M*(b-a),mul_nonneg (by positivity) (sub_nonneg.mpr e),fun x y => ?_⟩
  have q := (w x).sub (w y)
  simp only [Pi.mul_def,Function.comp_def,id_eq,Pi.sub_def] at q
  rw [← q.2,show (K:ℝ)*M*(b-a)*|x-y| = K*|x-y| * M*(b-a) by ring]
  apply p185_l74 q.1
  intro t ht
  rw [← sub_mul,abs_mul]
  have r := l.dist_le_mul (t-x) (t-y)
  rw [Real.dist_eq,Real.dist_eq,show t-x-(t-y) = -(x-y) by ring,abs_neg] at r
  exact mul_le_mul r (j t ht) (abs_nonneg _) (by positivity)
abbrev TranslateKernelSlopeBound := @exercise_5_2_17

end Lebl.BasicAnalysis1.Chapter05

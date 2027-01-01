import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Integrals
import Lebl.BasicAnalysis2.Chapter09.OpenRectangle
import Lebl.BasicAnalysis2.Chapter10.Calculations
import Lebl.BasicAnalysis2.Chapter10.Slices

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Set Filter MeasureTheory Lebl.BasicAnalysis1 Chapter05 Chapter06
open Lebl.BasicAnalysis2.Chapter09
open scoped Topology

variable {a b c d y : ℝ} {f : ℝ → ℝ → ℝ}

abbrev p273_l125 := @p065_l07
abbrev IntegralWithParameter := @p273_l125

theorem p273_l132 :
    (∀ y, RI (fun _ => pin y) 0 1) ∧
      ¬ContinuousOn (SliceIntegral 0 1 (fun _ => pin)) (Icc 0 1) := by
  have k : SliceIntegral 0 1 (fun _ => pin) = pin := funext fun y => by
    simpa [SliceIntegral,p065_l07] using (example_5_1_11 zero_le_one (pin y)).2
  rw [k]
  exact ⟨fun y => (example_5_1_11 zero_le_one (pin y)).1,
    fun h => pinJump (h _ (left_mem_Icc.mpr zero_le_one))⟩
abbrev IntegrableSlicesWithoutParameterContinuity := p273_l132

theorem p273_l133 :
    ¬ContinuousOn (fun z : ℝ × ℝ => pin z.1) (Icc 0 1 ×ˢ Icc 0 1) ∧
    RI pin 0 1 ∧ Continuous (SliceIntegral 0 1 (fun x _ : ℝ => pin x)) := by
  refine ⟨fun h => ?_,(flat zero_le_one 0 (f := pin) (fun x hx => if_neg hx.1.ne')).1,
    continuous_const⟩
  have k := h.comp (f := fun x : ℝ => (x,0)) (s := Icc 0 1) (by fun_prop)
    (fun _ hx => ⟨hx,left_mem_Icc.mpr zero_le_one⟩)
  exact pinJump (k _ (left_mem_Icc.mpr zero_le_one))
abbrev JointContinuityNotNecessary := p273_l133

abbrev proposition_B_2_1 := @p065_l13
abbrev ContinuityOfParameterIntegrals := @proposition_B_2_1

theorem p274_l77 (p : a ≤ b) (w : Icc c d ∈ 𝓝 y)
    (h : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    ContinuousAt (SliceIntegral a b f) y :=
  (p065_l13 p h).continuousAt w
abbrev LocalClosedParameterInterval := @p274_l77

abbrev p274_l79 := @Chapter07.trimmedContinuous
abbrev AllRealParameters := @p274_l79

theorem exercise_B_2_1 (p : a < b)
    (h : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ Ioo c d))
    {M : ℝ} (m : 0 ≤ M) (w : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo c d, |f x t| ≤ M) :
    (∀ t ∈ Ioo c d, RI (fun x => trim a b f x t) a b) ∧
    ContinuousOn (SliceIntegral a b (trim a b f)) (Ioo c d) := by
  have k := Chapter07.exercise_7_5_18 (F := fun z : ℝ × Ioo c d => f z.1 z.2.val) p
    (h.comp (f := fun z : ℝ × Ioo c d => (z.1,z.2.val)) (by fun_prop)
      (fun z hz => ⟨hz.1,z.2.property⟩)) m (fun x hx t => w x hx _ t.property)
  exact ⟨fun t ht => k.1 ⟨t,ht⟩,continuousOn_iff_continuous_restrict.mpr k.2⟩
abbrev BoundedOpenRectangleContinuity := @exercise_B_2_1

theorem p274_l89 (p : a < b)
    (h : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ Ioo c d)) :
    ∀ᶠ n in atTop, ContinuousOn
      (SliceIntegral (a+Chapter02.reciprocal n) (b-Chapter02.reciprocal n) f) (Ioo c d) := by
  filter_upwards [Chapter02.example_2_1_4.eventually
    (gt_mem_nhds (half_pos (sub_pos.mpr p)))] with n hn
  refine p065_l13 (by linarith) (h.mono ?_)
  exact fun z hz => ⟨⟨by linarith [hz.1.1,recPos n],by linarith [hz.1.2,recPos n]⟩,hz.2⟩
abbrev InteriorCutoffContinuity := @p274_l89

open Lebl.BasicAnalysis2.Chapter10 (Grid Code Block DarbouxSum BadMiddle Riemann RInt cube X L U half)

/-- A function between zero and one that vanishes off a middle segment is Riemann integrable. -/
theorem thinSegment {F : X (Fin 2) → ℝ} (p : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (v : ∀ x, x 0 ≠ 1/2 → F x = 0) :
    Riemann (cube (Fin 2)) F ∧ RInt (cube (Fin 2)) F = 0 := by
  have n : volume {x : X (Fin 2) | x 0 = 1/2} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 2 => volume) 0 (1/2)
  have low (P) : L (cube (Fin 2)) F P = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    rcases eq_or_ne (volume.real (Block (cube (Fin 2)) P d)) 0 with e|e
    · rw [e,mul_zero]
    suffices h : ∃ x ∈ Block (cube (Fin 2)) P d, x 0 ≠ 1/2 by
      obtain ⟨x,hx,n⟩ := h
      have l : IsLeast (F '' Block (cube (Fin 2)) P d) 0 :=
        ⟨⟨x,hx,v x n⟩,by rintro _ ⟨y,_,rfl⟩; exact (p y).1⟩
      rw [l.csInf_eq,zero_mul]
    by_contra! h
    exact e (by rw [Measure.real,measure_mono_null (fun x hx => h x hx) n,ENNReal.toReal_zero])
  have nonneg (P) : 0 ≤ U (cube (Fin 2)) F P := Finset.sum_nonneg fun d _ =>
    mul_nonneg (Real.sSup_nonneg (by rintro _ ⟨y,_,rfl⟩; exact (p y).1)) measureReal_nonneg
  have high {e : ℝ} (h : 0 < e) : ∃ P, U (cube (Fin 2)) F P ≤ 2*e := by
    let P : Grid (Fin 2) := {(0,1/2-e),(0,1/2+e)}
    let D : Code P := fun w => decide (1/2 < w.val.2)
    refine ⟨P,?_⟩
    have m : U (cube (Fin 2)) F P = sSup (F '' Block (cube (Fin 2)) P D) *
        volume.real (Block (cube (Fin 2)) P D) := by
      refine Finset.sum_eq_single D (fun d _ n => ?_) (by simp)
      have z : sSup (F '' Block (cube (Fin 2)) P d) = 0 := by
        refine le_antisymm (Real.sSup_nonpos ?_) (Real.sSup_nonneg ?_) <;> rintro _ ⟨y,hy,rfl⟩
        · refine (v y fun c => n (funext fun ⟨w,hw⟩ => ?_)).le
          have k := hy.2 ⟨w,hw⟩
          simp only [P,Finset.mem_insert,Finset.mem_singleton] at hw
          rcases hw with rfl|rfl <;> cases u : d _ <;>
            simp only [half,u,c,D,if_true,if_false,Bool.false_eq_true] at k ⊢ <;> simp <;> linarith
        · exact (p y).1
      rw [z,zero_mul]
    rw [m]
    have s : Block (cube (Fin 2)) P D ⊆ Icc ![1/2-e,0] ![1/2+e,1] := by
      intro y hy
      have l := hy.2 ⟨(0,1/2-e),by simp [P]⟩
      have r := hy.2 ⟨(0,1/2+e),by simp [P]⟩
      simp [half,D,h,h.le,not_lt.mpr] at l r
      constructor <;> intro i <;> fin_cases i
      · simpa using l
      · simpa using hy.1.1 1
      · simpa using r
      · simpa using hy.1.2 1
    have q : volume.real (Icc ![1/2-e,0] ![1/2+e,1]) = 2*e := by
      rw [Measure.real,Real.volume_Icc_pi]
      simp [Fin.prod_univ_two]; ring_nf; simp [h.le]
    calc _ ≤ 1*volume.real (Block (cube (Fin 2)) P D) :=
          mul_le_mul_of_nonneg_right (Real.sSup_le (by rintro _ ⟨y,_,rfl⟩; exact (p y).2) zero_le_one)
            measureReal_nonneg
      _ ≤ 2*e := by
          rw [one_mul,← q]
          exact measureReal_mono s (by simp [Real.volume_Icc_pi])
  have a : sSup (range (L (cube (Fin 2)) F)) = 0 := by simp [funext low,range_const]
  have b : sInf (range (U (cube (Fin 2)) F)) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun e h => ?_)
      (Real.sInf_nonneg (forall_mem_range.mpr nonneg))
    obtain ⟨P,k⟩ := high (half_pos h)
    exact (csInf_le ⟨0,forall_mem_range.mpr nonneg⟩ (mem_range_self P)).trans (by linarith)
  exact ⟨⟨isCompact_Icc,⟨1,zero_le_one,fun x _ => abs_le.mpr ⟨by linarith [(p x).1],(p x).2⟩⟩,
    a.trans b.symm⟩,a⟩

theorem p274_l109 :
    let F : X (Fin 2) → ℝ := fun x => BadMiddle (x 0) (x 1)
    (Riemann (cube (Fin 2)) F ∧ RInt (cube (Fin 2)) F = 0) ∧
    (∀ y, Has (fun x => BadMiddle x y) 0 1 0) ∧
    Has (fun y => area (fun x => BadMiddle x y) 0 1) 0 1 0 ∧
    ¬RI (BadMiddle (1/2)) 0 1 ∧ ∀ x : ℝ, x ≠ 1/2 → Has (BadMiddle x) 0 1 0 := by
  have off {x : ℝ} (h : x ≠ 1/2) (y) : BadMiddle x y = 0 := if_neg fun u => h u.1
  have z : Has (fun _ => 0) 0 1 0 := by simpa using example_5_1_11 zero_le_one 0
  have row (y : ℝ) : Has (fun x => BadMiddle x y) 0 1 0 := by
    have h := proposition_5_2_10 (g := fun x => BadMiddle x y) z.1 (finite_singleton (1/2:ℝ))
      (fun x hx => (off hx.2 y).symm)
    rwa [z.2] at h
  refine ⟨thinSegment (fun x => ?_) (fun x h => off h _),row,?_,?_,fun x h => ?_⟩
  · unfold BadMiddle Lebl.BasicAnalysis2.Chapter10.p103_l31; split <;> norm_num
  · simp_rw [(row _).2]; exact z
  · have e : BadMiddle (1/2) = dirichlet := by
      funext y; by_cases h : y ∈ Chapter03.rationals <;>
        simp [BadMiddle,Lebl.BasicAnalysis2.Chapter10.p103_l31,dirichlet,Irrational,
          Chapter03.rationals] at h ⊢ <;> grind
    rw [e]; exact example_5_1_4.2.2.2
  · rwa [funext (off h)]
abbrev JointRiemannIntegralWithUndefinedSlice := p274_l109
abbrev p274_l114 := @Lebl.BasicAnalysis2.Chapter10.p103_l11
abbrev ProperNestedIntegralBridge := @p274_l114

theorem theorem_B_2_2 (p : a ≤ b) (q : c ≤ d)
    (h : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∀ t ∈ Icc c d, RI (fun x => f x t) a b) ∧
    (∀ x ∈ Icc a b, RI (f x) c d) ∧
    RI (SliceIntegral a b f) c d ∧ RI (SliceIntegral c d (fun y x => f x y)) a b ∧
    area (SliceIntegral a b f) c d = area (SliceIntegral c d (fun y x => f x y)) a b := by
  have s : ContinuousOn (Function.uncurry (fun y x => f x y)) (Icc c d ×ˢ Icc a b) :=
    h.comp (f := Prod.swap) continuous_swap.continuousOn (fun _ hz => ⟨hz.2,hz.1⟩)
  obtain ⟨A,B,C⟩ := p274_l114 p q h
  obtain ⟨D,E,F⟩ := p274_l114 q p s
  refine ⟨A,D,B,E,C.trans (Eq.trans ?_ F.symm)⟩
  have i : Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simpa only [intervalIntegral.integral_of_le p, intervalIntegral.integral_of_le q,
    integral_Icc_eq_integral_Ioc] using (integral_integral_swap i).symm
abbrev RiemannFubini := @theorem_B_2_2

def rightPoint (a w : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => a
  | n+1, x => if x ≤ a+n*w then rightPoint a w n x else a+(n+1:ℝ)*w

def p275_l05 (a b : ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) (x t : ℝ) :=
  f (rightPoint a ((b-a)/n) n x) t
abbrev RightStepSample := p275_l05

private theorem sampleFacts (a w : ℝ) (hw : 0 ≤ w) (n : ℕ) (u : ℝ → ℝ) :
    (∀ x ∈ Icc a (a+n*w), rightPoint a w n x ∈ Icc x (a+n*w) ∧
      rightPoint a w n x - x ≤ w) ∧
    Has (fun x => u (rightPoint a w n x)) a (a+n*w)
      (∑ i ∈ Finset.range n, u (a+(i+1:ℝ)*w)*w) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,rightPoint,Finset.range_zero,Finset.sum_empty]
    refine ⟨fun x hx => ⟨⟨hx.2,le_rfl⟩,by linarith [hx.1]⟩,?_⟩
    simpa using example_5_1_11 (le_refl a) (u a)
  | succ n ih =>
    rw [Nat.cast_succ,Finset.sum_range_succ]
    have e : a+n*w ≤ a+(n+1:ℝ)*w := by linarith
    constructor
    · intro x hx
      by_cases t : x ≤ a+n*w
      · rw [rightPoint,if_pos t]
        obtain ⟨⟨l,r⟩,j⟩ := ih.1 x ⟨hx.1,t⟩
        exact ⟨⟨l,r.trans e⟩,j⟩
      · rw [rightPoint,if_neg t]
        exact ⟨⟨hx.2,le_rfl⟩,by linarith⟩
    have v := p188_l43 ih.2.1 (g := fun x => u (rightPoint a w (n+1) x))
      (fun x hx => by dsimp only; conv_rhs => rw [rightPoint, if_pos hx.2])
    rw [ih.2.2] at v
    have z := flat e (u (a+(n+1:ℝ)*w)) (f := fun x => u (rightPoint a w (n+1) x))
      (fun x hx => by rw [rightPoint,if_neg hx.1.not_ge])
    rw [show a+(n+1:ℝ)*w-(a+n*w) = w by ring] at z
    exact v.join z

theorem p275_l20 (p : a ≤ b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    (∀ x ∈ Icc a b, rightPoint a ((b-a)/n) n x ∈ Icc x b ∧
      rightPoint a ((b-a)/n) n x - x ≤ (b-a)/n) ∧
    Has (fun x => p275_l05 a b f n x t) a b
      (∑ i ∈ Finset.range n, f (a+(i+1:ℝ)*((b-a)/n)) t * ((b-a)/n)) := by
  have l : (0:ℝ) < n := by exact_mod_cast hn
  have k := sampleFacts a ((b-a)/n) (div_nonneg (sub_nonneg.mpr p) l.le) n (fun x => f x t)
  rw [mul_div_cancel₀ _ l.ne',show a+(b-a) = b by ring] at k
  exact k
abbrev AreaOfRightStepSample := @p275_l20

theorem p275_l63 (p : a ≤ b) (h : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    UC (fun n => SliceIntegral a b (p275_l05 a b f n)) (SliceIntegral a b f) (Icc c d) := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨η,i,j⟩ := smallProduct (b-a) he
  obtain ⟨δ,r,s⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h) η i
  obtain ⟨N,w⟩ := eventually_atTop.1 ((tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually
    (gt_mem_nhds r))
  refine ⟨max N 1,fun n hn t ht => ?_⟩
  obtain ⟨l,k⟩ := p275_l20 p (show 0 < n from le_of_max_le_right hn) f t
  have u := k.1.sub (lemma_5_2_7 p (h.comp (f := fun x => (x,t)) (by fun_prop)
    (fun _ hx => ⟨hx,ht⟩)))
  unfold SliceIntegral p065_l07
  simp only [Function.comp_def,Function.uncurry_apply_pair] at u
  rw [← u.2]
  refine lt_of_le_of_lt (p185_l74 u.1 (M := η) ?_) (by rwa [mul_comm])
  intro x hx
  obtain ⟨⟨l₁,l₂⟩,l₃⟩ := l x hx
  have z : dist (rightPoint a ((b-a)/n) n x,t) (x,t) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l₁)]
    exact max_lt (l₃.trans_lt (w n (le_of_max_le_left hn))) r
  simpa only [Real.dist_eq,p275_l05,Function.uncurry_apply_pair] using
    (s _ ⟨⟨hx.1.trans l₁,l₂⟩,ht⟩ _ ⟨hx,ht⟩ z).le
abbrev UniformIntegralOfRightSamples := @p275_l63

theorem p275_l139 (p : a ≤ b) {g : ℝ → ℝ} (h : ContinuousOn g (Icc a b)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      g (a+(i+1:ℝ)*((b-a)/n)) * ((b-a)/n)) atTop (𝓝 (area g a b)) := by
  have t := p275_l63 (c := 0) (d := 1) (f := fun x _ => g x) p
    (h.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have k := proposition_6_1_7 t 0 (left_mem_Icc.mpr zero_le_one)
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (p275_l20 p hn (fun x _ => g x) 0).2.2
abbrev RightRuleForContinuousSections := @p275_l139

def middleRow (x t : ℝ) := Lebl.BasicAnalysis2.Chapter10.BadMiddle t x

theorem exercise_B_2_2 :
    (∀ x, Has (middleRow x) 0 1 0) ∧ Has (fun x => area (middleRow x) 0 1) 0 1 0 ∧
    ¬RI (fun x => middleRow x (1/2)) 0 1 ∧
    ∀ t : ℝ, t ≠ 1/2 → Has (fun x => middleRow x t) 0 1 0 :=
  p274_l109.2
abbrev RationalMiddleRowObstruction := exercise_B_2_2

abbrev exercise_B_2_3 := Lebl.BasicAnalysis2.Chapter10.exercise_10_2_6
abbrev OppositeQuarterPiImproperLimits := exercise_B_2_3

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB

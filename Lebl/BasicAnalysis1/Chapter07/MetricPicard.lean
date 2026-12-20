import Lebl.BasicAnalysis1.Chapter07.Contractions
import Lebl.BasicAnalysis1.Chapter07.Images
import Lebl.BasicAnalysis1.Chapter06.Iterations
import Lebl.BasicAnalysis1.Chapter06.Blowup

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric Chapter06
open scoped Topology
variable {F : Law} {J : Set ℝ} {a b c d e h y r M L : ℝ}

theorem p297_l24 (a b : ℝ) :
    CompleteSpace (Segment a b) ∧
    (∀ f g : Segment a b, dist f g = ⨆ x, |f x-g x|) ∧
    ∀ u : ℕ → Segment a b, ∀ g, SeqLim u g ↔ TendstoUniformly (fun n t => u n t) g atTop :=
  ⟨proposition_7_4_5 a b,fun f g => ((example_7_1_8 a b).2 f g).1,example_7_3_7⟩
abbrev UniformPathSpace := p297_l24 -- 297:24-39 Continuous real paths on the time segment form a complete space for uniform convergence.

abbrev p297_l40 := Chapter06.Solves
abbrev DifferentialInitialData := p297_l40 -- 297:40-47 Solutions stay in the prescribed range, take the initial value and differentiate along their graph.

theorem p297_l48 : Solves Prod.snd univ univ 0 1 Real.exp ∧
    Solves (fun z => -2*z.1*z.2) univ univ 0 1 (fun x => Real.exp (-(x^2))) := by
  refine ⟨⟨fun _ _ => trivial,Real.exp_zero,fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt⟩,
    fun _ _ => trivial,by simp,fun x _ => ?_⟩
  apply HasDerivAt.hasDerivWithinAt
  convert! ((hasDerivAt_id' x).fun_pow 2).neg.exp using 1
  simp [along]; ring
abbrev ExponentialAndGaussian := p297_l48 -- 297:48-50 Both linear laws have explicit global solutions normalized at zero.

theorem p297_l51 : Continuous squareLaw ∧ Solves squareLaw (Iio 1) univ 0 1 pole ∧
    Tendsto pole (𝓝[<] 1) atTop :=
  ⟨by unfold squareLaw; fun_prop,example_6_3_4.1,p251_l11.1⟩
abbrev FiniteTimeEscape := p297_l51 -- 297:51-57 The globally defined square law admits a solution escaping to infinity at time one.

theorem p298_l03 (i : c ∈ Icc a b) (k : ContinuousOn F (Icc a b ×ˢ J)) {f : ℝ → ℝ}
    (t : ContinuousOn f (Icc a b)) (u : MapsTo f (Icc a b) J) :
    Solves F (Icc a b) J c y f ↔ EqOn f (advance F c y f) (Icc a b) :=
  ⟨p247_l36 ordConnected_Icc i k,p249_l59 i k t u⟩
abbrev IntegralAndDifferentialProblems := @p298_l03 -- 298:3-15 On continuous admissible paths the integral equation and the initial value problem are equivalent.

def p298_l47 (a b : ℝ) (J : Set ℝ) : Set (Segment a b) := {f | ∀ t, f t ∈ J}
abbrev AdmissiblePaths := p298_l47 -- 298:47-56 Require every value of a continuous path to lie in the vertical interval.

theorem exercise_7_6_1 (a b : ℝ) (k : IsClosed J) : IsClosed (AdmissiblePaths a b J) := by
  have e : AdmissiblePaths a b J = ⋂ t : Icc a b, (fun f : Segment a b => f t) ⁻¹' J := by
    ext f; simp [AdmissiblePaths,p298_l47]
  rw [e]; exact isClosed_iInter fun t => k.preimage (exercise_7_5_11_b t)
abbrev ClosedPathConstraint := @exercise_7_6_1 -- 299:73-81 The range condition is an intersection of closed evaluation preimages.

theorem p298_l57 (a b : ℝ) (k : IsClosed J) : CompleteSpace (AdmissiblePaths a b J) :=
  proposition_7_4_6 (exercise_7_6_1 a b k)
abbrev CompleteConstrainedPaths := @p298_l57 -- 298:57-61 A closed value constraint leaves a complete path subspace.

theorem exercise_7_6_2 (i : c ∈ Icc a b) (k : ContinuousOn F (Icc a b ×ˢ J))
    {f : ℝ → ℝ} (t : ContinuousOn f (Icc a b)) (u : MapsTo f (Icc a b) J) (y : ℝ) :
    ContinuousOn (along F f) (Icc a b) ∧
    (∀ x ∈ Icc a b, Chapter05.RI (along F f) (min c x) (max c x)) ∧
    ContinuousOn (advance F c y f) (Icc a b) := by
  have v := exercise_6_3_1 k t u
  exact ⟨v,fun x hx => Chapter05.lemma_5_2_7 (min_le_max ..)
    (v.mono (Icc_subset_Icc (le_min i.1 hx.1) (max_le i.2 hx.2))),
    HasDerivWithinAt.continuousOn (stepD i k t u)⟩
abbrev PicardOperatorDefined := @exercise_7_6_2 -- 299:82-91 Graph continuity gives integrability in either orientation and continuity of the new path.

abbrev p298_l39 := @Chapter06.p247_l66
abbrev PicardTimeAndRatio := @p298_l39 -- 298:39-47 The prescribed minimum gives positive duration, displacement control and a strict contraction factor.

section
local notation "H" => GuaranteedRadius r M L
local notation "W" => win c H
local notation "A" => AdmissiblePaths (c-H) (c+H) J
local notation "q" => ContractionRatio r M L
variable (B : PicardBox F J c y r M L)

def pathExt (u : A) : ℝ → ℝ := stretch (B.center.1.trans B.center.2) u.val

theorem pathCont (u : A) : ContinuousOn (pathExt B u) W := (stretchCont _ u.val).continuousOn
theorem pathIn (u : A) : MapsTo (pathExt B u) W J :=
  fun _ _ => u.property (projIcc _ _ (B.center.1.trans B.center.2) _)

def p298_l62 (u : A) : A :=
  ⟨⟨fun x => advance F c y (pathExt B u) x,
    continuousOn_iff_continuous_restrict.mp (p248_l11 B (pathCont B u) (pathIn B u)).1⟩,
   fun t => B.incl (winIff.mpr (((p248_l11 B (pathCont B u) (pathIn B u)).2 t t.property).2))⟩
abbrev PicardSelfMap := @p298_l62 -- 298:62-299:5 Integrate on the allowed window; displacement from the initial value remains within the range margin.

theorem p299_l06 : q < 1 ∧ Slope (p298_l62 B) q := by
  refine ⟨B.qRange.2,fun u v => ?_⟩
  have n : supN W (fun t => pathExt B u t-pathExt B v t) ≤ dist u v := by
    refine normLe dist_nonneg fun t _ => ?_
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := u.val) (g := v.val)
      (projIcc _ _ (B.center.1.trans B.center.2) t)
  refine (ContinuousMap.dist_le (mul_nonneg B.qRange.1 dist_nonneg)).mpr fun t => ?_
  rw [Real.dist_eq]
  exact (p248_l62 B (pathCont B u) (pathCont B v) (pathIn B u) (pathIn B v)
    t.property).2.trans (mul_le_mul_of_nonneg_left n B.qRange.1)
abbrev IntegralPathContraction := @p299_l06 -- 299:6-54 The graph estimate and the time bound yield the explicit ratio in the induced metric.

def pathSeed : A :=
  ⟨⟨fun _ => y,continuous_const⟩,fun _ => B.incl (winCenter y B.radius.le)⟩

theorem fixedPathSolution (u : A) (e : p298_l62 B u = u) :
    Solves F W J c y (pathExt B u) := by
  have t : EqOn (pathExt B u) (advance F c y (pathExt B u)) W := by
    intro x hx
    have l := congrArg (fun v : A => v.val ⟨x,hx⟩) e
    change advance F c y (pathExt B u) x = u.val ⟨x,hx⟩ at l
    exact (stretchVal _ u.val ⟨x,hx⟩).trans l.symm
  exact (p298_l03 B.center B.restrict (pathCont B u) (pathIn B u)).mpr t

include B in
theorem p299_l55 (k : IsClosed J) : UniqueIVP F W J c y := by
  letI : CompleteSpace A := p298_l57 _ _ k
  letI : Nonempty A := ⟨pathSeed B⟩
  obtain ⟨u,e,_⟩ := theorem_7_6_2 (f := p298_l62 B) ⟨q,p299_l06 B⟩
  have s := fixedPathSolution B u e
  exact ⟨_,s,fun g => p249_l62 B s⟩
abbrev FixedPathSolvesProblem := @p299_l55 -- 299:55-68 Banach gives the fixed path; the fundamental theorem makes it a solution unique on the window.

include B in
theorem picardOrbit (k : IsClosed J) :
    ∃ g, Solves F W J c y g ∧ ∀ x ∈ W, SeqLim (fun n => Picard F c y n x) (g x) := by
  letI : CompleteSpace A := p298_l57 _ _ k
  let u := fun n : ℕ => (p298_l62 B)^[n] (pathSeed B)
  have agree (n) : EqOn (pathExt B (u n)) (Picard F c y n) W := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      have z : supN W (fun x => pathExt B (u n) x-Picard F c y n x) ≤ 0 :=
        normLe le_rfl fun x hx => by rw [ih hx,sub_self,abs_zero]
      intro x hx
      have l := (p248_l62 B (pathCont B (u n)) (p248_l31 B n).1 (pathIn B (u n))
        (B.maps n) hx).2.trans (mul_nonpos_of_nonneg_of_nonpos B.qRange.1 z)
      have e : u (n+1) = p298_l62 B (u n) := Function.iterate_succ_apply' ..
      rw [e]
      exact (stretchVal _ (p298_l62 B (u n)).val ⟨x,hx⟩).trans
        (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm l (abs_nonneg _))))
  obtain ⟨g,e,t⟩ := p297_l17 (f := p298_l62 B) ⟨q,p299_l06 B⟩ (pathSeed B)
  refine ⟨_,fixedPathSolution B g e,fun x hx => ?_⟩
  have ev : Continuous (fun v : A => pathExt B v x) :=
    (exercise_7_5_11_b (projIcc _ _ (B.center.1.trans B.center.2) x)).comp continuous_subtype_val
  exact ((ev.tendsto g).comp t).congr' (Eventually.of_forall fun n => agree n hx)
end

theorem theorem_7_6_3 (i : c ∈ Ioo a b) (j : y ∈ Ioo d e)
    (k : ContinuousOn F (Icc a b ×ˢ Icc d e)) (w : ∃ L, Vertical F (Icc a b) (Icc d e) L) :
    ∃ h : ℝ, 0 < h ∧ win c h ⊆ Icc a b ∧ UniqueIVP F (win c h) (Icc d e) c y := by
  obtain ⟨α,p,u,v⟩ := p247_l58 i j
  obtain ⟨M,l,m⟩ := exercise_6_3_2 k
  obtain ⟨L,t⟩ := w
  have B : PicardBox F (Icc d e) c y α M |L| :=
    ⟨p,l,abs_nonneg _,v,k.mono (fun _ h => ⟨u h.1,h.2⟩),fun _ h => m _ ⟨u h.1,h.2⟩,
      fun _ hx _ hz _ hs => (t _ (u hx) _ hz _ hs).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))⟩
  exact ⟨_,(p298_l39 p l (abs_nonneg L)).1,B.sub.trans u,p299_l55 B isClosed_Icc⟩
abbrev PicardByContraction := @theorem_7_6_3 -- 298:16-299:68 Existence and uniqueness around an arbitrary interior initial point via the complete path subspace.

def timeShift (c : ℝ) (F : Law) : Law := fun z => F (z.1+c,z.2)

theorem shiftSolution {f : ℝ → ℝ} (s : Solves F (win c h) J c y f) (b : ℝ) :
    Solves (timeShift b F) (win (c-b) h) J (c-b) y (fun x => f (x+b)) := by
  have u : MapsTo (fun x => x+b) (win (c-b) h) (win c h) := by
    intro x i
    exact ⟨by linarith [i.1],by linarith [i.2]⟩
  refine ⟨s.1.comp u,by simpa using s.2.1,fun x i => ?_⟩
  simpa [Function.comp_def,timeShift,along] using
    (s.2.2 _ (u i)).comp x ((hasDerivAt_id' x).add_const b).hasDerivWithinAt u

theorem exercise_7_6_3
    (zeroCase : ∀ (A B : ℝ) (G : Law), (0:ℝ) ∈ Ioo A B → y ∈ Ioo d e →
      ContinuousOn G (Icc A B ×ˢ Icc d e) → (∃ l, Vertical G (Icc A B) (Icc d e) l) →
      ∃ h : ℝ, 0 < h ∧ win 0 h ⊆ Icc A B ∧ UniqueIVP G (win 0 h) (Icc d e) 0 y)
    (i : c ∈ Ioo a b) (j : y ∈ Ioo d e)
    (k : ContinuousOn F (Icc a b ×ˢ Icc d e)) (w : ∃ L, Vertical F (Icc a b) (Icc d e) L) :
    ∃ h : ℝ, 0 < h ∧ win c h ⊆ Icc a b ∧ UniqueIVP F (win c h) (Icc d e) c y := by
  have m : MapsTo (fun x => x+c) (Icc (a-c) (b-c)) (Icc a b) :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨L,l⟩ := w
  obtain ⟨h,p,u,g,s,t⟩ := zeroCase (a-c) (b-c) (timeShift c F)
    ⟨sub_neg.mpr i.1,sub_pos.mpr i.2⟩ j
    (k.comp (f := fun z : ℝ × ℝ => (z.1+c,z.2)) (by fun_prop) (fun _ z => ⟨m z.1,z.2⟩))
    ⟨L,fun x hx => l _ (m hx)⟩
  have a0 : MapsTo (fun x => x-c) (win c h) (win 0 h) :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have z : timeShift (-c) (timeShift c F) = F := by ext x; simp [timeShift]
  refine ⟨h,p,fun x hx => by simpa using m (u (a0 hx)),fun x => g (x-c),?_,?_⟩
  · simpa [z,sub_eq_add_neg] using shiftSolution s (-c)
  · intro f r x hx
    have v := shiftSolution r c
    rw [sub_self] at v
    simpa using t _ v (a0 hx)
abbrev TranslateTheInitialTime := @exercise_7_6_3 -- 299:92-93 Shift the rectangle and the law, solve at zero, and translate solutions both ways for uniqueness.

theorem exercise_7_6_7 :
    Picard squareLaw 0 1 0 = (fun _ => 1) ∧
    Picard squareLaw 0 1 1 = (fun x => 1+x) ∧
    Picard squareLaw 0 1 2 = (fun x => 1+x+x^2+x^3/3) ∧
    ∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, |x| < h → SeqLim (fun n => Picard squareLaw 0 1 n x) (1/(1-x)) := by
  have a : Picard squareLaw 0 1 1 = (fun x => 1+x) := by
    apply stepPoly (p247_l67 squareLaw 0 1) (by unfold along squareLaw; fun_prop) (by simp)
    intro x; simpa [along,squareLaw] using (hasDerivAt_id' x).const_add 1
  refine ⟨rfl,a,?_,?_⟩
  · apply stepPoly a (by unfold along squareLaw; fun_prop) (by norm_num)
    intro x
    have d := hasDerivAt_id' x
    convert! ((d.const_add 1).add (d.fun_pow 2)).add ((d.fun_pow 3).div_const 3) using 1
    simp [along,squareLaw]; ring
  obtain ⟨r,M,L,B,_,p,q⟩ := p251_l17
  let h := GuaranteedRadius r M L
  have i : 0 < h := by unfold h; linarith
  have j : h < 1 := by unfold h; linarith
  obtain ⟨g,u,t⟩ := picardOrbit B (show IsClosed (win 1 r) from isClosed_Icc)
  obtain ⟨v,_,w⟩ := (example_6_3_4.2.1 h i).mpr j
  have l : win 0 h ⊆ Iio (1:ℝ) := fun x hx => by
    change x < 1; linarith [hx.2]
  have e := w g ⟨fun _ _ => trivial,u.2⟩
  have b := w pole ⟨fun _ _ => trivial,example_6_3_4.1.2.1,
    fun x hx => (example_6_3_4.1.2.2 x (l hx)).mono l⟩
  refine ⟨h,i,fun x hx => ?_⟩
  have hx' : x ∈ win 0 h := by simpa [winIff,abs_le] using hx.le
  change SeqLim _ (pole x)
  rw [← (e.symm.trans b) hx']
  exact t x hx'
abbrev QuadraticPicardOrbits := exercise_7_6_7 -- 300:9-16 Compute two updates of the constant seed; the local Picard limit agrees with the pole solution.

end Lebl.BasicAnalysis1.Chapter07

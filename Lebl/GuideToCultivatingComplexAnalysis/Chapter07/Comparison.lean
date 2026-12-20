import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Means
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Bornology InnerProductSpace
open Real (circleAverage)
open scoped Topology

abbrev Value := WithBot ℝ
variable {U V : Set ℂ} {f : ℂ → Value} {u : ℂ → ℝ} {p : ℂ} {r : ℝ}

abbrev p187_l34 := @UpperSemicontinuousOn
abbrev UpperSemicontinuity := @p187_l34

theorem p187_l36 : UpperSemicontinuousOn f U ↔
    ∀ z ∈ U, (𝓝[U] z).IsBoundedUnder (· ≤ ·) f ∧ limsup f (𝓝[U] z) ≤ f z := by
  constructor
  · intro h z hz
    obtain ⟨a,ha⟩ := exists_gt (f z)
    have i := isBoundedUnder_of_eventually_le ((h z hz a ha).mono fun _ j => j.le)
    exact ⟨i,(limsup_le_iff (h₂ := i)).mpr (h z hz)⟩
  intro h z hz
  exact (limsup_le_iff (h₂ := (h z hz).1)).mp (h z hz).2
abbrev RelativeUpperLimitCriterion := @p187_l36

def definition_7_4_1 (f : ℂ → Value) (U : Set ℂ) :=
  UpperSemicontinuousOn f U ∧ ∀ p r, 0 < r → closedBall p r ⊆ U →
    ∀ h : ℂ → ℝ, ContinuousOn h (closedBall p r) → Harmonic h (ball p r) →
      (∀ z ∈ sphere p r, f z ≤ ↑(h z)) → ∀ z ∈ closedBall p r, f z ≤ ↑(h z)
abbrev Subharmonic := definition_7_4_1

theorem exercise_7_4_1_a : UpperSemicontinuousOn f U ↔
    ∀ a : ℝ, ∃ O : Set ℂ, IsOpen O ∧ U ∩ {z | f z < a} = U ∩ O := by
  rw [upperSemicontinuousOn_iff_preimage_Iio]
  refine ⟨fun h a => h a,fun h b => ?_⟩
  cases b using WithBot.recBotCoe with
  | bot => exact ⟨∅,isOpen_empty,by simp⟩
  | coe a => exact h a
abbrev OpenStrictSublevels := @exercise_7_4_1_a

theorem exercise_7_4_1_b : UpperSemicontinuousOn f U ↔
    ∀ a : ℝ, ∃ K : Set ℂ, IsClosed K ∧ U ∩ {z | (a : Value) ≤ f z} = U ∩ K := by
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  refine ⟨fun h a => h a,fun h b => ?_⟩
  cases b using WithBot.recBotCoe with
  | bot => exact ⟨univ,isClosed_univ,by simp⟩
  | coe a => exact h a
abbrev ClosedSuperlevels := @exercise_7_4_1_b

theorem exercise_7_4_2_corrected (k : IsCompact U) (n : U.Nonempty) (h : UpperSemicontinuousOn f U) :
    ∃ z ∈ U, IsMaxOn f U z := h.exists_isMaxOn n k
abbrev SemicontinuousMaximum := @exercise_7_4_2_corrected

theorem exercise_7_4_3 (a : UpperSemicontinuousOn u U) (b : UpperSemicontinuousOn (-u) U) :
    ContinuousOn u U := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨fun x hx y hy => ?_,a⟩
  simpa using b x hx (-y) (neg_lt_neg hy)
abbrev BothSemicontinuities := @exercise_7_4_3

def shift (f : ℂ → Value) (u : ℂ → ℝ) (z : ℂ) := f z + ↑(u z)

lemma shiftBound {x : Value} {a b : ℝ} : x + ↑a ≤ (b : Value) ↔ x ≤ ↑(b-a) := by
  cases x using WithBot.recBotCoe with
  | bot => simp
  | coe y => simp [← WithBot.coe_add,le_sub_iff_add_le]

lemma uscShift (h : UpperSemicontinuousOn f U) (k : ContinuousOn u U) :
    UpperSemicontinuousOn (shift f u) U := by
  intro z hz b l
  cases b using WithBot.recBotCoe with
  | bot => exact False.elim (not_lt_bot l)
  | coe b =>
    obtain ⟨a,ha,la⟩ : ∃ a : ℝ, f z < a ∧ a + u z < b := by
      unfold shift at l
      cases e : f z using WithBot.recBotCoe with
      | bot => exact ⟨b-u z-1,WithBot.bot_lt_coe _,by linarith⟩
      | coe y =>
        rw [e,← WithBot.coe_add,WithBot.coe_lt_coe] at l
        obtain ⟨a,j,m⟩ := exists_between (lt_sub_iff_add_lt.mpr l)
        exact ⟨a,WithBot.coe_lt_coe.mpr j,lt_sub_iff_add_lt.mp m⟩
    filter_upwards [h z hz a ha, (k z hz).eventually (gt_mem_nhds
      (show u z < b-a by linarith))] with w hw j
    unfold shift
    cases e : f w using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      rw [e,WithBot.coe_lt_coe] at hw
      rw [← WithBot.coe_add,WithBot.coe_lt_coe]; linarith

theorem proposition_7_4_2 (h : Subharmonic f U) (k : Harmonic u U) :
    Subharmonic (shift f u) U := by
  refine ⟨uscShift h.1 k.contDiffOn.continuousOn,fun p r a s g c d t z hz => ?_⟩
  simp only [shift,shiftBound] at t ⊢
  exact h.2 p r a s (g-u) (c.sub (k.contDiffOn.continuousOn.mono s))
    (d.sub (k.mono (ball_subset_closedBall.trans s))) t z hz
abbrev HarmonicTranslation := @proposition_7_4_2
abbrev exercise_7_4_4 := @proposition_7_4_2
abbrev TranslationExercise := @exercise_7_4_4

def upperValues (f : ℂ → Value) (p : ℂ) (r : ℝ) : Set Value :=
  {a | ∃ g : ℂ → ℝ, ContinuousOn g (sphere p r) ∧
    (∀ z ∈ sphere p r, f z ≤ ↑(g z)) ∧ a = ↑(circleAverage g p r)}

def p189_l26 (f : ℂ → Value) (p : ℂ) (r : ℝ) := sInf (upperValues f p r)
abbrev UpperMean := p189_l26

lemma majorantExists (a : 0 < r) (k : UpperSemicontinuousOn f (sphere p r)) :
    (upperValues f p r).Nonempty := by
  have n : p+(r:ℂ) ∈ sphere p r := by simp [mem_sphere,dist_eq_norm,abs_of_pos a]
  obtain ⟨z,_,m⟩ := exercise_7_4_2_corrected (isCompact_sphere _ _) ⟨_,n⟩ k
  obtain ⟨M,h⟩ : ∃ M : ℝ, f z ≤ ↑M := by
    cases f z using WithBot.recBotCoe with
    | bot => exact ⟨0,bot_le⟩
    | coe y => exact ⟨y,le_rfl⟩
  exact ⟨_,fun _ => M,continuousOn_const,fun _ hw => (m hw).trans h,rfl⟩

theorem p189_l22 (h : Subharmonic f U) (a : 0 < r) (s : closedBall p r ⊆ U) :
    f p ≤ UpperMean f p r := by
  apply le_csInf (majorantExists a (h.1.mono (sphere_subset_closedBall.trans s)))
  rintro _ ⟨g,c,l,rfl⟩
  obtain ⟨d,k,b⟩ := corollary_7_2_4 a c
  have e := h.2 _ _ a s _ k d (fun z hz => by rw [b hz]; exact l z hz)
    p (mem_closedBall_self a.le)
  rwa [equation_7_1 a,← smul_eq_mul,← symmetricAverage] at e
abbrev AllSubmeans := @p189_l22

def smallSubmean (f : ℂ → Value) (U : Set ℂ) :=
  ∀ p ∈ U, ∃ R > 0, ball p R ⊆ U ∧ ∀ r : ℝ, 0 < r → r < R → f p ≤ UpperMean f p r

lemma smallUpper (o : IsOpen U) (h : Subharmonic f U) : smallSubmean f U := by
  intro z hz
  obtain ⟨R,a,s⟩ := Metric.isOpen_iff.mp o _ hz
  exact ⟨R,a,s,fun r j b => p189_l22 h j ((closedBall_subset_ball b).trans s)⟩

lemma dip {M : ℝ} (h : UpperSemicontinuousOn f U) (m : ∀ z ∈ U, f z ≤ ↑M)
    (s : sphere p r ⊆ U) (a : 0 < r) {w : ℂ} (b : w ∈ sphere p r) (l : f w < ↑M) :
    ∃ g : ℂ → ℝ, Continuous g ∧ (∀ z ∈ sphere p r, f z ≤ ↑(g z)) ∧ circleAverage g p r < M := by
  obtain ⟨c,j,t⟩ : ∃ c : ℝ, f w < ↑c ∧ c < M := by
    cases e : f w using WithBot.recBotCoe with
    | bot => exact ⟨M-1,WithBot.bot_lt_coe _,by linarith⟩
    | coe y =>
      rw [e,WithBot.coe_lt_coe] at l
      obtain ⟨c,d,k⟩ := exists_between l
      exact ⟨c,WithBot.coe_lt_coe.mpr d,k⟩
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h _ (s b) c j))
  let g := fun z => min M (c + (M-c)*dist z w/δ)
  have C : Continuous g := by unfold g; fun_prop
  refine ⟨g,C,fun z hz => ?_,strictCircle a C.continuousOn (fun _ _ => min_le_left _ _)
    ⟨w,b,by simpa [g] using t⟩⟩
  unfold g
  by_cases e : dist z w < δ
  · refine (k (mem_ball.mpr e) (s hz)).le.trans (WithBot.coe_le_coe.mpr (le_min t.le ?_))
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr t.le) dist_nonneg) d.le)
  refine (m z (s hz)).trans (WithBot.coe_le_coe.mpr (le_min le_rfl ?_))
  rw [← sub_le_iff_le_add',le_div_iff₀ d]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt e) (sub_nonneg.mpr t.le)

lemma averageDominates (h : f p ≤ UpperMean f p r) (c : ContinuousOn u (sphere p r))
    (l : ∀ z ∈ sphere p r, f z ≤ ↑(u z)) : f p ≤ ↑(circleAverage u p r) :=
  h.trans (csInf_le (OrderBot.bddBelow _) ⟨u,c,l,rfl⟩)

lemma flatUpper (h : UpperSemicontinuousOn f U) (m : IsMaxOn f U p)
    (hp : p ∈ U) (a : 0 < r) (s : sphere p r ⊆ U) (b : f p ≤ UpperMean f p r) :
    ∀ w ∈ sphere p r, f w = f p := by
  intro w hw
  refine (m (s hw)).eq_or_lt.resolve_right fun l => ?_
  cases e : f p using WithBot.recBotCoe with
  | bot => rw [e] at l; exact not_lt_bot l
  | coe M =>
    obtain ⟨g,c,t,j⟩ := dip h (fun z hz => (m hz).trans_eq e) s a hw (l.trans_eq e)
    exact j.not_ge (WithBot.coe_le_coe.mp (e.ge.trans (averageDominates b c.continuousOn t)))

lemma shiftMean (a : 0 < r) (h : f p ≤ UpperMean f p r) (d : Harmonic u (closedBall p r))
    (k : UpperSemicontinuousOn f (sphere p r)) :
    shift f u p ≤ UpperMean (shift f u) p r := by
  have c := d.contDiffOn.continuousOn.mono sphere_subset_closedBall
  apply le_csInf (majorantExists a (uscShift k c))
  rintro _ ⟨g,e,l,rfl⟩
  simp only [shift,shiftBound] at l ⊢
  have j := averageDominates h (e.sub c) l
  have t : circleAverage u p r = u p :=
    HarmonicOnNhd.circleAverage_eq (d.mono (show closedBall p |r| ⊆ closedBall p r by rw [abs_of_pos a]))
  rwa [Real.circleAverage_sub (e.circleIntegrable a.le) (c.circleIntegrable a.le),t] at j

lemma boundedComparison (o : IsOpen U) (b : IsBounded U) (k : UpperSemicontinuousOn f (closure U))
    (m : smallSubmean f U) (c : ContinuousOn u (closure U)) (d : Harmonic u U)
    (l : ∀ z ∈ frontier U, f z ≤ ↑(u z)) : ∀ z ∈ closure U, f z ≤ ↑(u z) := by
  intro z hz
  let F := shift f (-u)
  have h := uscShift k c.neg
  obtain ⟨x,hx,v⟩ := exercise_7_4_2_corrected b.isCompact_closure ⟨z,hz⟩ h
  have t := h.isCompact_inter_preimage_Ici b.isCompact_closure (F x)
  obtain ⟨q,⟨hq,e⟩,y⟩ := t.exists_isMaxOn ⟨x,hx,show F x ≤ F x from le_rfl⟩ Complex.continuous_re.continuousOn
  have j : IsMaxOn F (closure U) q := fun w hw => (show F w ≤ F x from v hw).trans (show F x ≤ F q from e)
  by_cases P : q ∈ U
  · obtain ⟨R,a,s,L⟩ := m q P
    let r := R/2
    have A : 0 < r := half_pos a
    have B : r < R := half_lt_self a
    have S := (closedBall_subset_ball B).trans s
    have W := sphere_subset_closedBall.trans (S.trans subset_closure)
    have w : q+(r:ℂ) ∈ sphere q r := by simp [mem_sphere,dist_eq_norm,abs_of_pos A]
    have X := flatUpper h j hq A W (shiftMean A (L r A B) (d.neg.mono S) (k.mono W)) _ w
    have := y (show q+(r:ℂ) ∈ closure U ∩ F ⁻¹' Ici (F x) from ⟨W w,le_trans e X.ge⟩)
    simp at this; linarith
  have Q : F q ≤ ↑(0:ℝ) := by
    apply (shiftBound (x := f q) (a := -u q) (b := 0)).mpr
    simpa using l q ⟨hq,fun i => P (interior_subset i)⟩
  simpa using (shiftBound (x := f z) (a := -u z) (b := 0)).mp ((j hz).trans Q)

theorem theorem_7_4_3 (o : IsOpen U) (k : UpperSemicontinuousOn f U) :
    Subharmonic f U ↔ smallSubmean f U := by
  refine ⟨smallUpper o,fun m => ⟨k,fun p r a s u c d l => ?_⟩⟩
  rw [← closure_ball p a.ne'] at c s ⊢
  rw [← frontier_ball p a.ne'] at l
  apply boundedComparison isOpen_ball isBounded_ball (k.mono s) _ c d l
  intro z hz
  obtain ⟨R,A,_,L⟩ := m _ (s (subset_closure hz))
  obtain ⟨t,B,j⟩ := Metric.isOpen_iff.mp isOpen_ball _ hz
  exact ⟨min R t,lt_min A B,(ball_subset_ball (min_le_right _ _)).trans j,
    fun r a b => L r a (lt_min_iff.mp b).1⟩
abbrev SubmeanCriterion := @theorem_7_4_3

theorem exercise_7_4_6 (o : IsOpen U) : Subharmonic f U ↔
    ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ Subharmonic f V := by
  refine ⟨fun h p hp => ⟨U,o,hp,Subset.rfl,h⟩,fun l => ?_⟩
  have k : UpperSemicontinuousOn f U := by
    intro z hz y j
    obtain ⟨V,v,e,_,h⟩ := l z hz
    have a := h.1 _ e y j
    rw [nhdsWithin_eq_nhds.mpr (v.mem_nhds e)] at a
    exact a.filter_mono nhdsWithin_le_nhds
  apply (theorem_7_4_3 o k).mpr
  intro z hz
  obtain ⟨V,v,e,s,h⟩ := l z hz
  obtain ⟨r,d,b,m⟩ := smallUpper v h z e
  exact ⟨r,d,b.trans s,m⟩
abbrev LocalSubharmonicity := @exercise_7_4_6

theorem exercise_7_4_7 (o : IsOpen U) (b : IsBounded U) (k : UpperSemicontinuousOn f (closure U))
    (m : Subharmonic f U) (c : ContinuousOn u (closure U)) (d : Harmonic u U)
    (l : ∀ z ∈ frontier U, f z ≤ ↑(u z)) : ∀ z ∈ closure U, f z ≤ ↑(u z) :=
  boundedComparison o b k (smallUpper o m) c d l
abbrev BoundedComparisonPrinciple := @exercise_7_4_7

theorem theorem_7_4_5 (o : IsOpen U) (c : IsPreconnected U) (h : Subharmonic f U)
    (hp : p ∈ U) (m : IsMaxOn f U p) : ∀ z ∈ U, f z = f p := by
  intro z hz
  have e (x) (hx : x ∈ U) : ∀ᶠ y in 𝓝[U] x, f y = f p ↔ f x = f p := by
    rcases (show f x ≤ f p from m hx).eq_or_lt with j | j
    · obtain ⟨R,a,s,l⟩ := smallUpper o h x hx
      filter_upwards [(eventually_mem_set.mpr (ball_mem_nhds x a)).filter_mono
        nhdsWithin_le_nhds] with y hy
      refine iff_of_true ?_ j
      by_cases b : y = x
      · rwa [b]
      exact (flatUpper h.1 (fun _ hw => (m hw).trans_eq j.symm) hx (dist_pos.mpr b)
        (sphere_subset_closedBall.trans ((closedBall_subset_ball (mem_ball.mp hy)).trans s))
        (l _ (dist_pos.mpr b) (mem_ball.mp hy)) y (mem_sphere.mpr rfl)).trans j
    exact (h.1 x hx _ j).mono fun _ l => iff_of_false l.ne j.ne
  exact (c.induction₂ (fun x y => f y = f p ↔ f x = f p) e
    (fun _ _ _ _ _ _ a b => b.trans a) (fun _ _ _ _ a => a.symm) hp hz).mpr rfl
abbrev SubharmonicMaximum := @theorem_7_4_5

def p191_l30 (g : ℂ → Valueᵒᵈ) (U : Set ℂ) := Subharmonic (fun z => OrderDual.ofDual (g z)) U
abbrev Superharmonic := p191_l30

theorem exercise_7_4_9 {g : ℂ → Valueᵒᵈ} (o : IsOpen U) (c : IsPreconnected U)
    (h : Superharmonic g U) (hp : p ∈ U) (m : IsMinOn g U p) : ∀ z ∈ U, g z = g p :=
  theorem_7_4_5 o c h hp m
abbrev SuperharmonicMinimum := @exercise_7_4_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

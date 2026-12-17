import Lebl.BasicAnalysis1.Chapter06.Derivatives

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04 Chapter05
open scoped Topology

abbrev Law := ℝ × ℝ → ℝ
def along (F : Law) (f : ℝ → ℝ) (x : ℝ) := F (x,f x)
def p246_l19 (F : Law) (I J : Set ℝ) (c y : ℝ) (f : ℝ → ℝ) :=
  MapsTo f I J ∧ f c = y ∧ DerivativesOn f (along F f) I
abbrev Solves := p246_l19
def UniqueIVP (F : Law) (I J : Set ℝ) (c y : ℝ) :=
  ∃ f, Solves F I J c y f ∧ ∀ g, Solves F I J c y g → EqOn f g I
def p247_l22 (F : Law) (I J : Set ℝ) (L : ℝ) :=
  ∀ x ∈ I, Chapter03.SlopeBound (fun z => F (x,z)) J L
abbrev Vertical := p247_l22

variable {F : Law} {I J K : Set ℝ} {U : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
  {a b c d x y L : ℝ}

theorem definition_6_3_1 {p : ℝ × ℝ} (_ : p ∈ U) :
    ContinuousWithinAt F U p ↔ ∀ u v : Sequence, (∀ n, (u n,v n) ∈ U) →
      Lim u p.1 → Lim v p.2 → Lim (fun n => F (u n,v n)) (F p) := by
  constructor
  · exact fun h u v s i j => h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨i.prodMk_nhds j,Eventually.of_forall s⟩)
  intro h
  rw [Metric.continuousWithinAt_iff]
  by_contra! bad
  obtain ⟨ε,e,w⟩ := bad
  have m : p ∈ closure {q ∈ U | ε ≤ dist (F q) (F p)} := by
    refine Metric.mem_closure_iff.mpr fun δ r => ?_
    obtain ⟨q,i,j,k⟩ := w δ r
    exact ⟨q,⟨i,k⟩,by rwa [dist_comm]⟩
  obtain ⟨z,s,t⟩ := mem_closure_iff_seq_limit.mp m
  have k := h (fun n => (z n).1) (fun n => (z n).2) (fun n => (s n).1)
    (continuous_fst.continuousAt.tendsto.comp t) (continuous_snd.continuousAt.tendsto.comp t)
  obtain ⟨n,r⟩ := (Metric.tendsto_nhds.mp k ε e).exists
  exact not_lt.mpr (s n).2 r
abbrev PlaneContinuityByCoordinates := @definition_6_3_1

theorem p247_l17 : ContinuousOn F U ↔ ∀ p ∈ U, ∀ u v : Sequence,
    (∀ n, (u n,v n) ∈ U) → Lim u p.1 → Lim v p.2 → Lim (fun n => F (u n,v n)) (F p) :=
  forall_congr' fun _ => forall_congr' fun hp => definition_6_3_1 hp
abbrev PlaneContinuity := @p247_l17

theorem exercise_6_3_1 (h : ContinuousOn F (I ×ˢ J)) (k : ContinuousOn f I)
    (w : MapsTo f I J) : ContinuousOn (along F f) I :=
  h.comp (continuousOn_id.prodMk k) fun _ i => ⟨i,w i⟩
abbrev ContinuousAlongGraph := @exercise_6_3_1

theorem exercise_6_3_2 (h : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Icc a b ×ˢ Icc c d, |F p| ≤ M := by
  by_cases i : (Icc a b ×ˢ Icc c d).Nonempty
  · obtain ⟨p,_,w⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn i h.abs
    exact ⟨|F p|+1,by positivity,fun q j => (w j).trans (le_add_of_nonneg_right zero_le_one)⟩
  exact ⟨1,one_pos,fun _ j => (i ⟨_,j⟩).elim⟩
abbrev RectangleBound := @exercise_6_3_2

theorem exercise_6_3_5 (h : ∀ z ∈ J, ContinuousOn (fun x => F (x,z)) I)
    (w : Vertical F I J L) : ContinuousOn F (I ×ˢ J) := by
  apply p247_l17.mpr
  rintro ⟨x,y⟩ j u v s t k
  have m : Lim (fun n => F (u n,y)) (F (x,y)) := (h y j.2 x j.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun n => (s n).1⟩)
  have z : Lim (fun n => L*|v n-y|) 0 := by
    simpa using (k.sub_const y).abs.const_mul L
  have i (n) := abs_le.mp (w _ (s n).1 _ (s n).2 _ j.2)
  have l : Lim (fun n => F (u n,y)-L*|v n-y|) (F (x,y)) := by simpa using m.sub z
  have r : Lim (fun n => F (u n,y)+L*|v n-y|) (F (x,y)) := by simpa using m.add z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
    (fun n => by linarith [(i n).1]) (fun n => by linarith [(i n).2])
abbrev HorizontalContinuityVerticalControl := @exercise_6_3_5

def p247_l39 (F : Law) (c y : ℝ) (f : ℝ → ℝ) (x : ℝ) := y + area (along F f) c x
abbrev PicardOperator := p247_l39
abbrev advance := p247_l39

theorem p247_l36 (s : I.OrdConnected) (i : c ∈ I) (h : ContinuousOn F (I ×ˢ J))
    (w : Solves F I J c y f) : EqOn f (advance F c y f) I := by
  have k := exercise_6_3_1 h (HasDerivWithinAt.continuousOn w.2.2) w.1
  intro x hx
  simpa [w.2.1,advance,p247_l39] using p240_l03 s w.2.2 k i hx
abbrev IntegralEquationOfSolution := @p247_l36

theorem stepD (i : c ∈ Icc a b) (h : ContinuousOn F (Icc a b ×ˢ J))
    (k : ContinuousOn f (Icc a b)) (w : MapsTo f (Icc a b) J) :
    DerivativesOn (advance F c y f) (along F f) (Icc a b) :=
  fun x hx => (exercise_5_3_4 (exercise_6_3_1 h k w) i x hx).const_add y

theorem stepAnchor (F : Law) (c y : ℝ) (f : ℝ → ℝ) : advance F c y f c = y := by
  simp [advance,p247_l39,(point (along F f) c).2]

theorem p249_l59 (i : c ∈ Icc a b) (h : ContinuousOn F (Icc a b ×ˢ J))
    (k : ContinuousOn f (Icc a b)) (w : MapsTo f (Icc a b) J)
    (e : EqOn f (advance F c y f) (Icc a b)) : Solves F (Icc a b) J c y f :=
  ⟨w,(e i).trans (stepAnchor ..),fun x hx =>
    (stepD i h k w (y := y) x hx).congr (fun _ hz => e hz) (e hx)⟩
abbrev SolutionOfIntegralEquation := @p249_l59

def p248_l05 (F : Law) (c y : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => y
  | n+1 => advance F c y (p248_l05 F c y n)
abbrev Picard := p248_l05

theorem p247_l67 (F : Law) (c y : ℝ) : Picard F c y 0 = fun _ => y := rfl
abbrev PicardSeed := p247_l67

end Lebl.BasicAnalysis1.Chapter06

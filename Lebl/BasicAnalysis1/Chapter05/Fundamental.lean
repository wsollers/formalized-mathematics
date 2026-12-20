import Lebl.BasicAnalysis1.Chapter05.Averages
import Lebl.BasicAnalysis1.Chapter04.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter Real
open scoped Topology
variable {a b c d x : ℝ} {f g F G : ℝ → ℝ}

theorem p200_l23 (h : ContinuousOn F (Icc a b)) (k : Chapter04.InteriorD F f a b)
    (p : Part a b) : p.tag f (F b-F a) := by
  induction p with
  | point => exact sub_self _
  | cell e =>
    obtain ⟨x,hx,t⟩ := Chapter04.theorem_4_2_4 e h k
    exact ⟨x,Ioo_subset_Icc_self hx,t⟩
  | join p q l r =>
    exact ⟨_,_,l (h.mono (Icc_subset_Icc le_rfl q.le))
      (fun x hx => k x ⟨hx.1,hx.2.trans_le q.le⟩),
      r (h.mono (Icc_subset_Icc p.le le_rfl)) (fun x hx => k x ⟨p.le.trans_lt hx.1,hx.2⟩),by ring⟩
abbrev TelescopingMeanValueTags := @p200_l23

theorem theorem_5_3_1 (h : ContinuousOn F (Icc a b)) (k : Chapter04.InteriorD F f a b)
    (i : RI f a b) : area f a b = F b - F a :=
  i.determine fun p => p.sandwich i.2.1 (p200_l23 h k p)
abbrev NewtonLeibniz := @theorem_5_3_1

theorem primitive (e : a ≤ b) (h : ContinuousOn f (Icc a b))
    (k : ∀ t ∈ Icc a b, HasDerivAt F (f t) t) : area f a b = F b-F a :=
  theorem_5_3_1 (fun t ht => (k t ht).continuousAt.continuousWithinAt)
    (fun t ht => k t (Ioo_subset_Icc_self ht)) (lemma_5_2_7 e h)

theorem everywhere (h : Continuous f) (k : ∀ t, HasDerivAt F (f t) t) (a b : ℝ) :
    area f a b = F b-F a := by
  rcases le_total a b with e|e
  · exact primitive e h.continuousOn fun t _ => k t
  rw [(p188_l49 f a b).1,primitive e h.continuousOn (fun t _ => k t),neg_sub]

theorem example_5_3_2 : area (fun t => t^2) 0 1 = 1/3 := by
  rw [everywhere (F := fun t => t^3/3) (by fun_prop) ?_]
  · norm_num
  intro t
  convert! ((hasDerivAt_id' t).fun_pow 3).div_const 3 using 1
  norm_num
abbrev SquareOnUnitInterval := example_5_3_2

theorem exercise_5_3_3 (h : ContinuousOn F (Icc a b)) (i : RI f a b) {s : Set ℝ} (hs : s.Finite)
    (w : ∀ x ∈ Icc a b \ s, HasDerivWithinAt F (f x) (Icc a b) x) :
    area f a b = F b-F a := by
  refine finiteCuts (P := fun x y => area f x y = F y-F x) i.1 hs ?_ ?_
  · intro x y z l e j r u v
    rw [(proposition_5_2_2 e j).2 (corollary_5_2_3 i l (e.trans j) r),u,v]; ring
  · intro x y l e r k
    refine theorem_5_3_1 (h.mono (Icc_subset_Icc l r)) ?_ (corollary_5_2_3 i l e r)
    intro t ht
    have p := l.trans_lt ht.1
    have q := ht.2.trans_le r
    exact (w t ⟨⟨p.le,q.le⟩,k t ht⟩).hasDerivAt (Icc_mem_nhds p q)
abbrev NewtonLeibnizWithFiniteExceptions := @exercise_5_3_3

theorem p202_l16 (h : RI f a b) (hc : c ∈ Icc a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |area f c x-area f c y| ≤ K*|x-y| := by
  obtain ⟨K,k,w⟩ := absoluteBound h.2.1
  have t {x y : ℝ} (i : x ∈ Icc a b) (j : y ∈ Icc a b) (e : y ≤ x) :
      |area f c x-area f c y| ≤ K*|x-y| := by
    rw [exercise_5_2_8 h hc j i,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr e)]
    exact p185_l74 (corollary_5_2_3 h j.1 e i.2) fun z hz => w z (Icc_subset_Icc j.1 i.2 hz)
  refine ⟨K,k,fun x i y j => ?_⟩
  rcases le_total y x with e|e
  · exact t i j e
  simpa [abs_sub_comm] using t j i e
abbrev IntegralIsLipschitz := @p202_l16

theorem p202_l118 {l : Filter ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, |f t-x| ≤ ε) :
    Tendsto f l (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε i => ?_
  filter_upwards [h _ (half_pos i)] with t ht
  rw [Real.dist_eq]
  exact ht.trans_lt (half_lt_self i)
abbrev WeakToleranceStillGivesLimit := @p202_l118

theorem remark_5_3_4 (h : RI f a b) (hc : c ∈ Icc a b) :
    ContinuousOn (area f c) (Icc a b) ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f c) (f x) (Icc a b) x := by
  constructor
  · obtain ⟨K,k,w⟩ := p202_l16 h hc
    have l : LipschitzOnWith ⟨K,k.le⟩ (area f c) (Icc a b) :=
      LipschitzOnWith.of_dist_le_mul fun x i y j => by simpa [Real.dist_eq] using! w x i y j
    exact l.continuousOn
  intro x hx t
  rw [Chapter04.definition_4_1_1]
  apply Metric.tendsto_nhds.mpr
  intro ε u
  obtain ⟨δ,d,w⟩ := Metric.continuousWithinAt_iff.mp t _ (half_pos u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x d)] with y hy m
  have i : y ∈ Icc a b := hy.1
  have j : y ≠ x := hy.2
  have k : |y-x| < δ := by simpa [Metric.mem_ball,Real.dist_eq] using m
  have z {p q : ℝ} (l : a ≤ p) (r : q ≤ b) (e : p < q)
      (bnd : ∀ s ∈ Icc p q, |s-x| < δ) :
      |area f p q/(q-p) - f x| < ε := by
    have v : Bounds f p q (f x-ε/2) (f x+ε/2) := by
      intro s hs
      have n := w (Icc_subset_Icc l r hs) (by rw [Real.dist_eq]; exact bnd s hs)
      rw [Real.dist_eq,abs_lt] at n
      constructor <;> linarith [n.1,n.2]
    obtain ⟨s,t⟩ := proposition_5_1_10 (corollary_5_2_3 h l e.le r) v
    rw [abs_lt]
    constructor <;> linarith [(le_div_iff₀ (sub_pos.mpr e)).mpr s,(div_le_iff₀ (sub_pos.mpr e)).mpr t]
  change dist ((area f c y-area f c x)/(y-x)) (f x) < ε
  rw [Real.dist_eq,exercise_5_2_8 h hc hx i,add_sub_cancel_left]
  rcases lt_or_gt_of_ne j with e|e
  · rw [(p188_l49 f x y).1,show y-x = -(x-y) by ring,neg_div_neg_eq]
    exact z i.1 hx.2 e fun s hs => by
      rw [abs_lt]; constructor <;> linarith [hs.1,hs.2,(abs_lt.mp k).1]
  exact z hx.1 i.2 e fun s hs => by
    rw [abs_lt]; constructor <;> linarith [hs.1,hs.2,(abs_lt.mp k).2]
abbrev PrimitiveFromAnyBase := @remark_5_3_4

theorem theorem_5_3_3 (h : RI f a b) :
    ContinuousOn (area f a) (Icc a b) ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f a) (f x) (Icc a b) x :=
  remark_5_3_4 h (left_mem_Icc.mpr h.1)
abbrev FundamentalDerivative := @theorem_5_3_3

theorem exercise_5_3_4 (h : ContinuousOn f (Icc a b)) (i : c ∈ Icc a b) :
    Chapter04.DerivativesOn (area f c) f (Icc a b) :=
  fun x hx => (remark_5_3_4 (lemma_5_2_7 (i.1.trans i.2) h) i).2 x hx (h x hx)
abbrev ContinuousIntegrandPrimitive := @exercise_5_3_4

theorem primitiveD (h : Continuous f) (c x : ℝ) : HasDerivAt (area f c) (f x) x := by
  have l : min c x-1 < x := by linarith [min_le_right c x]
  have r : x < max c x+1 := by linarith [le_max_right c x]
  have i : c ∈ Icc (min c x-1) (max c x+1) :=
    ⟨by linarith [min_le_left c x],by linarith [le_max_left c x]⟩
  exact (exercise_5_3_4 h.continuousOn i x ⟨l.le,r.le⟩).hasDerivAt (Icc_mem_nhds l r)

def p203_l60 (G g : ℝ → ℝ) (a b : ℝ) :=
  Chapter04.DerivativesOn G g (Icc a b) ∧ ContinuousOn g (Icc a b)
abbrev COne := p203_l60

theorem COne.cont (d : COne G g a b) : ContinuousOn G (Icc a b) :=
  fun x i => (d.1 x i).continuousWithinAt

theorem theorem_5_3_5 (e : a ≤ b) (k : COne G g a b) (h : ContinuousOn f (Icc c d))
    (s : MapsTo G (Icc a b) (Icc c d)) :
    Has (fun t => f (G t)*g t) a b (area f (G a) (G b)) := by
  have t := exercise_5_3_4 h (s (left_mem_Icc.mpr e))
  have i := lemma_5_2_7 e ((h.comp k.cont s).mul k.2)
  have l : Chapter04.DerivativesOn (area f (G a) ∘ G) (fun t => f (G t)*g t) (Icc a b) :=
    fun x hx => (t _ (s hx)).comp x (k.1 x hx) s
  refine ⟨i,?_⟩
  have w := theorem_5_3_1 (F := area f (G a) ∘ G)
    (fun x hx => (l x hx).continuousWithinAt)
    (fun x hx => (l x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) i
  simpa [Function.comp,(point f (G a)).2] using w
abbrev SubstitutionWithoutMonotonicity := @theorem_5_3_5

theorem example_5_3_6 : area (fun x => x*cos (x^2)) 0 (√π) = 0 := by
  rw [everywhere (F := fun x => sin (x^2)/2) (by fun_prop) ?_]
  · simp [sq_sqrt pi_pos.le]
  intro x
  convert! (((hasDerivAt_id' x).fun_pow 2).sin).div_const 2 using 1
  norm_num; ring
abbrev QuadraticPhaseIntegral := example_5_3_6

theorem exercise_5_3_5 (e : a ≤ b) (l : COne F f a b) (r : COne G g a b) :
    area (fun t => F t*g t) a b = F b*G b-F a*G a-area (fun t => f t*G t) a b := by
  have w := exercise_5_2_2 (lemma_5_2_7 e (l.2.mul r.cont)) (lemma_5_2_7 e (l.cont.mul r.2))
  have t := theorem_5_3_1 (l.cont.mul r.cont) (fun x hx =>
    ((l.1 x (Ioo_subset_Icc_self hx)).mul (r.1 x (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) w.1
  have h := w.2
  simp only [Pi.mul_def] at h t
  linarith
abbrev IntegrationByParts := @exercise_5_3_5

theorem exercise_5_3_6 (l : COne F f a b) (r : COne G f a b) :
    ∃ C, ∀ x ∈ Icc a b, F x-G x = C := by
  refine ⟨F a-G a,fun x hx => ?_⟩
  have s := Icc_subset_Icc (le_refl a) hx.2
  have k := lemma_5_2_7 hx.1 (l.2.mono s)
  have t {H : ℝ → ℝ} (w : COne H f a b) := theorem_5_3_1 (w.cont.mono s)
    (fun y hy => ((w.1 y (s (Ioo_subset_Icc_self hy))).mono s).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)) k
  linarith [t l,t r]
abbrev CommonDerivativeViaIntegral := @exercise_5_3_6

end Lebl.BasicAnalysis1.Chapter05

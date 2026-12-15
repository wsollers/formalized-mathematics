import Zorich.MathematicalAnalysis1.Chapter06.Averages
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b c x I J : ℝ} {f g : ℝ → ℝ}

-- 413:30-49 definition InfiniteRightIntegral | Local classical integrability plus finite convergence of the truncations. Divergence means absence of a finite value.
def definition_6_5_1 (f : ℝ → ℝ) (a I : ℝ) :=
  (∀ b > a, Proper f a b) ∧ Tendsto (p380_l77 f a) atTop (𝓝 I)

-- 414:45-57 definition FiniteRightIntegral | No boundedness at the excluded endpoint.
def definition_6_5_2 (f : ℝ → ℝ) (a B I : ℝ) :=
  a < B ∧ (∀ b ∈ Ioo a B, Proper f a b) ∧ Tendsto (p380_l77 f a) (𝓝[<] B) (𝓝 I)

-- 414:58-67 definition FiniteLeftIntegral | The lower truncation approaches A from the right.
def p414_l58 (f : ℝ → ℝ) (A b I : ℝ) :=
  A < b ∧ (∀ a ∈ Ioo A b, Proper f a b) ∧
  Tendsto (fun a => ∫ x in a..b, f x) (𝓝[>] A) (𝓝 I)

-- 414:68-76 definition InfiniteLeftIntegral | The opposite infinite end.
def p414_l68 (f : ℝ → ℝ) (b I : ℝ) :=
  (∀ a < b, Proper f a b) ∧ Tendsto (fun a => ∫ x in a..b, f x) atBot (𝓝 I)

inductive EndPoint
  | finite (B : ℝ)
  | infinity

def EndPoint.below : EndPoint → Set ℝ
  | .finite B => Iio B
  | .infinity => univ
def EndPoint.near : EndPoint → Filter ℝ
  | .finite B => 𝓝[<] B
  | .infinity => atTop

variable {ω γ : EndPoint}
instance (ω : EndPoint) : NeBot ω.near := by cases ω <;> unfold EndPoint.near <;> infer_instance

def part (a : ℝ) (ω : EndPoint) := Ici a ∩ ω.below
def Local (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) :=
  a ∈ ω.below ∧ ∀ b ∈ ω.below, a < b → Proper f a b

-- 415:60-77 definition ImproperValue | (6.71) Unified open upper endpoint, including +∞.
def definition_6_5_3 (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) (I : ℝ) :=
  Local f a ω ∧ Tendsto (p380_l77 f a) ω.near (𝓝 I)
abbrev HasTail := definition_6_5_3
def Converges (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) := ∃ I, HasTail f a ω I

-- 415:56-71 claim EndpointCases | No extra integrability condition is introduced in the unified formulation.
theorem p415_l56 : HasTail f a .infinity I ↔ definition_6_5_1 f a I := by
  simp [definition_6_5_3,Local,EndPoint.below,EndPoint.near,definition_6_5_1]

-- 415:56-71 claim EndpointFiniteCase | For a finite endpoint the filter is one-sided.
theorem p415_l56_finite : HasTail f a (.finite b) I ↔ definition_6_5_2 f a b I := by
  simp only [definition_6_5_3,Local,EndPoint.below,EndPoint.near,definition_6_5_2,mem_Iio,mem_Ioo]
  grind

lemma down {x y} (h : y ∈ ω.below) (e : x ≤ y) : x ∈ ω.below := by
  cases ω with
  | infinity => trivial
  | finite B => exact e.trans_lt (show y < B from h)

lemma later (h : a ∈ ω.below) : ∀ᶠ t in ω.near, a < t ∧ t ∈ ω.below := by
  cases ω with
  | infinity => exact (eventually_gt_atTop a).mono fun _ e => ⟨e,trivial⟩
  | finite B =>
    exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show a < B from h))).and
      self_mem_nhdsWithin

lemma threshold {P : ℝ → Prop} (h : a ∈ ω.below) (e : ∀ᶠ t in ω.near, P t) :
    ∃ c ∈ part a ω, ∀ t ∈ ω.below, c < t → P t := by
  cases ω with
  | infinity =>
    obtain ⟨b,H⟩ := eventually_atTop.1 e
    exact ⟨max a b,⟨show a ≤ max a b from le_max_left _ _,trivial⟩,fun t _ ht => H t ((le_max_right _ _).trans ht.le)⟩
  | finite B =>
    obtain ⟨b,l,H⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e
    exact ⟨max a b,⟨show a ≤ max a b from le_max_left _ _,show max a b < B from max_lt h l⟩,fun t u k => H ⟨(le_max_right _ _).trans_lt k,u⟩⟩

lemma portion (hx : x ∈ part a ω) (hy : b ∈ part a ω) : uIcc x b ⊆ part a ω := by
  intro t ht
  have H : max x b ∈ ω.below := by
    rcases max_choice x b with l|l
    · rw [l]; exact hx.2
    · rw [l]; exact hy.2
  exact ⟨(le_min hx.1 hy.1).trans ht.1,down H ht.2⟩

lemma Local.segment (h : Local f a ω) (hx : x ∈ part a ω) (hb : b ∈ part a ω) (e : x < b) :
    Proper f x b := proposition_6_1_4_d (h.2 b hb.2 (hx.1.trans_lt e)) hx.1 le_rfl e

lemma Local.ordinary (h : Local f a ω) (hx : x ∈ part a ω) (hb : b ∈ part a ω) :
    IntervalIntegrable f volume x b := by
  rcases lt_trichotomy x b with l|l|l
  · exact (bridge (h.segment hx hb l)).1
  · simp [l]
  · exact (bridge (h.segment hb hx l)).1.symm

lemma Local.cut (h : Local f a ω) (u : c ∈ part a ω) : Local f c ω :=
  ⟨u.2,fun b hb k => h.segment u ⟨u.1.trans k.le,hb⟩ k⟩

lemma Local.increment (h : Local f a ω) (u : x ∈ part a ω) (k : b ∈ part a ω) :
    (∫ t in x..b, f t) = p380_l77 f a b-p380_l77 f a x := by
  unfold p380_l77
  linarith [integral_add_adjacent_intervals (h.ordinary ⟨show a ≤ a from le_rfl,h.1⟩ u) (h.ordinary u k)]

lemma localContinuous (h : a ∈ ω.below) (u : ContinuousOn f (part a ω)) : Local f a ω := by
  refine ⟨h,fun b hb l => corollary_6_1_1 l (u.mono ?_)⟩
  exact fun _ ht => ⟨ht.1,down hb ht.2⟩

-- 416:17-18 proposition ProperAgreement | Proposition 1(a), proof at 416:49–54.
theorem proposition_6_5_1_a (h : Proper f a b) : HasTail f a (.finite b) (∫ x in a..b, f x) := by
  refine p415_l56_finite.mpr ⟨h.1,fun x hx => proposition_6_1_4_d h le_rfl hx.2.le hx.1,?_⟩
  apply (lemma_6_2_3 h b (right_mem_Icc.mpr h.1.le)).mono_left
  exact nhdsWithin_le_iff.mpr ((later (ω := .finite b) h.1).mono
    fun t ht => ⟨ht.1.le,le_of_lt ht.2⟩)

-- 416:19-29 proposition ImproperLinearity | Proposition 1(b), by taking limits of the proper linear combinations (416:55–64).
theorem proposition_6_5_1_b (h : HasTail f a ω I) (k : HasTail g a ω J) (u v : ℝ) :
    HasTail (u • f+v • g) a ω (u*I+v*J) := by
  refine ⟨⟨h.1.1,fun b hb l => (theorem_6_2_1 (h.1.2 b hb l) (k.1.2 b hb l) u v).1⟩,?_⟩
  apply ((h.2.const_mul u).add (k.2.const_mul v)).congr'
  filter_upwards [later h.1.1] with b l
  exact (theorem_6_2_1 (h.1.2 b l.2 l.1) (k.1.2 b l.2 l.1) u v).2.symm

-- 416:30-39 proposition ImproperSplit | Proposition 1(c), subtract the fixed initial piece (416:65–75).
theorem proposition_6_5_1_c (h : HasTail f a ω I) (k : c ∈ part a ω) :
    HasTail f c ω (I-p380_l77 f a c) := by
  refine ⟨h.1.cut k,(h.2.sub_const _).congr' ?_⟩
  filter_upwards [later h.1.1] with b l
  exact (h.1.increment k ⟨l.1.le,l.2⟩).symm

-- 416:40-48 proposition ImproperSubstitution | Proposition 1(d), proof at 417:4–11. A strictly monotone map starting at the least image point must increase.
theorem proposition_6_5_1_d (h : HasTail f a ω I) (l : c ∈ γ.below) {φ v : ℝ → ℝ}
    (d : Chapter05.definition_5_7_1 (part c γ) φ v) (u : ContinuousOn v (part c γ))
    (m : StrictMonoOn φ (part c γ) ∨ StrictAntiOn φ (part c γ))
    (p : MapsTo φ (part c γ) (part a ω)) (e : φ c = a) (z : Tendsto φ γ.near ω.near) :
    HasTail (fun t => f (φ t)*v t) c γ I := by
  have H (b) (hb : b ∈ γ.below) (w : c < b) :
      Proper (fun t => f (φ t)*v t) c b ∧ p380_l77 f a (φ b) = ∫ t in c..b, f (φ t)*v t := by
    have S : Icc c b ⊆ part c γ := fun _ ht => ⟨ht.1,down hb ht.2⟩
    have L : c ∈ part c γ := ⟨show c ≤ c from le_rfl,l⟩
    have B : b ∈ part c γ := ⟨w.le,hb⟩
    have W := p B
    have t : φ c < φ b := by
      rcases m with m|m
      · exact m L B w
      exact False.elim ((not_lt_of_ge (show φ c ≤ φ b by rw [e]; exact W.1)) (m L B w))
    have R := theorem_6_3_3 w (fun t ht => (d t (S ht)).mono S) (u.mono S)
      (m.imp (fun q => q.mono S) (fun q => q.mono S))
      (by rw [min_eq_left t.le,max_eq_right t.le]; exact h.1.segment (p L) W t)
    simpa [p380_l77,e] using R
  refine ⟨⟨l,fun b hb w => (H b hb w).1⟩,(h.2.comp z).congr' ?_⟩
  filter_upwards [later l] with b w; exact (H b w.2 w.1).2

-- 417:12-54 remark ImproperParts | Equivalence of values implies joint convergence or joint divergence. Only the product needs a finite boundary limit.
theorem p417_l12 {u v : ℝ → ℝ} (l : a ∈ ω.below)
    (D : Chapter05.definition_5_7_1 (part a ω) f u)
    (E : Chapter05.definition_5_7_1 (part a ω) g v)
    (C : ContinuousOn u (part a ω)) (K : ContinuousOn v (part a ω))
    (P : Tendsto (fun x => f x*g x) ω.near (𝓝 J)) :
    HasTail (fun x => f x*v x) a ω I ↔ HasTail (fun x => g x*u x) a ω (J-f a*g a-I) := by
  have F : ContinuousOn f (part a ω) := fun t ht => (D t ht).continuousWithinAt
  have G : ContinuousOn g (part a ω) := fun t ht => (E t ht).continuousWithinAt
  have H (b) (hb : b ∈ ω.below) (k : a < b) :
      p380_l77 (fun x => f x*v x) a b = f b*g b-f a*g a-p380_l77 (fun x => g x*u x) a b := by
    have S : uIcc a b ⊆ part a ω := portion ⟨show a ≤ a from le_rfl,l⟩ ⟨k.le,hb⟩
    exact proposition_6_3_1 (fun t ht => (D t (S ht)).mono S) (fun t ht => (E t (S ht)).mono S)
      (C.mono S) (K.mono S)
  constructor
  · intro h; refine ⟨localContinuous l (G.mul C),((P.sub_const _).sub h.2).congr' ?_⟩
    filter_upwards [later l] with b e
    try dsimp
    linarith [H b e.2 e.1]
  intro h
  have T := (P.sub_const (f a*g a)).sub h.2
  rw [sub_sub_cancel] at T
  refine ⟨localContinuous l (F.mul K),T.congr' ?_⟩
  filter_upwards [later l] with b e; exact (H b e.2 e.1).symm

-- 417:56-68 remark TailIndependence | Local proper integrability on the deleted part is essential for the converse.
theorem p417_l56 (h : Local f a ω) (k : c ∈ part a ω) :
    Converges f a ω ↔ Converges f c ω := by
  constructor
  · rintro ⟨I,u⟩; exact ⟨_,proposition_6_5_1_c u k⟩
  rintro ⟨I,u⟩
  refine ⟨I+p380_l77 f a c,h,(u.2.add_const _).congr' ?_⟩
  filter_upwards [later h.1] with b l
  change p380_l77 f c b + p380_l77 f a c = p380_l77 f a b
  rw [show p380_l77 f c b = _ from h.increment k ⟨l.1.le,l.2⟩,sub_add_cancel]
abbrev InfiniteRightIntegral := @definition_6_5_1
abbrev FiniteRightIntegral := @definition_6_5_2
abbrev FiniteLeftIntegral := @p414_l58
abbrev InfiniteLeftIntegral := @p414_l68
abbrev ImproperValue := @definition_6_5_3
abbrev EndpointCases := @p415_l56
abbrev EndpointFiniteCase := @p415_l56_finite
abbrev ProperAgreement := @proposition_6_5_1_a
abbrev ImproperLinearity := @proposition_6_5_1_b
abbrev ImproperSplit := @proposition_6_5_1_c
abbrev ImproperSubstitution := @proposition_6_5_1_d
abbrev ImproperParts := @p417_l12
abbrev TailIndependence := @p417_l56
end
end Zorich.MathematicalAnalysis1.Chapter06

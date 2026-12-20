import Lebl.BasicAnalysis1.Chapter04.Signs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Chapter03
open scoped Topology
variable {I J : Set ℝ} {f g F G : ℝ → ℝ} {a b c d x : ℝ}

theorem p176_l10 (ha : a ≠ 0) :
    Function.Bijective (fun x => a*x) ∧
    Function.LeftInverse (fun y => (1/a)*y) (fun x => a*x) ∧
    Function.RightInverse (fun y => (1/a)*y) (fun x => a*x) ∧
    (∀ x, HasDerivAt (fun x => a*x) a x) ∧
    (∀ y, HasDerivAt (fun y => (1/a)*y) (1/a) y) := by
  have l : Function.LeftInverse (fun y => (1/a)*y) (fun x => a*x) := fun x => by field_simp
  have r : Function.RightInverse (fun y => (1/a)*y) (fun x => a*x) := fun y => by field_simp
  exact ⟨⟨l.injective,r.surjective⟩,l,r,
    fun x => by simpa using (hasDerivAt_id' x).const_mul a,
    fun y => by simpa using (hasDerivAt_id' y).const_mul (1/a)⟩
abbrev ReciprocalScalingInverse := @p176_l10

theorem p176_l28 (h : LeftInvOn g f I) (hc : c ∈ I) (hx : x ∈ I) (_ : x ≠ c) :
    slope g (f c) (f x) = (slope f c x)⁻¹ := by
  rw [slope_def_field,slope_def_field,h hc,h hx,inv_div]
abbrev ReciprocalSecants := @p176_l28

theorem p177_l03 (df : HasDerivWithinAt f d I c) (nz : d ≠ 0) :
    ContinuousWithinAt (fun x => (filledSlope f c d x)⁻¹) I c :=
  (p159_l23 df).1.inv₀ (by simpa [filledSlope])
abbrev FilledInverseSlopeContinuous := @p177_l03

theorem p177_l21_counterexample :
    HasDerivAt (id : ℝ → ℝ) 1 0 ∧ id (0:ℝ) - id 0 = 0 ∧
      (id (0:ℝ) - id 0)/(0-0) ≠ (filledSlope id 0 1 0)⁻¹ := by
  exact ⟨hasDerivAt_id 0,by simp,by simp [filledSlope]⟩
abbrev IdentityNeedsFilledValue := p177_l21_counterexample

theorem p177_l21_corrected (h : LeftInvOn g f I) (hc : c ∈ I)
    (df : HasDerivWithinAt f d I c) (nz : d ≠ 0) (t : ContinuousOn g (f '' I)) :
    ContinuousWithinAt (fun y => (filledSlope f c d (g y))⁻¹) (f '' I) (f c) ∧
    (filledSlope f c d (g (f c)))⁻¹ = 1/d ∧
    ∀ y ∈ f '' I \ {f c}, (filledSlope f c d (g y))⁻¹ = slope g (f c) y := by
  have m : MapsTo g (f '' I) I := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [h hx]
  have a : ContinuousWithinAt (fun x => (filledSlope f c d x)⁻¹) I (g (f c)) := by
    rw [h hc]; exact p177_l03 df nz
  refine ⟨a.comp (t _ (mem_image_of_mem f hc)) m,
    by simp [h hc,filledSlope,one_div],?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,ne⟩
  have k : x ≠ c := fun e => ne (congrArg f e)
  rw [h hx,p176_l28 h hc hx k,filledSlope,if_neg k]
abbrev InverseQuotientOffCenter := @p177_l21_corrected

theorem lemma_4_4_1 (i : Chapter01.BookInterval I) (u : eitherStrict f I)
    (h : LeftInvOn g f I) (hc : c ∈ I) (df : HasDerivWithinAt f d I c) (nz : d ≠ 0) :
    HasDerivWithinAt g (1/d) (f '' I) (f c) := by
  obtain ⟨t,e,q⟩ := p177_l21_corrected h hc df nz (proposition_3_6_6 i u h)
  have v := punctContinuous.mp t
  rw [e] at v
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using q y hy
abbrev InverseDerivativeOnImage := @lemma_4_4_1

theorem p176_l25 (i : Chapter01.BookInterval I) (u : eitherStrict f I)
    (h : LeftInvOn g f I) (df : DerivativesOn f F I)
    (t : ContinuousOn F I) (nz : ∀ x ∈ I, F x ≠ 0) :
    DerivativesOn g (fun y => 1/F (g y)) (f '' I) ∧
      ContinuousOn (fun y => 1/F (g y)) (f '' I) := by
  have m : MapsTo g (f '' I) I := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [h hx]
  refine ⟨?_,continuousOn_const.div (t.comp (proposition_3_6_6 i u h) m)
    (fun y hy => nz _ (m hy))⟩
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [h hx]
  exact lemma_4_4_1 i u h hx (df x hx) (nz x hx)
abbrev ContinuousInverseDerivative := @p176_l25

def RegularInverse (f F g : ℝ → ℝ) (I J : Set ℝ) :=
  BijOn f I J ∧ InvOn g f I J ∧ MapsTo g J I ∧
    DerivativesOn g (fun y => 1/F (g y)) J ∧ ContinuousOn (fun y => 1/F (g y)) J

theorem inverseImage (i : Chapter01.BookInterval I) (u : eitherStrict f I)
    (df : DerivativesOn f F I) (t : ContinuousOn F I) (nz : ∀ x ∈ I, F x ≠ 0) :
    Chapter01.BookInterval (f '' I) ∧ ∃ g, RegularInverse f F g I (f '' I) := by
  obtain ⟨inj,g,h,m⟩ := p152_l05 u
  exact ⟨(p152_l73 i u).mpr (fun x hx => (df x hx).continuousWithinAt),
    g,inj.bijOn_image,h,m,p176_l25 i u h.1 df t nz⟩

theorem p177_l53 (hc : c ∈ Ioo a b) (t : ContinuousOn F (Ioo a b)) (nz : F c ≠ 0) :
    ∃ δ > 0, Ioo (c-δ) (c+δ) ⊆ Ioo a b ∧
      ∀ x ∈ Ioo (c-δ) (c+δ), 0 < F c * F x := by
  have h := (t c hc).continuousAt (isOpen_Ioo.mem_nhds hc)
  have v := (continuousAt_const.mul h).eventually
    (lt_mem_nhds (show 0 < F c*F c by rw [← sq]; positivity))
  obtain ⟨δ,p,s⟩ := Metric.eventually_nhds_iff.mp (v.and (isOpen_Ioo.eventually_mem hc))
  have w (x) (m : x ∈ Ioo (c-δ) (c+δ)) :=
    s (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [m.1,m.2])
  exact ⟨δ,p,fun x m => (w x m).2,fun x m => (w x m).1⟩
abbrev LocalSlopePreservesSign := @p177_l53

theorem theorem_4_4_2 (hc : c ∈ Ioo a b) (df : DerivativesOn f F (Ioo a b))
    (t : ContinuousOn F (Ioo a b)) (nz : F c ≠ 0) :
    ∃ δ > 0, Ioo (c-δ) (c+δ) ⊆ Ioo a b ∧
      ∀ I, I = Ioo (c-δ) (c+δ) → (∀ x ∈ I, F x ≠ 0) ∧
        Chapter01.BookInterval (f '' I) ∧ ∃ g, RegularInverse f F g I (f '' I) := by
  obtain ⟨δ,p,m,w⟩ := p177_l53 hc t nz
  refine ⟨δ,p,m,?_⟩
  rintro I rfl
  have d : DerivativesOn f F (Ioo (c-δ) (c+δ)) := fun x hx => (df x (m hx)).mono m
  have k : ∀ x ∈ Ioo (c-δ) (c+δ), F x ≠ 0 :=
    fun x hx e => (w x hx).ne' (by rw [e,mul_zero])
  have i : Chapter01.BookInterval (Ioo (c-δ) (c+δ)) :=
    .inl ⟨_,_,by linarith,.inr (.inl rfl)⟩
  refine ⟨k,inverseImage i ?_ d (t.mono m) k⟩
  rcases nz.lt_or_gt with h|h
  · exact .inr ((proposition_4_2_8 ordConnected_Ioo d).2 fun x hx =>
      ((mul_pos_iff.mp (w x hx)).resolve_left fun y => h.not_gt y.1).2)
  · exact .inl ((proposition_4_2_8 ordConnected_Ioo d).1 fun x hx =>
      ((mul_pos_iff.mp (w x hx)).resolve_right fun y => h.not_gt y.1).2)
abbrev LocalRegularInverse := @theorem_4_4_2

theorem exercise_4_4_1 (df : ∀ x, HasDerivAt f (F x) x) (t : Continuous F)
    (p : ∀ x, 0 < F x) : Chapter01.BookInterval (f '' univ) ∧
    ∃ g, RegularInverse f F g univ (f '' univ) ∧ ∀ y ∈ f '' univ, 0 < 1/F (g y) := by
  have d : DerivativesOn f F univ := fun x _ => (df x).hasDerivWithinAt
  obtain ⟨j,g,h⟩ := inverseImage (.inr (.inr (.inr rfl)))
    (.inl (exercise_4_2_6 ordConnected_univ d (fun x _ => p x))) d t.continuousOn
    (fun x _ => (p x).ne')
  exact ⟨j,g,h,fun y _ => one_div_pos.mpr (p _)⟩
abbrev PositiveSlopeGlobalInverseOnRange := @exercise_4_4_1

theorem exercise_4_4_2 (i : Chapter01.BookInterval I) (b : BijOn f I J) (v : InvOn g f I J)
    (df : DerivativesOn f F I) (dg : DerivativesOn g G J) (nz : ∀ x ∈ I, F x ≠ 0) :
    ∀ y ∈ J, G y = 1/F (g y) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := b.surjOn hy
  rw [v.1 hx]
  exact exercise_4_1_10 hx (intervalCluster i hx) b v (df x hx) (nz x hx) (dg _ hy)
abbrev ChainOnlyInverseFormula := @exercise_4_4_2

theorem exercise_4_4_5 (i : Chapter01.BookInterval I) (j : Chapter01.BookInterval J)
    (h : RegularInverse f F g I J) (df : DerivativesOn f F I) (nz : ∀ x ∈ I, F x ≠ 0)
    (k : ℕ) (s : ContDiffOn ℝ k f I) : ContDiffOn ℝ k g J := by
  obtain ⟨_,_,m,d,_⟩ := h
  have a : UniqueDiffOn ℝ I := fun x hx => (intervalCluster i hx).uniqueDiffWithinAt
  have b : UniqueDiffOn ℝ J := fun y hy => (intervalCluster j hy).uniqueDiffWithinAt
  induction k with
  | zero => exact contDiffOn_zero.mpr fun y hy => (d y hy).continuousWithinAt
  | succ k ih =>
    have c := ih (s.of_le (by exact_mod_cast Nat.le_succ k))
    have u := ((contDiffOn_succ_iff_derivWithin (n := k) a).mp s).2.2
    have r : ContDiffOn ℝ k F I := u.congr (fun x hx => ((df x hx).derivWithin (a x hx)).symm)
    refine (contDiffOn_succ_iff_derivWithin (n := k) b).mpr
      ⟨fun y hy => (d y hy).differentiableWithinAt,by simp,?_⟩
    apply ((r.comp c m).inv (fun y hy => nz _ (m hy))).congr
    intro y hy
    simp only [(d y hy).derivWithin (b y hy),one_div,Pi.inv_apply,Function.comp_apply]
abbrev InverseRetainsFiniteSmoothness := @exercise_4_4_5

theorem exercise_4_4_8_a (i : Chapter01.BookInterval I) (j : Chapter01.BookInterval J)
    (u : eitherOrder f I) (b : BijOn f I J) (v : InvOn g f I J) (hx : x ∈ I)
    (d : HasDerivWithinAt g a J (f x)) (nz : a ≠ 0) : HasDerivWithinAt f (1/a) I x := by
  have strict : eitherStrict f I := u.imp
    (fun m _ h _ k l => (m h k l.le).lt_of_ne (fun e => l.ne (b.injOn h k e)))
    (fun m _ h _ k l => (m h k l.le).lt_of_ne (fun e => l.ne (b.injOn h k e.symm)))
  obtain ⟨p,q,e⟩ := p152_l11 v.1
  have s : eitherStrict g J := b.image_eq ▸ strict.imp p q
  have r := lemma_4_4_1 j s v.2 (b.mapsTo hx) d nz
  rw [b.image_eq] at e
  rwa [e,v.1 hx] at r
abbrev ReverseNonzeroInverseSlope := @exercise_4_4_8_a

theorem exercise_4_4_8_b (i : Chapter01.BookInterval I) (b : BijOn f I J) (v : InvOn g f I J)
    (hx : x ∈ I) (d : HasDerivWithinAt g 0 J (f x)) : ¬ DifferentiableWithinAt ℝ f I x := by
  intro h
  have z : HasDerivWithinAt id (0 * derivWithin f I x) I x :=
    (proposition_4_1_10 b.mapsTo h.hasDerivWithinAt d).congr_of_mem
      (fun _ m => (v.1 m).symm) hx
  have a := (intervalCluster i hx).uniqueDiffWithinAt
  have e := z.derivWithin a
  rw [derivWithin_id x I a,zero_mul] at e
  exact one_ne_zero e
abbrev FlatInverseForbidsDerivative := @exercise_4_4_8_b

end Lebl.BasicAnalysis1.Chapter04

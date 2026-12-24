import Tao.Analysis2.Chapter08.DyadicApproximation
import Tao.Analysis2.Chapter08.SimpleLinearity
import Tao.Analysis2.Chapter08.SimpleExamples
import Tao.Analysis1.Chapter11.Darboux

/-! Section 8.2, PDF 185. The nonnegative integral is the least
upper bound of the integrals of nonnegative simple minorants.
Domain and measurability hypotheses are supplied where needed. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {s : Coordinates n → ℝ}
variable {f g : Coordinates n → ℝ≥0∞}

def definition_8_2_1 {α : Type} [LE α] (Ω : Set (Coordinates n)) (f g : Coordinates n → α) :=
  ∀ x ∈ Ω, g x ≤ f x

abbrev Majorizes := @definition_8_2_1

structure Minorant (Ω : Set (Coordinates n)) (s : Coordinates n → ℝ)
    (f : Coordinates n → ℝ≥0∞) : Prop where
  simple : SimpleOn Ω s
  nonneg : ∀ x ∈ Ω, 0 ≤ s x
  below : definition_8_2_1 Ω f (fun x => ENNReal.ofReal (s x))

def minorIntegrals (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞) :=
  {t | ∃ s, Minorant Ω s f ∧ simpleIntegral Ω s = t}

def definition_8_2_2 (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞) :=
  sSup (minorIntegrals Ω f)

abbrev nonnegativeIntegral (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞) :=
  definition_8_2_2 Ω f

theorem minorantBound (h : Minorant Ω s f) : simpleIntegral Ω s ≤ nonnegativeIntegral Ω f :=
  le_sSup (s := minorIntegrals Ω f) ⟨s,h,rfl⟩

theorem integralBound {r : ℝ≥0∞} (h : ∀ s, Minorant Ω s f → simpleIntegral Ω s ≤ r) :
    nonnegativeIntegral Ω f ≤ r :=
  sSup_le (by rintro _ ⟨s,hs,rfl⟩; exact h s hs)

theorem remark_8_2_3 {I : Set ℝ} {v : ℝ → ℝ} (hi : Analysis1.Chapter11.Box I)
    (hv : Analysis1.Chapter11.Bound I v) (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞) :
    IsLUB (Analysis1.Chapter11.minors id I v) (Analysis1.Chapter11.RiemannEnvelopes I v).1 ∧
    IsLUB (minorIntegrals Ω f) (nonnegativeIntegral Ω f) :=
  ⟨(Analysis1.Chapter11.envelopes hi (Analysis1.Chapter11.positiveId I) hv).1,
    isLUB_sSup _⟩

abbrev CompareLowerIntegrals := @remark_8_2_3

theorem restrictSimple (hs : SimpleOn Ω s) (he : Lebesgue E) (hsub : E ⊆ Ω) :
    SimpleOn E s := by
  refine ⟨?_,hs.2.subset (image_mono hsub)⟩
  intro V hv
  have h := (lemma_7_4_4_c he (hs.1 V hv)).1
  rwa [← inter_assoc,inter_eq_self_of_subset_left hsub] at h

theorem remark_8_2_4 (hf : NonnegativeMeasurable Ω f) (he : Lebesgue E) (hsub : E ⊆ Ω) :
    NonnegativeMeasurable E f := by
  intro a
  have h := (lemma_7_4_4_c he (hf a)).1
  rwa [← inter_assoc,inter_eq_self_of_subset_left hsub] at h

abbrev RestrictNonnegativeMeasurable := @remark_8_2_4

theorem p185_l45 (hs : SimpleOn Ω s) (hn : ∀ x ∈ Ω, 0 ≤ s x) :
    nonnegativeIntegral Ω (fun x => ENNReal.ofReal (s x)) = simpleIntegral Ω s := by
  refine le_antisymm (integralBound ?_) (minorantBound ⟨hs,hn,fun _ _ => le_rfl⟩)
  intro t ht
  apply proposition_8_1_10_d ht.simple hs ht.nonneg
  intro x hx
  exact (ENNReal.ofReal_le_ofReal_iff (hn x hx)).mp (ht.below x hx)

abbrev SimpleIntegralAgreement := @p185_l45

theorem zeroMinorant (hΩ : Lebesgue Ω) (f : Coordinates n → ℝ≥0∞) :
    Minorant Ω (fun _ => 0) f :=
  ⟨zeroSimple hΩ,fun _ _ => le_rfl,fun _ _ => by simp⟩

theorem integralZero (hΩ : Lebesgue Ω) : nonnegativeIntegral Ω (fun _ => 0) = 0 := by
  have h := p185_l45 (zeroSimple hΩ) (fun _ _ => le_rfl)
  rw [p183_l56 (zeroSimple hΩ) (by simp [AlmostEvery,p183_l27,lemma_7_2_5_v])] at h
  simpa using h

theorem remark_8_2_5 (hΩ : Lebesgue Ω) (f : Coordinates n → ℝ≥0∞) :
    0 ≤ nonnegativeIntegral Ω f ∧
    ∃ g : Coordinates 1 → ℝ≥0∞, NonnegativeMeasurable univ g ∧
      nonnegativeIntegral univ g = ∞ := by
  have h := zeroMinorant hΩ f
  let E := onLine (Ici (0:ℝ))
  have hm : Lebesgue E := lemma_7_4_11 _ (.inr (isClosed_Ici.preimage (continuous_apply 0)))
  have hs := example_8_1_2 p171_l33.2 hm
  have hn (x : Coordinates 1) : 0 ≤ characteristic E x := by
    by_cases hx : x ∈ E <;> simp [characteristic,hx]
  refine ⟨bot_le.trans (minorantBound h),fun x => ENNReal.ofReal (characteristic E x),?_,?_⟩
  · unfold NonnegativeMeasurable
    have he : (fun x => (ENNReal.ofReal (characteristic E x):EReal)) =
        (fun x => (characteristic E x:EReal)) := by
      funext x
      rw [EReal.coe_ennreal_ofReal,max_eq_left (hn _)]
    rw [he]
    exact p178_l22.mpr hs.1
  · exact (p185_l45 hs (fun x _ => hn x)).trans p181_l50

abbrev NonnegativeRangeAndInfinity := @remark_8_2_5

theorem proposition_8_2_6_c (h : ∀ x ∈ Ω, f x ≤ g x) :
    nonnegativeIntegral Ω f ≤ nonnegativeIntegral Ω g :=
  integralBound fun _ hs => minorantBound ⟨hs.simple,hs.nonneg,
    fun x hx => (hs.below x hx).trans (h x hx)⟩

abbrev NonnegativeIntegralMonotone := @proposition_8_2_6_c

theorem integralCongr (h : EqOn f g Ω) :
    nonnegativeIntegral Ω f = nonnegativeIntegral Ω g :=
  le_antisymm (proposition_8_2_6_c fun _ hx => (h hx).le)
    (proposition_8_2_6_c fun _ hx => (h hx).ge)

end

end Tao.Analysis2.Chapter08

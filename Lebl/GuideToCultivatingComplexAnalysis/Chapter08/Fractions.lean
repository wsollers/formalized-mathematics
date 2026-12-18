import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Meromorphic
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.SphereMaps
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Identity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Chapter01 Chapter02 Chapter05
open scoped Topology OnePoint
variable {U S : Set ℂ} {a b c d f : ℂ → ℂ} {F G : ℂ → RiemannSphere}

def fractionPair (U : Set ℂ) (a b : ℂ → ℂ) :=
  Holomorphic a U ∧ Holomorphic b U ∧ ¬ EqOn b 0 U

def meromorphicMap (U : Set ℂ) (F : ℂ → RiemannSphere) :=
  ∃ f S, WithPoles f U S ∧ EqOn F (SphereExtension f S) U

def represents (U : Set ℂ) (a b : ℂ → ℂ) (F : ℂ → RiemannSphere) :=
  fractionPair U a b ∧ meromorphicMap U F ∧
    ∀ z ∈ U, b z ≠ 0 → F z = finPt (a z / b z)

lemma mapContinuous (h : meromorphicMap U F) : ContinuousOn F U := by
  obtain ⟨f,S,q,e⟩ := h
  exact (p130_l38 q).congr e

lemma extendEq {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (o : IsOpen U) (u : ContinuousOn f U) (v : ContinuousOn g U)
    (e : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g) : EqOn f g U := by
  intro z hz
  have t := (u.continuousAt (o.mem_nhds hz)).continuousWithinAt (s := ({z} : Set ℂ)ᶜ)
  exact tendsto_nhds_unique (t.tendsto.congr' (e z hz))
    ((v.continuousAt (o.mem_nhds hz)).continuousWithinAt.tendsto)

lemma sameMap (o : IsOpen U) (j : IsPreconnected U) (h : represents U a b F)
    (k : represents U c d G) :
    EqOn F G U ↔ EqOn (a*d) (c*b) U := by
  have l z (hz : z ∈ U) : ∀ᶠ x in 𝓝[≠] z, F x = G x ↔ (a*d) x = (c*b) x := by
    filter_upwards [(o.eventually_mem hz).filter_mono nhdsWithin_le_nhds,
      p200_l115 o j h.1.2.1 h.1.2.2 z hz,p200_l115 o j k.1.2.1 k.1.2.2 z hz] with x hx u v
    have m : b x ≠ 0 := u
    have n : d x ≠ 0 := v
    rw [h.2.2 x hx m,k.2.2 x hx n,OnePoint.coe_injective.eq_iff,div_eq_div_iff m n]
    rfl
  constructor
  · intro t
    apply extendEq o ((proposition_2_1_3 h.1.1).mul (proposition_2_1_3 k.1.2.1))
      ((proposition_2_1_3 k.1.1).mul (proposition_2_1_3 h.1.2.1))
    intro z hz
    filter_upwards [l z hz,(o.eventually_mem hz).filter_mono nhdsWithin_le_nhds] with _ i m
    exact i.mp (t m)
  intro t
  apply extendEq o (mapContinuous h.2.1) (mapContinuous k.2.1)
  intro z hz
  filter_upwards [l z hz,(o.eventually_mem hz).filter_mono nhdsWithin_le_nhds] with _ i m
  exact i.mpr (t m)

lemma mapOfPair (o : IsOpen U) (j : IsPreconnected U) (q : fractionPair U a b) :
    ∃ F, represents U a b F := by
  by_cases t : EqOn a 0 U
  · refine ⟨SphereExtension 0 ∅,q,⟨0,∅,?_,fun _ _ => rfl⟩,fun z hz _ => ?_⟩
    · exact ⟨empty_subset _,by simpa using o,fun _ h => h.elim,fun _ _ => differentiableAt_const _,
        fun _ h => h.elim⟩
    simp [SphereExtension,p130_l36,t hz]
  obtain ⟨h,A,B,_,x,y,w⟩ := exercise_8_2_10 o j q.1 q.2.1 t q.2.2
  have m : ¬ EqOn B 0 U := fun e => q.2.2 fun z hz => by rw [(w z hz).2.2,e hz]; simp
  have s : sparse U (poleSet U B) :=
    fun z hz => (p200_l115 o j y m z hz).mono fun _ t e => t e.2
  have k := (p206_l108_corrected o x y (fun z hz v =>
    (w z hz).1.resolve_right (not_not.mpr v)) s).1
  refine ⟨SphereExtension (A/B) (poleSet U B),q,⟨_,_,k,fun _ _ => rfl⟩,fun z hz v => ?_⟩
  obtain ⟨_,l,r⟩ := w z hz
  have u := mul_ne_zero_iff.mp (show h z * B z ≠ 0 by rwa [← r])
  have p : z ∉ poleSet U B := fun e => u.2 e.2
  simp only [SphereExtension,p130_l36,if_neg p,Pi.div_apply,l,r,mul_div_mul_left _ _ u.1]

theorem p207_l08 (o : IsOpen U) (j : IsConnected U) :
    (∀ F, meromorphicMap U F → ∃ a b, represents U a b F) ∧
    (∀ a b, fractionPair U a b → ∃ F, represents U a b F) ∧
    (∀ a b c d F G, represents U a b F → represents U c d G →
      (EqOn F G U ↔ EqOn (a*d) (c*b) U)) := by
  refine ⟨?_,fun _ _ => mapOfPair o j.isPreconnected,fun _ _ _ _ _ _ =>
    sameMap o j.isPreconnected⟩
  rintro F ⟨f,S,k,e⟩
  obtain ⟨A,B,x,y,v,_,r,_⟩ := corollary_8_2_8 o k
  refine ⟨A,B,⟨x,y,?_⟩,⟨f,S,k,e⟩,fun z hz l => ?_⟩
  · intro w
    obtain ⟨z,hz⟩ := j.nonempty
    obtain ⟨p,t,u⟩ := ((sparsePoles o k z hz).and
      ((o.eventually_mem hz).filter_mono nhdsWithin_le_nhds)).exists
    exact t ((v p u).mp (w u))
  rw [e hz,r hz]
  simp [SphereExtension,p130_l36,mt (v z hz).mpr l]
abbrev FractionFieldPresentation := @p207_l08

abbrev p207_l20 := @Chapter02.exercise_2_4_13_a
abbrev ConnectedIntegralDomain := @p207_l20

theorem p207_l40 (f : RiemannSphere → ℂ)
    (d : ∀ z, SphereHolomorphicAt (finPt ∘ f) z) : ∃ c, ∀ z, f z = c := by
  rcases exercise_5_2_26 d with ⟨w,t⟩|s
  · exact ⟨f ∞,fun z => OnePoint.coe_injective ((t z).trans (t ∞).symm)⟩
  obtain ⟨z,hz⟩ := s ∞
  simp [finPt] at hz
abbrev FiniteSphereMapsConstant := p207_l40

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08

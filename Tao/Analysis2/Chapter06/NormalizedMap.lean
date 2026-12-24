import Tao.Analysis2.Chapter06.DerivativeField

/-! Reductions for Theorem 6.7.2 (PDF 150). Translate the
output by -f(x), the input by x, then compose with the inverse
of the derivative L. The result has value zero and derivative
the identity at zero. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)} {x : RowVector n}
variable {f L : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

def p150_l24 (f : RowVector n → RowVector n) (x y : RowVector n) := f y - f x

abbrev centerOutput := @p150_l24

def p150_l28 (f : RowVector n → RowVector n) (x y : RowVector n) :=
  centerOutput f x (x+y)

abbrev centerBoth := @p150_l28

def p150_l34 (f L : RowVector n → RowVector n) (x y : RowVector n) :=
  invFun L (centerBoth f x y)

abbrev normalizeMap := @p150_l34

def translateDomain (E : Set (RowVector n)) (x : RowVector n) :=
  (fun y => x+y) ⁻¹' E

theorem translateDomainOpen (h : IsOpen E) (x : RowVector n) :
    IsOpen (translateDomain E x) := h.preimage (by fun_prop : Continuous (fun y => x+y))

theorem p150_l25 (h : DerivativeField E f A) (x : RowVector n) :
    DerivativeField E (centerOutput f x) A ∧ centerOutput f x x = 0 :=
  ⟨⟨h.domain,fun y hy => shiftedOutput (by rwa [h.domain.interior_eq])
    (h.derivative y hy) (f x),h.continuous⟩,sub_self _⟩

abbrev CenterOutputDerivative := @p150_l25

theorem p150_l30 (h : DerivativeField E f A) (hx : x ∈ E) :
    DerivativeField (translateDomain E x) (centerBoth f x) (fun y => A (x+y)) ∧
    0 ∈ translateDomain E x ∧ centerBoth f x 0 = 0 := by
  obtain ⟨hu,hv⟩ := p150_l25 h x
  have ho := translateDomainOpen h.domain x
  refine ⟨⟨ho,fun y hy => ?_,fun v => ?_⟩,by simpa [translateDomain] using hx,
    by simpa [centerBoth,p150_l28] using hv⟩
  · have hz : y ∈ interior (translateDomain E x) := by rwa [ho.interior_eq]
    have ht : x+y ∈ interior E := by rw [h.domain.interior_eq]; exact hy
    exact interiorChain hz (translatedInput hz x) ht (hu.derivative _ hy)
  · exact (h.continuous v).comp (by fun_prop : ContinuousOn (fun y => x+y)
      (translateDomain E x)) (fun _ hy => hy)

abbrev CenterBothDerivative := @p150_l30

theorem p150_l37 (h : DerivativeField E f A) (hx : x ∈ E)
    (hd : HasTotalDerivative E f x L) (hb : Bijective L) :
    DerivativeField (translateDomain E x) (normalizeMap f L x)
      (fun y => invFun L ∘ A (x+y)) ∧
    0 ∈ translateDomain E x ∧ normalizeMap f L x 0 = 0 ∧
    HasTotalDerivative (translateDomain E x) (normalizeMap f L x) 0 id := by
  obtain ⟨hu,hz,hv⟩ := p150_l30 h hx
  have hk := lemma_6_7_1 hd.2.2.1 hb
  have he := (exercise_6_4_1 hk).2.1
  have hc : DerivativeField (translateDomain E x) (normalizeMap f L x)
      (fun y => invFun L ∘ A (x+y)) := by
    refine ⟨hu.domain,fun y hy => relativeChain (mapsTo_univ _ _) (hu.derivative y hy) (he _),
      fun v => (exercise_6_1_4 hk).2.comp_continuousOn (hu.continuous v)⟩
  have ha : A x = L := lemma_6_2_4 (by rwa [h.domain.interior_eq]) (h.derivative x hx) hd
  have hi : invFun L ∘ L = id := funext (leftInverse_invFun hb.1)
  have hw := hc.derivative 0 hz
  rw [add_zero,ha,hi] at hw
  refine ⟨hc,hz,?_,hw⟩
  rw [normalizeMap,p150_l34,hv]
  exact map_zero (asLinearMap hk)

abbrev NormalizedDerivativeIdentity := @p150_l37

end

end Tao.Analysis2.Chapter06

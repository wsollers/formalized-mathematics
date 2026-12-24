import Tao.Analysis2.Chapter06.DirectionalDerivatives

/-! Definition 6.3.7, PDF 136–137, and Exercise 6.3.2.
Unlike a direction, a coordinate uses the two-sided limit. Combine
the two rays using their common derivative value and express the
line derivative component by component. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f L : RowVector n → RowVector m}
variable {x v : RowVector n} {a : RowVector m} {j : Fin n}

def definition_6_3_7 (E : Set (RowVector n)) (f : RowVector n → RowVector m)
    (x : RowVector n) (j : Fin n) (a : RowVector m) :=
  x ∈ interior E ∧ Tendsto (rayQuotient f x (basisRow j)) (𝓝[≠] 0) (𝓝 a)

abbrev HasPartial := @definition_6_3_7

def p136_l44 (E : Set (RowVector n)) (f : RowVector n → RowVector m) :=
  ∃ D : Fin n → RowVector n → RowVector m,
    (∀ j x, x ∈ E → HasPartial E f x j (D j x)) ∧ (∀ j, ContinuousOn (D j) E)

abbrev ContinuouslyDifferentiable := @p136_l44

theorem p136_l36 (hx : x ∈ interior E) :
    HasPartial E f x j a ↔ Tendsto (rayQuotient f x (basisRow j))
      (𝓝[{t : ℝ | t ≠ 0 ∧ x+t • basisRow j ∈ E}] 0) (𝓝 a) := by
  change _ ↔ Tendsto _ (𝓝[{(0:ℝ)}ᶜ ∩ {t | x+t • basisRow j ∈ E}] 0) _
  rw [nhdsWithin_inter,nhdsWithin_eq_nhds.mpr (rayStaysInside hx _),
    inf_eq_left.mpr nhdsWithin_le_nhds]
  exact ⟨And.right,fun h => ⟨hx,h⟩⟩

abbrev PartialDomainCondition := @p136_l36

theorem lineDerivative : HasDerivAt (fun t : ℝ => f (x+t • v)) a 0 ↔
    Tendsto (rayQuotient f x v) (𝓝[≠] 0) (𝓝 a) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,zero_smul,add_zero]
  rfl

theorem p136_l39 (hx : x ∈ interior E) :
    HasPartial E f x j a ↔ HasDerivAt (fun t : ℝ => f (x+t • basisRow j)) a 0 := by
  rw [lineDerivative]
  exact ⟨And.right,fun h => ⟨hx,h⟩⟩

abbrev PartialLineDerivative := @p136_l39

theorem p136_l48 (x : RowVector n) (j k : Fin n) (t : ℝ) :
    (x+t • basisRow j) k = if k = j then x k + t else x k := by
  by_cases h : k = j <;> simp [basisRowValue,h]

abbrev OtherCoordinatesFixed := @p136_l48

theorem rowTendsto {X : Type*} {F : Filter X} {g : X → RowVector m} :
    Tendsto g F (𝓝 a) ↔ ∀ i, Tendsto (fun t => g t i) F (𝓝 (a i)) := by
  constructor
  · intro h i
    exact ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).tendsto a).comp h
  · intro h
    have ht : Tendsto (fun t => (g t).ofLp) F (𝓝 a.ofLp) := tendsto_pi_nhds.mpr h
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).tendsto _).comp ht

theorem rowDerivative {g : ℝ → RowVector m} {t : ℝ} :
    HasDerivAt g a t ↔ ∀ i, HasDerivAt (fun s => g s i) (a i) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,rowTendsto]
  simp only [hasDerivAt_iff_tendsto_slope_zero,PiLp.smul_apply,PiLp.sub_apply]

theorem p136_l52 (hx : x ∈ interior E) :
    HasPartial E f x j a ↔
      ∀ i, HasDerivAt (fun t : ℝ => f (x+t • basisRow j) i) (a i) 0 := by
  rw [p136_l39 hx,rowDerivative]

abbrev PartialDerivativeComponents := @p136_l52

theorem oppositeRay (t : ℝ) :
    rayQuotient f x (-v) t = -rayQuotient f x v (-t) := by
  simp [rayQuotient,smul_neg,neg_smul]

theorem exercise_6_3_2 :
    HasPartial E f x j a ↔
      HasDirectional E f x (basisRow j) a ∧ HasDirectional E f x (-basisRow j) (-a) := by
  constructor
  · rintro ⟨hx,h⟩
    rw [← nhdsLT_sup_nhdsGT,tendsto_sup] at h
    refine ⟨⟨hx,h.2⟩,hx,?_⟩
    have he := (h.1.comp negativeRight).neg
    exact he.congr' (.of_forall fun t => (oppositeRay t).symm)
  · rintro ⟨⟨hx,hp⟩,_,hm⟩
    refine ⟨hx,?_⟩
    rw [← nhdsLT_sup_nhdsGT,tendsto_sup]
    refine ⟨?_,hp⟩
    simpa only [Function.comp_def,oppositeRay,neg_neg] using (hm.comp negativeLeft).neg

abbrev PartialFromTwoDirections := @exercise_6_3_2

theorem p137_l29 (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L) (j : Fin n) :
    HasPartial E f x j (L (basisRow j)) ∧ HasDirectional E f x (basisRow j) (L (basisRow j)) ∧
      HasDirectional E f x (-basisRow j) (-(L (basisRow j))) := by
  have hp := lemma_6_3_5 hx hd (basisRow j)
  have hm := lemma_6_3_5 hx hd (-basisRow j)
  have he : L (-basisRow j) = -L (basisRow j) := map_neg (asLinearMap hd.2.2.1) _
  rw [he] at hm
  exact ⟨exercise_6_3_2.mpr ⟨hp,hm⟩,hp,hm⟩

abbrev TotalImpliesPartial := @p137_l29

theorem p137_l36 (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L)
    (D : Fin n → RowVector m) (h : ∀ j, HasPartial E f x j (D j)) (v : RowVector n) :
    HasDirectional E f x v (∑ j, v j • D j) := by
  have he (j : Fin n) : D j = L (basisRow j) :=
    tendsto_nhds_unique (h j).2 (p137_l29 hx hd j).1.2
  simp_rw [he]
  rw [← p130_l27 hd.2.2.1]
  exact lemma_6_3_5 hx hd v

abbrev DirectionalFromPartialValues := @p137_l36

end

end Tao.Analysis2.Chapter06

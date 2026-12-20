import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Metric Chapter01 Chapter02
open scoped Topology ContDiff

-- Straighten a regular level by adding just its nonlinear remainder.
-- The inverse chart is analytic and the projection is along the chosen
-- direction, not necessarily a Euclidean normal.
lemma retract_level {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {r : X → 𝕜} {p u : X} (a : AnalyticAt 𝕜 r p)
    (z : r p = 0) (h : fderiv 𝕜 r p u = 1) :
    ∃ T : X → X, AnalyticAt 𝕜 T p ∧ T p = p ∧
      (∀ᶠ x in 𝓝 p, r (T x) = 0 ∧ ∃ t : 𝕜, T x = x + t • u) ∧
      ∀ᶠ y in 𝓝 p, r y = 0 → ∀ x : X, (∃ t : 𝕜, y = x + t • u) → T x = y := by
  let L := fderiv 𝕜 r p
  let P (x : X) := x - L (x-p) • u
  let A (x : X) := x + (r x - L (x-p)) • u
  have ap : A p = p := by simp [A,z]
  have pp : P p = p := by simp [P]
  have l : AnalyticAt 𝕜 (fun x => L (x-p)) p :=
    (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have aa : AnalyticAt 𝕜 A p := analyticAt_id.add ((a.sub l).smul analyticAt_const)
  have pa : AnalyticAt 𝕜 P p := analyticAt_id.sub (l.smul analyticAt_const)
  let J := ContinuousLinearEquiv.refl 𝕜 X
  have da : HasStrictFDerivAt A (J : X →L[𝕜] X) p := by
    have dr : HasStrictFDerivAt r L p := a.hasStrictFDerivAt
    have dl : HasStrictFDerivAt (fun x => L (x-p)) L p := by
      simpa only [map_sub] using (L.hasStrictFDerivAt (x := p)).sub_const (L p)
    simpa [J,A] using! (hasStrictFDerivAt_id p (𝕜 := 𝕜)).add ((dr.sub dl).smul_const u)
  let B := da.localInverse A J p
  have bp : B p = p := by simpa [B,ap] using da.localInverse_apply_image
  have ba : AnalyticAt 𝕜 B (P p) := by
    rw [pp,← ap]
    exact (da.toOpenPartialHomeomorph A).analyticAt_symm' (i := J)
      da.mem_toOpenPartialHomeomorph_source aa da.hasFDerivAt.fderiv
  have inv : ∀ᶠ y in 𝓝 p, A (B y) = y := by simpa [B,ap] using da.eventually_right_inverse
  have t : Tendsto P (𝓝 p) (𝓝 p) := by simpa [pp] using pa.continuousAt.tendsto
  have lu : L u = 1 := h
  refine ⟨B ∘ P,ba.comp pa,by simp [pp,bp],?_,?_⟩
  · filter_upwards [t.eventually inv] with x e
    let y := B (P x)
    change A y = P x at e
    have eq := congrArg L e
    simp only [A,P,map_add,map_sub,map_smul,lu,smul_eq_mul,mul_one] at eq
    have yz : r y = 0 := by linear_combination eq
    refine ⟨yz,L (y-p) - L (x-p),?_⟩
    change y = x + _ • u
    unfold A P at e
    rw [yz,zero_sub,neg_smul,← sub_eq_add_neg] at e
    calc
      y = y - L (y-p) • u + L (y-p) • u := (sub_add_cancel _ _).symm
      _ = x + (L (y-p) - L (x-p)) • u := by rw [e]; module
  · filter_upwards [da.eventually_left_inverse] with y e hy x ex
    obtain ⟨t,rfl⟩ := ex
    have k : A (x + t • u) = P x := by
      simp only [A,hy,P,map_sub,map_add,map_smul,smul_eq_mul,lu]
      module
    rw [Function.comp_apply,← k]
    exact e

variable {n : ℕ} {M : Set (Space n)} {p : Space n}
  {r : Space n → ℝ} {R : Space n × Space n → ℂ}

lemma diagonal_deriv (hr : AnalyticAt ℝ r p) (hR : AnalyticAt ℂ R (p106_l42 p))
    (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x) (v : Space n) :
    fderiv ℂ R (p106_l42 p) (p106_l42 v) = (fderiv ℝ r p v : ℂ) := by
  have q : R ∘ (diagonalForm n).e =ᶠ[𝓝 p] ofRealCLM ∘ r := e
  have d := q.fderiv_eq (𝕜 := ℝ)
  erw [fderiv_comp _ (hR.differentiableAt.restrictScalars ℝ)
    (diagonalForm n).e.differentiableAt,show fderiv ℝ p106_l42 p = (diagonalForm n).e from (diagonalForm n).e.fderiv,
    hR.differentiableAt.fderiv_restrictScalars ℝ,
    fderiv_comp _ ofRealCLM.differentiableAt hr.differentiableAt,ContinuousLinearMap.fderiv] at d
  exact DFunLike.congr_fun d v

-- Retractions of the real and complex equations along the same real
-- transversal agree on the diagonal. Thus a vanishing assertion on the
-- hypersurface reduces to uniqueness on a full real form.
theorem proposition_3_2_8_unique (hr : DefiningFunction ω M p r)
    (a : AnalyticAt ℂ R (p106_l42 p)) (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x)
    {G : Space n × Space n → ℂ} (b : AnalyticAt ℂ G (p106_l42 p))
    (z : ∀ᶠ x in 𝓝 p, x ∈ M → G (p106_l42 x) = 0) :
    ∀ᶠ q in 𝓝 (p106_l42 p), R q = 0 → G q = 0 := by
  obtain ⟨m,V,hV,_,d,h⟩ := hr
  have dr := (d.contDiffAt hV).analyticAt
  obtain ⟨nz,l⟩ := h p (mem_of_mem_nhds hV)
  have rp := l.mp m
  have hn : (fderiv ℝ r p).toLinearMap ≠ 0 :=
    fun w => nz (ContinuousLinearMap.ext fun x => DFunLike.congr_fun w x)
  obtain ⟨u,hu⟩ := LinearMap.surjective hn 1
  change fderiv ℝ r p u = 1 at hu
  have eq : R (p106_l42 p) = 0 := by rw [e.self_of_nhds,rp,ofReal_zero]
  obtain ⟨T,at',tp,rt,_⟩ := retract_level dr rp hu
  obtain ⟨Q,aq,qp,_,uniq⟩ := retract_level a eq
    (u := p106_l42 u) (by rw [diagonal_deriv dr a e,hu,ofReal_one])
  have t : Tendsto T (𝓝 p) (𝓝 p) := by simpa [tp] using at'.continuousAt.tendsto
  have c : Continuous (@p106_l42 n) := (diagonalForm n).e.continuous
  have q : ∀ᶠ x in 𝓝 p, (G ∘ Q) (p106_l42 x) = 0 := by
    filter_upwards [rt,t.eventually e,t.eventually z,t hV,
      t.eventually ((c.tendsto p).eventually uniq)] with x hT et zt vt ut
    have r0 : R (p106_l42 (T x)) = 0 := by rw [et,hT.1,ofReal_zero]
    have qx : Q (p106_l42 x) = p106_l42 (T x) := by
      obtain ⟨s,hs⟩ := hT.2
      refine ut r0 _ ⟨(s:ℂ),?_⟩
      change (diagonalForm n).e (T x) = (diagonalForm n).e x + (s:ℂ) • (diagonalForm n).e u
      rw [hs,map_add,map_smul,Complex.coe_smul]
    rw [Function.comp_apply,qx]
    exact zt ((h _ vt).2.mpr hT.1)
  have b' : AnalyticAt ℂ G (Q (p106_l42 p)) := by rwa [qp]
  obtain ⟨s,hs,reg⟩ := (b'.comp aq).exists_ball_analyticOnNhd
  have id := (diagonalForm n).unique ⟨isOpen_ball,isConnected_ball hs⟩
    reg.differentiableOn (differentiableOn_const 0) (a := p) (mem_ball_self hs) q
  filter_upwards [uniq,ball_mem_nhds (p106_l42 p) hs] with y uy hy ry
  have yy := uy ry y ⟨0,by simp⟩
  simpa [yy] using id hy
abbrev UniquenessOfPolarizedLevel := @proposition_3_2_8_unique

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03

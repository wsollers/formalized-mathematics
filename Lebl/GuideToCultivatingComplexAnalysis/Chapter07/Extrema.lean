import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Lifts
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Modulus
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Complex Filter Metric InnerProductSpace Bornology Chapter02 Chapter03
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {u v : ℂ → ℝ} {F : ℂ → ℂ} {p : ℂ}

lemma hc (a : ℝ) : Harmonic (fun _ => a) U :=
  fun _ _ => (analyticAt_const (v := (a:ℂ)) (𝕜 := ℂ)).harmonicAt_re

theorem p169_l48 : Harmonic re univ ∧ re 1 ≠ re 0 ∧ ∀ t : ℝ, re (t * I) = 0 :=
  ⟨fun _ _ => (analyticAt_id (𝕜 := ℂ)).harmonicAt_re,by simp,by simp⟩
abbrev NonisolatedHarmonicZeros := p169_l48

theorem theorem_7_1_10 (c : IsPreconnected U) (h : Harmonic u U)
    (o : IsOpen V) (s : V ⊆ U) (n : V.Nonempty) (e : EqOn u 0 V) : EqOn u 0 U := by
  obtain ⟨z,hz⟩ := n
  exact (p167_l15 h).eqOn_zero_of_preconnected_of_eventuallyEq_zero c (s hz)
    (e.eventuallyEq_of_mem (o.mem_nhds hz))
abbrev HarmonicIdentity := @theorem_7_1_10

lemma flatMax (h : HarmonicAt u p) (m : IsLocalMax u p) : u =ᶠ[𝓝 p] fun _ => u p := by
  obtain ⟨G,d,e⟩ := localLift h
  have k : IsLocalMax (norm ∘ (exp ∘ G)) p := by
    filter_upwards [m,e] with z l r
    simpa only [Function.comp_apply,norm_exp,Real.exp_le_exp] using
      (show (G z).re ≤ (G p).re from r.le.trans (l.trans e.eq_of_nhds.ge))
  have a := Complex.eventually_eq_of_isLocalMax_norm
    (d.eventually_analyticAt.mono fun z hz => hz.differentiableAt.cexp) k
  filter_upwards [a,e] with z l r
  rw [← r,← e.eq_of_nhds]
  simpa [norm_exp] using congrArg norm l

theorem theorem_7_1_11 (c : IsPreconnected U) (h : Harmonic u U) (hp : p ∈ U)
    (m : IsLocalMax u p ∨ IsLocalMin u p) : ∀ z ∈ U, u z = u p := by
  have e : u =ᶠ[𝓝 p] fun _ => u p := by
    rcases m with m | m
    · exact flatMax (h p hp) m
    · simpa [Filter.EventuallyEq] using flatMax (u := -u) (h.neg p hp)
        (m.mono fun z hz => neg_le_neg hz)
  exact fun _ hz => (p167_l15 h).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := u p)) c hp e hz
abbrev HarmonicExtremum := @theorem_7_1_11

theorem exercise_7_1_10 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic F U)
    (hp : p ∈ U) (m : IsLocalMax (norm ∘ F) p) : ∀ z ∈ U, F z = F p := by
  apply propagate o c ((p027_l15 o).mp d) hp
  by_cases n : F p = 0
  · filter_upwards [m] with w hw
    simpa [n] using hw
  have a : HarmonicAt (fun z => (conj (F p)*F z).re) p :=
    ((analyticAt_const (v := conj (F p))).mul
      (((p027_l15 o).mp d).analyticAt (o.mem_nhds hp))).harmonicAt_re
  have b := flatMax a (by
    filter_upwards [m] with w hw
    refine (re_le_norm _).trans ?_
    rw [norm_mul,norm_conj,Complex.conj_mul',← ofReal_pow,ofReal_re,sq]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  filter_upwards [m,b] with w hw bw
  change ‖F w‖ ≤ ‖F p‖ at hw
  apply sub_eq_zero.mp
  apply normSq_eq_zero.mp
  rw [normSq_sub,normSq_eq_norm_sq,normSq_eq_norm_sq]
  simp [mul_re] at bw ⊢
  apply le_antisymm
  · nlinarith [sq_le_sq₀ (norm_nonneg (F w)) (norm_nonneg (F p)) |>.mpr hw,
    normSq_eq_norm_sq (F p),normSq_apply (F p)]
  · nlinarith [normSq_eq_norm_sq (F w),normSq_apply (F w),normSq_eq_norm_sq (F p),normSq_apply (F p),sq_nonneg ((F w).re-(F p).re), sq_nonneg ((F w).im-(F p).im)]
abbrev MaximumModulusFromHarmonic := @exercise_7_1_10

lemma boundaryMax (o : IsOpen U) (b : IsBounded U) (n : U.Nonempty)
    (k : ContinuousOn u (closure U)) (h : Harmonic u U) :
    ∃ p ∈ frontier U, ∀ z ∈ closure U, u z ≤ u p := by
  obtain ⟨x,hx,m⟩ := b.isCompact_closure.exists_isMaxOn (n.mono subset_closure) k
  let T := closure U ∩ u ⁻¹' Ici (u x)
  have ct : IsCompact T :=
    k.upperSemicontinuousOn.isCompact_inter_preimage_Ici b.isCompact_closure _
  obtain ⟨p,⟨hp,e⟩,l⟩ := ct.exists_isMaxOn ⟨x,hx,show u x ≤ u x from le_rfl⟩ continuous_re.continuousOn
  change u x ≤ u p at e
  refine ⟨p,⟨hp,?_⟩,fun z hz => (m hz).trans e⟩
  intro i
  have a := mem_interior_iff_mem_nhds.mp i
  have t := flatMax (h p (interior_subset i))
    ((eventually_mem_set.mpr a).mono fun w hw => (m (subset_closure hw)).trans e)
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (t.and (eventually_mem_set.mpr a))
  have j := s (show p + (r/2:ℝ) ∈ ball p r by
    simp [mem_ball,dist_eq_norm,Real.norm_eq_abs,abs_of_pos (half_pos hr),abs_of_pos hr,hr])
  have := l (show p + (r/2:ℝ) ∈ T from ⟨subset_closure j.2,e.trans j.1.ge⟩)
  simp at this; linarith

theorem exercise_7_1_11 (o : IsOpen U) (b : IsBounded U) (n : U.Nonempty)
    (k : ContinuousOn u (closure U)) (h : Harmonic u U) :
    (∃ p ∈ frontier U, ∀ z ∈ closure U, u z ≤ u p) ∧
    (∃ p ∈ frontier U, ∀ z ∈ closure U, u p ≤ u z) := by
  exact ⟨boundaryMax o b n k h,by simpa using boundaryMax o b n k.neg h.neg⟩
abbrev BoundaryExtrema := @exercise_7_1_11

theorem exercise_7_1_12 {x : ℝ} (h : Harmonic u U) (c : IsConnected (ofReal ⁻¹' U))
    (hx : (x:ℂ) ∈ U) (a : x ∈ closure ({t : ℝ | (t:ℂ) ∈ U ∧ u t = 0} \ {x})) :
    ∀ t : ℝ, (t:ℂ) ∈ U → u t = 0 := by
  have d : AnalyticOnNhd ℝ (u ∘ ofReal) (ofReal ⁻¹' U) :=
    fun t ht => (p167_l15 h _ ht).comp (ofRealCLM.analyticAt t)
  exact fun _ ht => d.eqOn_zero_of_preconnected_of_mem_closure c.isPreconnected
    (show x ∈ ofReal ⁻¹' U from hx)
    (closure_mono (t := {t : ℝ | (u ∘ ofReal) t = 0} \ {x}) (fun t ht => ⟨ht.1.2,ht.2⟩) a) ht
abbrev RealSliceIdentity := @exercise_7_1_12

theorem exercise_7_1_13 (o : IsOpen U) (c : IsConnected U) (h : Harmonic u U) :
    (IsOpen (u '' U) ∧ OrdConnected (u '' U)) ∨ ∃ a, u '' U = {a} := by
  have i := (c.isPreconnected.image u h.contDiffOn.continuousOn).ordConnected
  by_cases e : ∃ a, ∀ z ∈ U, u z = a
  · obtain ⟨a,e⟩ := e
    obtain ⟨p,hp⟩ := c.nonempty
    exact Or.inr ⟨a,Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact e z hz)
      (singleton_subset_iff.mpr ⟨p,hp,e p hp⟩)⟩
  refine Or.inl ⟨isOpen_iff_mem_nhds.mpr ?_,i⟩
  rintro _ ⟨p,hp,rfl⟩
  have a : ∃ z ∈ U, u z < u p := by
    by_contra! m
    exact e ⟨_,theorem_7_1_11 c.isPreconnected h hp (Or.inr ((o.eventually_mem hp).mono m))⟩
  have b : ∃ z ∈ U, u p < u z := by
    by_contra! m
    exact e ⟨_,theorem_7_1_11 c.isPreconnected h hp (Or.inl ((o.eventually_mem hp).mono m))⟩
  obtain ⟨x,hx,l⟩ := a
  obtain ⟨y,hy,r⟩ := b
  exact mem_of_superset (Icc_mem_nhds l r) (i.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
abbrev HarmonicImageInterval := @exercise_7_1_13

theorem p167_l39 (o : IsOpen U) (c : IsConnected U) (d : Holomorphic F U)
    (h : Harmonic (norm ∘ F) U) : ∃ a, ∀ z ∈ U, F z = a := by
  obtain ⟨p,hp⟩ := c.nonempty
  by_cases n : F p = 0
  · have t := theorem_7_1_11 c.isPreconnected h hp
      (Or.inr (Eventually.of_forall (fun z => by simpa [n] using norm_nonneg (F z))))
    exact ⟨0,fun z hz => by simpa [n] using t z hz⟩
  let G := fun z => conj (F p) * F z
  have a := (p166_l60 o (F := G) (fun z hz => (d z hz).const_mul _)).1
  have b := a.sub (h.const_smul (c := ‖F p‖))
  have m (z) : (G z).re ≤ ‖F p‖ * ‖F z‖ := by
    simpa [G,norm_mul] using re_le_norm (G z)
  have e : (G p).re = ‖F p‖ * ‖F p‖ := by simp [G,Complex.conj_mul',sq]
  have t := theorem_7_1_11 c.isPreconnected b hp (Or.inl
    (Eventually.of_forall fun z => by simpa [e] using sub_nonpos.mpr (m z)))
  obtain ⟨a,k⟩ := exercise_2_1_5 o c.isPreconnected (f := G) (fun z hz => (d z hz).const_mul _) (by
    intro z hz
    have j : (G z).re = ‖G z‖ := by
      rw [show ‖G z‖ = ‖F p‖ * ‖F z‖ by simp [G,norm_mul]]
      exact sub_eq_zero.mp (by simpa [e] using t z hz)
    have l := normSq_eq_norm_sq (G z)
    rw [normSq_apply,← j] at l; nlinarith)
  exact ⟨F p,fun z hz => mul_left_cancel₀ (by simpa using n : conj (F p) ≠ 0)
    ((k z hz).trans (k p hp).symm)⟩
abbrev HarmonicModulusRigid := @p167_l39

theorem exercise_7_1_6 (o : IsOpen U) (c : IsConnected U) (d : Holomorphic F U)
    (h : Harmonic (fun z => ‖F z‖^2) U) : ∃ a, ∀ z ∈ U, F z = a := by
  obtain ⟨p,hp⟩ := c.nonempty
  have a := (p166_l60 o (F := fun z => 2 * conj (F p) * F z)
    (fun z hz => (d z hz).const_mul _)).1
  have b : Harmonic (fun z => ‖F z - F p‖^2) U := by
    refine harmCongr o ((h.sub a).add (hc (‖F p‖^2))) ?_
    intro z _
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,← normSq_eq_norm_sq,
      normSq_sub,mul_re,mul_im,conj_re,conj_im,Complex.re_ofNat,Complex.im_ofNat]; ring
  have t := theorem_7_1_11 c.isPreconnected b hp
    (Or.inr (Eventually.of_forall fun z => by simpa using sq_nonneg ‖F z - F p‖))
  exact ⟨F p,fun z hz => by simpa [sub_eq_zero] using t z hz⟩
abbrev HarmonicSquaredModulus := @exercise_7_1_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

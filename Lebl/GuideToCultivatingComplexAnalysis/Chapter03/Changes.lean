import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Circuits
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Partitions
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Termwise
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Function MeasureTheory Chapter01 Chapter02
open scoped Topology ComplexConjugate

variable {a b c d s t : ℝ} {γ α : ℝ → ℂ} {f g F : ℂ → ℂ} {U : Set ℂ}

def definition_3_2_1 (F f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ z ∈ U, HasDerivAt F (f z) z
abbrev Primitive := definition_3_2_1

theorem exercise_3_2_1 (hu : PlaneDomain U) (p : Holomorphic F U) (q : Holomorphic g U)
    (e : EqOn (deriv F) (deriv g) U) : ∃ C, ∀ z ∈ U, F z = g z + C := by
  obtain ⟨C,h⟩ := hu.1.exists_is_const_of_deriv_eq_zero hu.2.isPreconnected
    (((p027_l15 hu.1).mp p).sub ((p027_l15 hu.1).mp q)) (fun z hz => by
      rw [deriv_sub (p z hz) (q z hz), e hz, sub_self]; rfl)
  exact ⟨C,fun z hz => (sub_eq_iff_eq_add'.mp (h z hz))⟩
abbrev ComparePrimitives := @exercise_3_2_1

theorem proposition_3_2_2 (hu : PlaneDomain U) (p : Primitive F f U) (q : Primitive g f U) :
    ∃ C, ∀ z ∈ U, F z = g z + C :=
  exercise_3_2_1 hu (fun z hz => (p z hz).differentiableAt)
    (fun z hz => (q z hz).differentiableAt) fun z hz => (p z hz).deriv.trans (q z hz).deriv.symm
abbrev PrimitiveConstant := @proposition_3_2_2

theorem remark_3_2_4 (hu : IsOpen U) (p : Primitive F f U) : DifferentiableOn ℂ f U := by
  have h : DifferentiableOn ℂ F U := fun z hz => (p z hz).differentiableAt.differentiableWithinAt
  exact (h.deriv hu).congr fun z hz => (p z hz).deriv.symm
abbrev PrimitiveImpliesSmoothIntegrand := @remark_3_2_4

theorem theorem_3_2_3 {r : Bool} (h : Pieces r γ a b) (m : MapsTo γ (Icc a b) U)
    (k : ContinuousOn f U) (p : Primitive F f U) :
    Line γ a b f = F (γ b) - F (γ a) := by
  have cf : ContinuousOn F U := fun z hz => (p z hz).continuousAt.continuousWithinAt
  unfold Line definition_3_1_3
  induction h with
  | arc lt v c cv D nz =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lt.le (cf.comp c m) ?_
      (Pieces.int (.arc lt v c cv D nz) (k.mono m.image_subset))
    intro t ht
    rw [(D t ht).deriv]
    simpa [smul_eq_mul, mul_comm] using (p _ (m (Ioo_subset_Icc_self ht))).scomp t (D t ht)
  | join P Q l r =>
    have u := m.mono_left (Icc_subset_Icc le_rfl Q.lt.le)
    have w := m.mono_left (Icc_subset_Icc P.lt.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals (P.int (k.mono u.image_subset))
      (Q.int (k.mono w.image_subset)), l u, r w]; abel
abbrev EndpointFormula := @theorem_3_2_3

theorem Pieces.sub {r : Bool} (h : Pieces r γ a b) (l : a ≤ s) (e : s < t) (u : t ≤ b) :
    Pieces r γ s t := by
  induction h generalizing s t with
  | arc _ v c cv D nz =>
    exact .arc e v (c.mono (Icc_subset_Icc l u)) (cv.mono (Icc_subset_Icc l u))
      (fun _ ht => D _ (Ioo_subset_Ioo l u ht)) (fun hr _ ht => nz hr _ (Icc_subset_Icc l u ht))
  | @join a b c P Q L R =>
    rcases le_or_gt t b with x|x
    · exact L l e x
    rcases le_or_gt b s with y|y
    · exact R y e u
    exact (L l y le_rfl).join (R le_rfl x u)

theorem p056_l19 (h : RegularPath γ a b) (i : InjOn γ (Icc a b)) :
    ContinuousOn (invFunOn γ (Icc a b)) (γ '' Icc a b) := by
  rw [continuousOn_iff_isClosed]
  intro K hk
  refine ⟨γ '' (Icc a b ∩ K), ((isCompact_Icc.inter_right hk).image_of_continuousOn
    ((p052_l28 h).mono inter_subset_left)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz,x,hx,rfl⟩
    rw [mem_preimage, i.leftInvOn_invFunOn hx] at hz
    exact ⟨⟨x,⟨hx,hz⟩,rfl⟩, x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,hk⟩,rfl⟩,_⟩
    exact ⟨show invFunOn γ (Icc a b) (γ x) ∈ K by rwa [i.leftInvOn_invFunOn hx], x,hx,rfl⟩
abbrev InvertCompactArc := @p056_l19

def Change (γ α : ℝ → ℂ) (a b c d : ℝ) (u : ℝ → ℝ) :=
  ContinuousOn u (Icc c d) ∧ u '' Icc c d = Icc a b ∧ EqOn (γ ∘ u) α (Icc c d) ∧
  (StrictMonoOn u (Icc c d) ∨ StrictAntiOn u (Icc c d))

theorem exercise_3_1_5_a (h : RegularPath γ a b) (p : RegularPath α c d)
    (i : InjOn γ (Icc a b)) (j : InjOn α (Icc c d))
    (e : α '' Icc c d = γ '' Icc a b) : ∃ u, Change γ α a b c d u := by
  let u := invFunOn γ (Icc a b) ∘ α
  have m : MapsTo α (Icc c d) (γ '' Icc a b) := e ▸ mapsTo_image _ _
  have cu : ContinuousOn u (Icc c d) := (p056_l19 h i).comp (p052_l28 p) m
  have eq : EqOn (γ ∘ u) α (Icc c d) := fun _ ht => invFunOn_eq (m ht)
  have inj : InjOn u (Icc c d) := fun x hx y hy E =>
    j hx hy ((eq hx).symm.trans ((congrArg γ E).trans (eq hy)))
  refine ⟨u,cu,Subset.antisymm (image_subset_iff.mpr fun x hx => invFunOn_mem (m hx)) ?_,
    eq,cu.strictMonoOn_of_injOn_Icc' (Pieces.lt p).le inj⟩
  intro t ht
  obtain ⟨x,hx,ex⟩ := e.symm ▸ (show γ t ∈ γ '' Icc a b from ⟨t,ht,rfl⟩)
  exact ⟨x,hx,by simp only [u,comp_apply,ex,i.leftInvOn_invFunOn ht]⟩
abbrev ArcTimeChange := @exercise_3_1_5_a

theorem exercise_3_1_5_b (h : RegularPath γ a b) (p : RegularPath α c d)
    {u : ℝ → ℝ} (k : Change γ α a b c d u) :
    Line α c d (fun _ => 1) = γ (u d) - γ (u c) ∧
    Line γ a b (fun _ => 1) = γ b - γ a := by
  have one : Primitive id (fun _ => 1) univ := fun z _ => hasDerivAt_id z
  rw [theorem_3_2_3 p (mapsTo_univ _ _) continuousOn_const one,
      theorem_3_2_3 h (mapsTo_univ _ _) continuousOn_const one]
  exact ⟨congrArg₂ (· - ·) (k.2.2.1 (right_mem_Icc.mpr (Pieces.lt p).le)).symm
    (k.2.2.1 (left_mem_Icc.mpr (Pieces.lt p).le)).symm, rfl⟩
abbrev ConstantIntegrandChange := @exercise_3_1_5_b

theorem lineSplit (h : RegularPath γ a b) (hf : ContinuousOn f (γ '' Icc a b))
    {x y z : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    Line γ x y f + Line γ y z f = Line γ x z f := by
  have j := Pieces.int h hf
  exact intervalIntegral.integral_add_adjacent_intervals
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hx hy))
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hy hz))

theorem arcSplit (h : RegularPath γ a b) {x y z : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    Length γ x y + Length γ y z = Length γ x z := by
  have j := Pieces.integrable h (fun _ v => ‖v‖) (fun _ _ _ _ cv => cv.norm)
  exact intervalIntegral.integral_add_adjacent_intervals
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hx hy))
    (j.mono_set (by rw [uIcc_of_le (Pieces.lt h).le]; exact uIcc_subset_Icc hy hz))

theorem localError (h : RegularPath γ a b) (hf : ContinuousOn f (γ '' Icc a b))
    (x : ℂ) {ε : ℝ} (k : ∀ t ∈ Icc a b, ‖f (γ t) - x‖ ≤ ε) :
    ‖Line γ a b f - x * (γ b - γ a)‖ ≤ ε * Length γ a b := by
  have e := theorem_3_2_3 h (mapsTo_univ _ _) continuousOn_const
    (show Primitive id (fun _ => 1) univ from fun z _ => hasDerivAt_id z)
  change Line γ a b (fun _ => 1) = γ b - γ a at e
  have z := (proposition_3_1_8 h (hf.sub (continuousOn_const (c := x)))).2 ε
    (by rintro _ ⟨t,ht,rfl⟩; exact k t ht)
  rw [← e]
  unfold Line definition_3_1_3 at *
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (Pieces.int h hf) ((Pieces.int h continuousOn_const).const_mul _)]
  simpa [sub_mul] using z

open Chapter01.Riemann in
theorem exercise_3_1_5_c (h : RegularPath γ a b) (p : RegularPath α c d)
    (hf : ContinuousOn f (γ '' Icc a b)) {u : ℝ → ℝ}
    (k : Change γ α a b c d u) :
    Line α c d f = Line γ (u c) (u d) f := by
  obtain ⟨cu,onU,e,mono⟩ := k
  have m : MapsTo u (Icc c d) (Icc a b) := mapsTo_iff_image_subset.mpr onU.le
  have cf : ContinuousOn f (α '' Icc c d) := hf.mono <| by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨u t,m ht,e ht⟩
  let σ : ℝ := if u c ≤ u d then 1 else -1
  have cd := Pieces.lt p
  have l := left_mem_Icc.mpr cd.le
  have r := right_mem_Icc.mpr cd.le
  suffices B : ∀ ε : ℝ, 0 < ε → ‖Line α c d f - Line γ (u c) (u d) f‖ ≤
      ε * (Length α c d + σ * Length γ (u c) (u d)) by
    have L := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const
        (Length α c d + σ * Length γ (u c) (u d))) (eventually_mem_nhdsWithin.mono (fun _ ht => B _ ht))
    simpa [sub_eq_zero] using L
  intro ε he
  obtain ⟨δ,hδ,w⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (cf.comp (p052_l28 p) (mapsTo_image _ _))) ε he
  obtain ⟨P,hP⟩ := smallGrid cd.le hδ
  suffices ∀ {x y}, (q : Partition x y) → q.fine δ → x ∈ Icc c d → y ∈ Icc c d →
      ‖Line α x y f - Line γ (u x) (u y) f‖ ≤ ε * (Length α x y + σ * Length γ (u x) (u y))
      from this P hP l r
  intro x y q
  induction q with
  | point => simp [Line, definition_3_1_3, Length, p057_l93]
  | @cell x y lt =>
    intro small hx hy
    have sub := Icc_subset_Icc hx.1 hy.2
    have osc : ∀ t ∈ Icc x y, ‖f (α t) - f (α x)‖ ≤ ε := by
      intro t ht
      rw [← dist_eq_norm]
      exact (w _ (sub ht) _ hx (by
        change y-x < δ at small
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])).le
    have A := localError (Pieces.sub p hx.1 lt hy.2) (cf.mono (image_mono sub)) _ osc
    have B : ∀ t ∈ uIcc (u x) (u y), ‖f (γ t) - f (α x)‖ ≤ ε := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := intermediate_value_uIcc
        (show ContinuousOn u (uIcc x y) by rw [uIcc_of_le lt.le]; exact cu.mono sub) ht
      rw [uIcc_of_le lt.le] at hs
      rw [show γ (u s) = α s from e (sub hs)]
      exact osc s hs
    have C : ‖Line γ (u x) (u y) f - f (α x) * (α y - α x)‖ ≤
        ε * (σ * Length γ (u x) (u y)) := by
      rw [← show γ (u y) = α y from e hy, ← show γ (u x) = α x from e hx]
      rw [← show γ (u x) = α x from e hx] at B
      rcases mono with M|M
      · have E := M hx hy lt
        rw [uIcc_of_le E.le] at B
        rw [show σ = 1 by simp [σ,(M l r cd).le], one_mul]
        exact localError (Pieces.sub h (m hx).1 E (m hy).2)
          (hf.mono (image_mono (Icc_subset_Icc (m hx).1 (m hy).2))) _ B
      · have E := M hx hy lt
        rw [uIcc_of_ge E.le] at B
        have D := localError (Pieces.sub h (m hy).1 E (m hx).2)
          (hf.mono (image_mono (Icc_subset_Icc (m hy).1 (m hx).2))) _ B
        rw [show σ = -1 by simp [σ,(M l r cd).not_ge],neg_one_mul,p055_l50,
          ← neg_sub (γ (u x)) (γ (u y)),mul_neg,neg_sub_neg, norm_sub_rev]
        simpa [Length,p057_l93,intervalIntegral.integral_symm (u y) (u x)] using D
    rw [mul_add]
    simpa [dist_eq_norm] using (dist_triangle (Line α x y f) (f (α x) * (α y - α x))
      (Line γ (u x) (u y) f)).trans (add_le_add (by simpa [dist_eq_norm] using A)
        (by rw [dist_comm]; simpa [dist_eq_norm] using C))
  | @join x y z P Q L R =>
    intro small hx hz
    have hy : y ∈ Icc c d := ⟨hx.1.trans P.le,Q.le.trans hz.2⟩
    rw [← lineSplit p cf hx hy hz, ← lineSplit h hf (m hx) (m hy) (m hz),
      ← arcSplit p hx hy hz, ← arcSplit h (m hx) (m hy) (m hz), add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (L small.1 hx hy)
      (R small.2 hy hz)).trans_eq (by ring))
abbrev ContinuousTimeChange := @exercise_3_1_5_c

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Separation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Filter Set Chapter03
open scoped Topology

variable {a b : ℝ} {γ v : ℝ → ℂ}

def GraphOver (x y : ℝ → ℝ) (a b : ℝ) :=
  InjOn x (Icc a b) ∧ ∃ l r : ℝ, ∃ g : ℝ → ℝ, l < r ∧ x '' Icc a b = Icc l r ∧
    ContDiffOn ℝ 1 g (Icc l r) ∧ EqOn y (g ∘ x) (Icc a b)

def GraphPiece (γ : ℝ → ℂ) (a b : ℝ) :=
  GraphOver (re ∘ γ) (im ∘ γ) a b ∨ GraphOver (im ∘ γ) (re ∘ γ) a b

-- Extend the velocity, not the position. This keeps the prescribed tangent
-- on either side of a subdivision point without identifying the two tangents.
private lemma extendArc (h : a < b) (u : ContinuousOn γ (Icc a b))
    (c : ContinuousOn v (Icc a b)) (d : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ EqOn f γ (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt f (v t) t := by
  let w := IccExtend h.le ((Icc a b).restrict v)
  have s : Continuous w := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_restrict.mp c)
  have e : EqOn w v (Icc a b) := fun _ ht => IccExtend_of_mem h.le _ ht
  let f := fun t => γ a + ∫ x in a..t, w x
  have D (t) : HasDerivAt f (w t) t :=
    (intervalIntegral.integral_hasDerivAt_right (s.intervalIntegrable a t)
      (s.stronglyMeasurableAtFilter _ _) s.continuousAt).const_add _
  refine ⟨f,contDiff_one_iff_deriv.mpr ⟨fun t => (D t).differentiableAt,
    by rw [show deriv f = w from funext fun t => (D t).deriv]; exact s⟩,?_,
    fun t ht => by rw [← e ht]; exact D t⟩
  intro t ht
  have m := Icc_subset_Icc (le_refl a) ht.2
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (u.mono m)
    (f' := w) (fun x hx => by
      rw [e (m (Ioo_subset_Icc_self hx))]
      exact d x ⟨hx.1,hx.2.trans_le ht.2⟩) (s.intervalIntegrable a t)
  unfold f
  rw [i]
  abel

private lemma projectionWindow {t r : ℝ} {x y X Y : ℝ → ℝ} {D : Set ℝ}
    (cx : ContinuousOn x D) (ex : EqOn X x D) (ey : EqOn Y y D)
    (dx : ContDiffAt ℝ 1 X t) (dy : ContDiffAt ℝ 1 Y t)
    (d : HasDerivAt X r t) (n : r ≠ 0) :
    ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧
      ∀ i j, i < j → Icc i j ⊆ W ∩ D → GraphOver x y i j := by
  obtain ⟨g,k,e,_⟩ := p117_l16 dx dy d n
  let F := dx.toOpenPartialHomeomorph X (d.hasFDerivAt_equiv n) one_ne_zero
  have s : t ∈ F.source := dx.mem_toOpenPartialHomeomorph_source _ one_ne_zero
  have M := (F.open_source.mem_nhds s : ∀ᶠ u in 𝓝 t, u ∈ F.source).and
    (e.and (dx.continuousAt.eventually (k.eventually (by simp))))
  obtain ⟨W,m,o,p⟩ := mem_nhds_iff.mp M
  refine ⟨W,o,p,fun i j h sub => ?_⟩
  have J : InjOn x (Icc i j) := by
    intro u hu w hw a
    exact F.injOn (m (sub hu).1).1 (m (sub hw).1).1
      ((ex (sub hu).2).trans (a.trans (ex (sub hw).2).symm))
  have c := cx.mono (show Icc i j ⊆ D from fun _ h => (sub h).2)
  have C := isCompact_Icc.image_of_continuousOn c
  have H := (nonempty_Icc.mpr h.le).image x
  obtain ⟨l,L⟩ := C.exists_isLeast H
  obtain ⟨r,R⟩ := C.exists_isGreatest H
  have E : x '' Icc i j = Icc l r := Subset.antisymm
    (fun _ w => ⟨L.2 w,R.2 w⟩)
    ((isPreconnected_Icc.image x c).Icc_subset L.1 R.1)
  have z : l < r := by
    by_contra! a
    have A := mem_image_of_mem x (left_mem_Icc.mpr h.le)
    have B := mem_image_of_mem x (right_mem_Icc.mpr h.le)
    exact h.ne (J (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le)
      (le_antisymm ((R.2 A).trans (a.trans (L.2 B))) ((R.2 B).trans (a.trans (L.2 A)))))
  refine ⟨J,l,r,g,z,E,?_,?_⟩
  · rw [← E]
    rintro _ ⟨u,hu,rfl⟩
    rw [← ex (sub hu).2]
    exact (m (sub hu).1).2.2.contDiffWithinAt
  · intro u hu
    rw [Function.comp_apply,← ex (sub hu).2,← ey (sub hu).2]
    exact (m (sub hu).1).2.1

private lemma graphSubdivision (h : a < b) (u : ContinuousOn γ (Icc a b))
    (c : ContinuousOn v (Icc a b)) (d : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (n : ∀ t ∈ Icc a b, v t ≠ 0) : CutUp (GraphPiece γ) a b := by
  obtain ⟨f,k,e,D⟩ := extendArc h u c d
  have X : EqOn (re ∘ f) (re ∘ γ) (Icc a b) := fun _ ht => congrArg re (e ht)
  have Y : EqOn (im ∘ f) (im ∘ γ) (Icc a b) := fun _ ht => congrArg im (e ht)
  have A : ContDiff ℝ 1 (re ∘ f) := reCLM.contDiff.comp k
  have B : ContDiff ℝ 1 (im ∘ f) := imCLM.contDiff.comp k
  have localCharts (t : Icc a b) : ∃ W : Set ℝ, IsOpen W ∧ (t:ℝ) ∈ W ∧
      ∀ i j, i < j → Icc i j ⊆ W ∩ Icc a b → GraphPiece γ i j := by
    by_cases q : (v t).re = 0
    · have r : (v t).im ≠ 0 := fun z => n _ t.property (Complex.ext q z)
      obtain ⟨W,o,j,m⟩ := projectionWindow (continuous_im.comp_continuousOn u) Y X
        B.contDiffAt A.contDiffAt (imCLM.hasFDerivAt.comp_hasDerivAt t.val (D _ t.property)) r
      exact ⟨W,o,j,fun _ _ l s => Or.inr (m _ _ l s)⟩
    obtain ⟨W,o,j,m⟩ := projectionWindow (continuous_re.comp_continuousOn u) X Y
      A.contDiffAt B.contDiffAt (reCLM.hasFDerivAt.comp_hasDerivAt t.val (D _ t.property)) q
    exact ⟨W,o,j,fun _ _ l s => Or.inl (m _ _ l s)⟩
  choose W o j m using localCharts
  let V := fun t => re ⁻¹' W t
  let P := fun i l : ℝ => ∃ t, MapsTo ofReal (Icc i l) (V t)
  have C : CutUp P a b := exercise_4_1_5 h.le continuous_ofReal.continuousOn
    (V := V) (fun t => (o t).preimage continuous_re) (by
      rintro _ ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨t,ht⟩,by simpa [V] using j ⟨t,ht⟩⟩)
  have aux {r} (s : CutUp P a r) (l : r ≤ b) : a ≤ r ∧ CutUp (GraphPiece γ) a r := by
    induction s with
    | start => exact ⟨le_rfl,.start⟩
    | @step i j _ h v ih =>
      obtain ⟨z,w⟩ := ih (h.le.trans l)
      obtain ⟨t,p⟩ := v
      refine ⟨z.trans h.le,.step w h (m t i j h ?_)⟩
      intro x hx
      exact ⟨by simpa [V] using p hx,Icc_subset_Icc z l hx⟩
  exact (aux C le_rfl).2

private lemma appendCuts {a b c : ℝ} {P : ℝ → ℝ → Prop}
    (l : CutUp P a b) (r : CutUp P b c) : CutUp P a c := by
  induction r with
  | start => exact l
  | step _ h m ih => exact .step ih h m

theorem p117_l22 (h : RegularPath γ a b) : CutUp (GraphPiece γ) a b := by
  change Pieces true γ a b at h
  induction h with
  | arc l v u c d n => exact graphSubdivision l u c d (n rfl)
  | join _ _ l r => exact appendCuts l r
abbrev FiniteCoordinateGraphs := @p117_l22

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

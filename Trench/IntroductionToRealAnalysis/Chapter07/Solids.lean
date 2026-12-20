import Trench.IntroductionToRealAnalysis.Chapter07.Iteration

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open Lebl.BasicAnalysis1.Chapter05 (Has RI area)
open scoped Topology Classical
variable {ι : Type} [Fintype ι] {s : Set (X ι)} {l h f : X ι → ℝ}

abbrev base (w : X (ι ⊕ Fin 1)) := fun i => w (.inl i)
abbrev height (w : X (ι ⊕ Fin 1)) := w (.inr 0)
def graphOn (s : Set (X ι)) (f : X ι → ℝ) :=
  {w : X (ι ⊕ Fin 1) | base w ∈ s ∧ height w = f (base w)}
def column (s : Set (X ι)) (l h : X ι → ℝ) :=
  {w : X (ι ⊕ Fin 1) | base w ∈ s ∧ height w ∈ Icc (l (base w)) (h (base w))}

private lemma replaceHeight (w : X (ι ⊕ Fin 1)) :
    Sum.elim (base w) (fun _ : Fin 1 => height w) = w := by
  ext i; cases i with
  | inl => rfl
  | inr j => fin_cases j; rfl

theorem exercise_7_1_16 (c : IsCompact s) (d : ContinuousOn f s) : Small (graphOn s f) := by
  let G := fun x => Sum.elim x (fun _ : Fin 1 => f x)
  have eq : G '' s = graphOn s f := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨hx,rfl⟩
    rintro ⟨hx,e⟩
    exact ⟨base w,hx,by unfold G; rw [← e,replaceHeight]⟩
  have k : IsCompact (graphOn s f) := by
    rw [← eq]
    apply c.image_of_continuousOn
    apply continuousOn_pi.mpr; rintro (i|i)
    · exact (continuous_apply i).continuousOn
    exact d
  refine small_iff.mpr ⟨k.isBounded,?_⟩
  rw [k.isClosed.closure_eq]
  let B := {z : X ι × Line | z.1 ∈ s ∧ z.2 0 = f z.1}
  have cb : IsCompact B := by
    have e : B = (axes ι (Fin 1)) '' graphOn s f := by
      ext z
      rw [← MeasurableEquiv.preimage_symm]
      exact Iff.rfl
    rw [e]
    exact k.image (Homeomorph.sumPiEquivProdPi ι (Fin 1) (fun _ => ℝ)).continuous
  have z : volume B = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null cb.measurableSet
    refine Eventually.of_forall fun x => ?_
    change volume {v : Line | x ∈ s ∧ v 0 = f x} = 0
    apply measure_mono_null (show {v : Line | x ∈ s ∧ v 0 = f x} ⊆ {v | v 0 = f x} from fun _ hy => hy.2)
    exact Measure.pi_hyperplane (fun _ : Fin 1 => (volume : Measure ℝ)) 0 (f x)
  have p : MeasurePreserving (axes ι (Fin 1)) := volume_measurePreserving_sumPiEquivProdPi _
  rw [← p.map_eq,MeasurableEquiv.map_apply] at z
  exact z

theorem example_7_1_5 {a b : ℝ} {g : ℝ → ℝ} (c : ContinuousOn g (Icc a b)) :
    Small (graphOn (segmentBox a b) (fun x => g (x 0))) :=
  exercise_7_1_16 isCompact_Icc (c.comp (continuous_apply 0).continuousOn
    (fun _ h => segmentMem.mp h))

lemma columnData (c : IsCompact s) (j : Jordan s) (u : ContinuousOn l s) (v : ContinuousOn h s) :
    IsCompact (column s l h) ∧ Jordan (column s l h) := by
  let B := column s l h
  have k : Continuous (base (ι := ι)) := by unfold base; fun_prop
  have w : Continuous (height (ι := ι)) := continuous_apply _
  have closed : IsClosed B := by
    have b := c.isClosed.preimage k
    have a := u.comp k.continuousOn (show MapsTo base (base ⁻¹' s) s from fun _ x => x)
    have d := v.comp k.continuousOn (show MapsTo base (base ⁻¹' s) s from fun _ x => x)
    have e : B = {z ∈ base ⁻¹' s | l (base z) ≤ height z} ∩
        {z ∈ base ⁻¹' s | height z ≤ h (base z)} := by ext; simp [B,column]; tauto
    rw [e]
    exact (b.isClosed_le a w.continuousOn).inter (b.isClosed_le w.continuousOn d)
  obtain ⟨L,p⟩ := c.exists_bound_of_continuousOn u
  obtain ⟨H,q⟩ := c.exists_bound_of_continuousOn v
  obtain ⟨a,b,r⟩ := enclose c.isBounded
  have sub : B ⊆ crossBox (Icc a b) (segmentBox (-L) H) := by
    intro z hz
    exact ⟨r hz.1,segmentMem.mpr
      ⟨(abs_le.mp (show |l (base z)| ≤ L by simpa using p _ hz.1)).1.trans hz.2.1,
        hz.2.2.trans (abs_le.mp (show |h (base z)| ≤ H by simpa using q _ hz.1)).2⟩⟩
  rw [segmentBox,boxCross] at sub
  have C := isCompact_Icc.of_isClosed_subset closed sub
  refine ⟨C,fromBoundary C.isBounded ?_⟩
  suffices ok : ∀ᵐ z, z ∉ frontier B by simpa [ae_iff] using ok
  have m : MeasurePreserving (axes ι (Fin 1)) := volume_measurePreserving_sumPiEquivProdPi _
  have t : ∀ᵐ z : X ι × Line, z.1 ∉ frontier s :=
    Measure.quasiMeasurePreserving_fst.ae (avoids (nullBoundary j))
  filter_upwards [m.quasiMeasurePreserving.ae t,avoids (exercise_7_1_16 c u).null,
    avoids (exercise_7_1_16 c v).null] with z good lo hi hz
  have bz := frontier_subset_iff_isClosed.mpr closed hz
  have e : s ∈ 𝓝 (base z) := mem_interior_iff_mem_nhds.mp (by
    rw [← self_sdiff_frontier]; exact ⟨bz.1,good⟩)
  have d := (u.continuousAt e).comp (x := z) k.continuousAt
  have f := (v.continuousAt e).comp (x := z) k.continuousAt
  have l₁ : l (base z) < height z := bz.2.1.lt_of_ne (fun h => lo ⟨bz.1,h.symm⟩)
  have h₁ : height z < h (base z) := bz.2.2.lt_of_ne (fun h => hi ⟨bz.1,h⟩)
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [k.continuousAt e, d.eventually_lt w.continuousAt l₁,
    w.continuousAt.eventually_lt f h₁] with y hy i o using ⟨hy,i.le,o.le⟩

lemma lineValue {a b z : ℝ} {g : ℝ → ℝ} (r : Has g a b z) :
    OnRegion (segmentBox a b) (fun x => g (x 0)) ∧
      RegionInt (segmentBox a b) (fun x => g (x 0)) = z := by
  obtain ⟨_,_,i,e⟩ := p091_l07 r.1.1 g
  have j := fromBoundary (s := segmentBox a b) isCompact_Icc.isBounded (boxNull _ _)
  have q := i.mpr r.1
  have t := (p125_l14 j Subset.rfl q).1
  exact ⟨t,by rw [regionBridge j t,← bridge q,e,r.2]⟩

theorem columnValue {a b : X ι} {G : X (ι ⊕ Fin 1) → ℝ} {I : ℝ}
    (p : ContinuousOn l (Icc a b)) (q : ContinuousOn h (Icc a b))
    (c : ContinuousOn G (column (Icc a b) l h))
    (inner : ∀ x ∈ Icc a b, Has (fun y => G (Sum.elim x (fun _ => y))) (l x) (h x) (f x))
    (outer : Riemann (Icc a b) f) (e : RInt (Icc a b) f = I) :
    OnRegion (column (Icc a b) l h) G ∧ RegionInt (column (Icc a b) l h) G = I := by
  obtain ⟨k,j⟩ := columnData isCompact_Icc (fromBoundary isCompact_Icc.isBounded (boxNull a b)) p q
  have r := proposition_10_5_5 j (theorem_10_1_15 k c).2.1 c
  have v (x) (hx : x ∈ Icc a b) :
      OnRegion (fiber (column (Icc a b) l h) x) (fun y => G (Sum.elim x y)) ∧
      RegionInt (fiber (column (Icc a b) l h) x) (fun y => G (Sum.elim x y)) = f x := by
    have d : fiber (column (Icc a b) l h) x = segmentBox (l x) (h x) := by
      ext y; rw [segmentMem]; exact and_iff_right hx
    have w : (fun y : Line => G (Sum.elim x y)) = fun y => G (Sum.elim x (fun _ => y 0)) := by
      funext y; congr 2; ext i; fin_cases i; rfl
    rw [d,w]
    exact lineValue (inner x hx)
  obtain ⟨_,t⟩ := theorem_7_2_6 r (fun _ hz => hz.1) (fun x hx => (v x hx).1)
  exact ⟨r,t.symm.trans ((p096_l60 outer (fun x hx => (v x hx).2)).2.trans e)⟩

abbrev ContinuousGraphOnCompactBase := @exercise_7_1_16 -- 471:3-5
abbrev IntervalGraphHasZeroContent := @example_7_1_5 -- 459:52-460:13
end Trench.IntroductionToRealAnalysis.Chapter07

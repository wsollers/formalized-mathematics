import Lebl.BasicAnalysis2.Chapter10.ProductGrid
import Lebl.BasicAnalysis2.Chapter09.Leibniz

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Function Lebl.BasicAnalysis1.Chapter05

variable {n : ℕ}

abbrev rest (i : Fin (n+1)) (a : X (Fin (n+1))) := fun j => a (i.succAbove j)
abbrev insertCoord (i : Fin (n+1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

def sectionArea (i : Fin (n+1)) (a b : X (Fin (n+1))) (f : X (Fin (n+1)) → ℝ)
    (y : X (Fin n)) := area (fun t => f (insertCoord i (t,y))) (a i) (b i)

-- Quantifying over the first removed coordinate at every stage includes every ordering.
def allOrders : (m : ℕ) → X (Fin m) → X (Fin m) → (X (Fin m) → ℝ) → ℝ → Prop
  | 0, _, _, f, v => f 0 = v
  | m+1, a, b, f, v => ∀ i : Fin (m+1),
      (∀ y ∈ Icc (rest i a) (rest i b),
        RI (fun t => f (insertCoord i (t,y))) (a i) (b i)) ∧
      allOrders m (rest i a) (rest i b) (sectionArea i a b f) v

theorem p106_l70 {a b : X (Fin (n+1))} (h : a ≤ b)
    {f : X (Fin (n+1)) → ℝ} (c : ContinuousOn f (Icc a b)) (i : Fin (n+1)) :
    (∀ y ∈ Icc (rest i a) (rest i b), RI (fun t => f (insertCoord i (t,y))) (a i) (b i)) ∧
    ContinuousOn (sectionArea i a b f) (Icc (rest i a) (rest i b)) ∧
    RInt (Icc a b) f = RInt (Icc (rest i a) (rest i b)) (sectionArea i a b f) := by
  let S := Icc (a i) (b i)
  let T := Icc (rest i a) (rest i b)
  let F := f ∘ insertCoord i
  have pre : insertCoord i ⁻¹' Icc a b = S ×ˢ T := by
    ext z
    change (a ≤ Fin.insertNth (α := fun _ => ℝ) i z.1 z.2 ∧
      Fin.insertNth (α := fun _ => ℝ) i z.1 z.2 ≤ b) ↔ _
    simp only [Pi.le_def,i.forall_iff_succAbove,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,mem_prod,S,T,mem_Icc,rest]
    tauto
  have k : Continuous (insertCoord i) := by
    refine continuous_pi fun j => ?_
    change Continuous (fun z : ℝ × X (Fin n) => Fin.insertNth (α := fun _ => ℝ) i z.1 z.2 j)
    revert j
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨continuous_fst,fun j => (continuous_apply j).comp continuous_snd⟩
  have d : ContinuousOn F (S ×ˢ T) :=
    c.comp k.continuousOn (show S ×ˢ T ⊆ insertCoord i ⁻¹' Icc a b from pre.symm.subset)
  have e : ContinuousOn (sectionArea i a b f) T :=
    Chapter09.p065_l13 (F := fun t y => F (t,y)) (h i) d
  have q (y) (hy : y ∈ T) : ContinuousOn (fun t => F (t,y)) S :=
    d.comp (f := fun t => (t,y)) (by fun_prop) (fun _ ht => ⟨ht,hy⟩)
  refine ⟨fun y hy => lemma_5_2_7 (h i) (q y hy),e,?_⟩
  have m : MeasurePreserving (insertCoord i) :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have z := setIntegral_map_equiv (μ := volume) (insertCoord i) f (Icc a b)
  rw [m.map_eq,pre,Measure.volume_eq_prod,← Measure.prod_restrict] at z
  have l : Integrable F ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact d.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [bridge (theorem_10_1_15 isCompact_Icc c),bridge (theorem_10_1_15 isCompact_Icc e),z]
  refine (integral_prod_symm F l).trans (setIntegral_congr_fun measurableSet_Icc ?_)
  intro y hy
  change (∫ t in Icc (a i) (b i), F (t,y)) = area (fun t => F (t,y)) (a i) (b i)
  rw [continuousBridge (h i) (q y hy),intervalIntegral.integral_of_le (h i),
    integral_Icc_eq_integral_Ioc]
abbrev IntegrateAnyCoordinate := @p106_l70 -- 106:70-91 A continuous section has a proper one-variable integral. Removing either coordinate in two dimensions, or any coordinate in general, preserves the joint value.

theorem p106_l92 {a b : X (Fin n)} (h : a ≤ b) {f : X (Fin n) → ℝ}
    (c : ContinuousOn f (Icc a b)) : allOrders n a b f (RInt (Icc a b) f) := by
  induction n with
  | zero =>
    have z : Icc a b = univ := by
      ext x; exact iff_of_true ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ trivial
    rw [allOrders,bridge (theorem_10_1_15 isCompact_Icc c),z,setIntegral_univ,
      Measure.volume_pi_eq_dirac (0 : X (Fin 0)),integral_dirac]
  | succ n ih =>
    rw [allOrders]
    intro i
    obtain ⟨r,d,e⟩ := p106_l70 h c i
    rw [e]
    exact ⟨r,ih (fun j => h (i.succAbove j)) d⟩
abbrev IteratedInAnyOrder := @p106_l92 -- 106:92-109 Successive one-dimensional Riemann integrations in every order end at the same joint value.

theorem p106_l110 {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
    {f : X ι → X κ → ℝ} {v : ℝ} (r : Joint s t f v) (chooseUpper : X ι → Prop)
    [DecidablePred chooseUpper] :
    let F := fun x => if chooseUpper x then upper t (f x) else lower t (f x)
    Riemann s F ∧ RInt s F = v := by
  apply iterate r
  intro x hx
  have k := (bracket r.2.1 (sliceBd r.2.2.1 hx) ∅).2.1
  split <;> exact ⟨by first | exact k | exact le_rfl,by first | exact k | exact le_rfl⟩
abbrev ChooseInnerEnvelope := @p106_l110 -- 106:109-111 A Riemann integrable joint function permits even point-dependent choices of the two inner envelopes, yielding another Riemann integral at every reduction.

end Lebl.BasicAnalysis2.Chapter10

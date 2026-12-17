import Lebl.BasicAnalysis2.Chapter09.Leibniz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter MeasureTheory Lebl.BasicAnalysis1 Chapter05
open scoped Topology
variable {a b c d M : ℝ} {f g : ℝ → ℝ → ℝ}

def trim (a b : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) := if x ∈ Ioo a b then f x y else 0

private theorem openSlice (p : a < b) (h : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ Ioo c d))
    (m : 0 ≤ M) (w : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M) :
    ContinuousOn (SliceIntegral a b (trim a b f)) (Ioo c d) ∧ ∀ y ∈ Ioo c d,
      RI (fun x => trim a b f x y) a b ∧ IntegrableOn (fun x => f x y) (Ioo a b) ∧
      SliceIntegral a b (trim a b f) y = ∫ x in Ioo a b, f x y := by
  have t := Chapter07.exercise_7_5_18 (F := fun z : ℝ × Ioo c d => f z.1 z.2.val) p
    (h.comp (f := fun z : ℝ × Ioo c d => (z.1,z.2.val)) (by fun_prop)
      (fun z hz => ⟨hz.1,z.2.property⟩)) m (fun x hx y => w x hx _ y.property)
  refine ⟨continuousOn_iff_continuous_restrict.mpr t.2,fun y hy => ?_⟩
  have j : ContinuousOn (fun x => f x y) (Ioo a b) :=
    h.comp (f := fun x => (x,y)) (by fun_prop) fun _ hx => ⟨hx,hy⟩
  have k : IntegrableOn (fun x => f x y) (Ioo a b) :=
    IntegrableOn.of_bound (by finiteness) (j.aestronglyMeasurable measurableSet_Ioo) M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by simpa using w x hx y hy)
  have e : (fun x => trim a b f x y) =ᵐ[volume.restrict (Ioo a b)] (fun x => f x y) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => if_pos hx
  have i : RI (fun x => trim a b f x y) a b := t.1 ⟨y,hy⟩
  refine ⟨i,k,?_⟩
  rw [SliceIntegral,p065_l07,p185_l60 i ((intervalIntegrable_iff_integrableOn_Ioo_of_le p.le).2
    (k.congr_fun_ae e.symm)),intervalIntegral.integral_of_le p.le,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae e

theorem exercise_9_1_8 (p : a < b)
    (h : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ Ioo c d))
    (k : ContinuousOn (Function.uncurry g) (Ioo a b ×ˢ Ioo c d))
    (m : 0 ≤ M) (w : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M ∧ |g x y| ≤ M)
    (u : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (g x y) y) :
    ContinuousOn (SliceIntegral a b (trim a b g)) (Ioo c d) ∧ ∀ y ∈ Ioo c d,
      RI (fun x => trim a b f x y) a b ∧ RI (fun x => trim a b g x y) a b ∧
      HasDerivAt (SliceIntegral a b (trim a b f)) (SliceIntegral a b (trim a b g) y) y := by
  have F := openSlice p h m (fun x hx y hy => (w x hx y hy).1)
  have G := openSlice p k m (fun x hx y hy => (w x hx y hy).2)
  refine ⟨G.1,fun y hy => ⟨(F.2 y hy).1,(G.2 y hy).1,?_⟩⟩
  have r := isOpen_Ioo.mem_nhds hy
  have v := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo a b)) (F := fun y x => f x y) (F' := fun y x => g x y)
    (bound := fun _ => M) r
    (eventually_of_mem r fun z hz => (F.2 z hz).2.1.aestronglyMeasurable)
    (F.2 y hy).2.1 (G.2 y hy).2.1.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx z hz => by simpa using (w x hx z hz).2)
    (integrableOn_const (by finiteness))
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => u x hx)
  rw [(G.2 y hy).2.2]
  exact v.2.congr_of_eventuallyEq (eventually_of_mem r fun z hz => (F.2 z hz).2.2)
abbrev LeibnizOpenRectangle := @exercise_9_1_8 -- 70:3-19 Zero-fill the missing endpoints, establish Riemann integrability and apply a common derivative bound in the interior.

private theorem moving (h : Continuous (Function.uncurry f)) :
    Continuous (fun z : ℝ × ℝ => area (f z.1) 0 z.2) := by
  apply (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) h).congr
  rintro ⟨x,y⟩
  have j : Continuous (f x) := h.comp (continuous_const.prodMk continuous_id)
  rcases le_total 0 y with p|p
  · exact (continuousBridge p j.continuousOn).symm
  rw [intervalIntegral.integral_symm,(p188_l49 (f x) 0 y).1,continuousBridge p j.continuousOn]

theorem exercise_9_1_9 {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r)
    (h : Continuous (Function.uncurry f)) (k : Continuous (Function.uncurry g))
    (u : ∀ x t, HasDerivAt (fun z => f z t) (g x t) x) :
    let F := fun x y => r x + area (f x) 0 y
    ContDiff ℝ 1 (fun z : Chapter08.E 2 => F (z 0) (z 1)) ∧
    (∀ x y, HasDerivAt (F x) (f x y) y) ∧ (∀ x, F x 0 = r x) ∧
    ∀ G : ℝ → ℝ → ℝ, (∀ x y, HasDerivAt (G x) (f x y) y) → (∀ x, G x 0 = r x) → G = F := by
  intro F
  have cf (x) : Continuous (f x) := h.comp (continuous_const.prodMk continuous_id)
  have b (x y) : HasDerivAt (F x) (f x y) y := (primitiveD (cf x) 0 y).const_add _
  have a (x y) : HasDerivAt (fun z => F z y) (deriv r x+area (g x) 0 y) x := by
    apply ((hr.differentiable le_rfl x).hasDerivAt).add
    have d (a b : ℝ) (p : a ≤ b) :
        HasDerivAt (fun z => area (f z) a b) (area (g x) a b) x :=
      globalRule (f := fun t z => f z t) (g := fun t z => g z t) p
        (h.comp continuous_swap) (fun t z => u z t) (k.comp continuous_swap) x
    rcases le_total 0 y with p|p
    · exact d _ _ p
    rw [(p188_l49 (g x) 0 y).1]
    exact (d _ _ p).neg.congr_of_eventuallyEq (Eventually.of_forall fun z => (p188_l49 (f z) 0 y).1)
  refine ⟨?_,b,fun x => by linarith [(p188_l49 (f x) 0 0).1,
    show F x 0 = r x+area (f x) 0 0 from rfl],?_⟩
  · rw [← contDiffOn_univ,Chapter08.scalarCriterion isOpen_univ]
    let A := fun z : Chapter08.E 2 => deriv r (z 0)+area (g (z 0)) 0 (z 1)
    let B := fun z : Chapter08.E 2 => f (z 0) (z 1)
    have J (i : Fin 2) (z : Chapter08.E 2) : Chapter08.HasPartial
        (fun p => F (p 0) (p 1)) (if i = 0 then A z else B z) z i := by
      unfold Chapter08.HasPartial Chapter08.definition_8_3_8 HasLineDerivAt
      fin_cases i
      · simpa [A,Chapter08.axis,Function.comp_def] using
          (a (z 0) (z 1)).comp_of_eq 0 ((hasDerivAt_id' 0).const_add (z 0)) (by simp)
      · simpa [B,Chapter08.axis,Function.comp_def] using
          (b (z 0) (z 1)).comp_of_eq 0 ((hasDerivAt_id' 0).const_add (z 1)) (by simp)
    intro i
    refine ⟨fun z _ => by rw [Chapter08.part,(J i z).lineDeriv]; exact J i z,?_⟩
    have C : Continuous (fun z : Chapter08.E 2 => if i = 0 then A z else B z) := by
      by_cases e : i = 0
      · simp only [if_pos e,A]
        exact ((hr.continuous_deriv le_rfl).comp (by fun_prop)).add
          ((moving k).comp (f := fun z : Chapter08.E 2 => (z 0,z 1)) (by fun_prop))
      · simp only [if_neg e,B]
        exact h.comp (f := fun z : Chapter08.E 2 => (z 0,z 1)) (by fun_prop)
    exact C.continuousOn.congr fun z _ => (J i z).lineDeriv
  · intro G d v
    funext x y
    unfold F
    rw [everywhere (cf x) (d x),v]; ring
abbrev InitialValueByVerticalIntegration := @exercise_9_1_9 -- 70:20-30 Continuous horizontal partial and the moving upper endpoint give a C¹ solution, uniquely fixed by its initial trace.

end Lebl.BasicAnalysis2.Chapter09

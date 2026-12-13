import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicit
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Theorem 12.48 and Exercise 12.6.7. In the two-by-two case the
rows are `F,G`, the last two coordinates are `u,v`, and `g x 0, g x 1`
are `φ(x), ψ(x)`. We leave the number of independent variables free;
the book takes `n = 2`, with `i = 0, 1` representing `x, y`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology Matrix

variable {n : ℕ}

abbrev sysX (i : Fin n) : Rn n × Rn 2 := (Axis i, 0)
abbrev sysU : Rn n × Rn 2 := (0, Axis 0)
abbrev sysV : Rn n × Rn 2 := (0, Axis 1)

abbrev SystemFreeAxis := @sysX
abbrev SystemFirstDependentAxis := @sysU
abbrev SystemSecondDependentAxis := @sysV

abbrev p782_l77 (F G : Rn n × Rn 2 → ℝ) (p r s : Rn n × Rn 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![lineDeriv ℝ F p r, lineDeriv ℝ F p s;
     lineDeriv ℝ G p r, lineDeriv ℝ G p s]

abbrev TwoRowJacobian := @p782_l77

abbrev p783_l05 (F G : Rn n × Rn 2 → ℝ) (p r s : Rn n × Rn 2) : ℝ :=
  (TwoRowJacobian F G p r s).det

abbrev SystemMinor := @p783_l05

abbrev sysJ (F G : Rn n × Rn 2 → ℝ) (p : Rn n × Rn 2) : ℝ :=
  SystemMinor F G p sysU sysV

abbrev TwoRowDependentDeterminant := @sysJ

abbrev sysPairPartials (F G : Rn n × Rn 2 → ℝ) (g : Rn n → Rn 2)
    (x : Rn n) (i : Fin n) : Prop :=
  HasPartialAt (fun t => g t 0) i x
    (-SystemMinor F G (x, g x) (sysX i) sysV / sysJ F G (x, g x)) ∧
  HasPartialAt (fun t => g t 1) i x
    (-SystemMinor F G (x, g x) sysU (sysX i) / sysJ F G (x, g x))

abbrev BothDependentPartialQuotients := @sysPairPartials

variable {F G : Rn n × Rn 2 → ℝ} {p : Rn n × Rn 2}

theorem p784_l66 (h : sysJ F G p ≠ 0) :
    lineDeriv ℝ F p sysV ≠ 0 ∨ lineDeriv ℝ G p sysV ≠ 0 := by
  by_contra! hn
  apply h
  simp [sysJ, SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two, hn.1, hn.2]

abbrev NonzeroJacobianGivesLastVariablePivot := @p784_l66

private abbrev rows (F G : Rn n × Rn 2 → ℝ) (p : Rn n × Rn 2) : Rn 2 := !₂[F p, G p]

private theorem rows_zero : rows F G p = 0 ↔ F p = 0 ∧ G p = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Rn 2 => z 0) h, congrArg (fun z : Rn 2 => z 1) h⟩
  · rintro ⟨hf, hg⟩
    ext i
    fin_cases i <;> simp [rows, hf, hg]

private theorem twoRowDet (h : DifferentiableAt ℝ (rows F G) p) :
    (sysMatrix (rows F G) p).det = sysJ F G p := by
  have hf (v : Rn n × Rn 2) : lineDeriv ℝ F p v = fderiv ℝ (rows F G) p v 0 :=
    (p786_l30 h 0 v).lineDeriv
  have hg (v : Rn n × Rn 2) : lineDeriv ℝ G p v = fderiv ℝ (rows F G) p v 1 :=
    (p786_l30 h 1 v).lineDeriv
  simp only [sysJ, SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two_of,
    Matrix.det_fin_two, hf, hg] <;> rfl

private theorem twoRowColumns (h : DifferentiableAt ℝ (rows F G) p) (i : Fin n) :
    ((sysMatrix (rows F G) p).updateCol 0 (sysColumn (rows F G) p i)).det =
      SystemMinor F G p (sysX i) sysV ∧
    ((sysMatrix (rows F G) p).updateCol 1 (sysColumn (rows F G) p i)).det =
      SystemMinor F G p sysU (sysX i) := by
  have hf (v : Rn n × Rn 2) : lineDeriv ℝ F p v = fderiv ℝ (rows F G) p v 0 :=
    (p786_l30 h 0 v).lineDeriv
  have hg (v : Rn n × Rn 2) : lineDeriv ℝ G p v = fderiv ℝ (rows F G) p v 1 :=
    (p786_l30 h 1 v).lineDeriv
  constructor <;> simp [SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two,
    Matrix.updateCol_apply, hf, hg, sysMatrix, sysColumn, sysX, sysU, sysV]

theorem theorem_12_48 {D : Set (Rn n × Rn 2)} {a : Rn n} {b : Rn 2}
    (hD : IsOpen D) (hp : (a, b) ∈ D) (hF : ContDiffOn ℝ 1 F D)
    (hG : ContDiffOn ℝ 1 G D) (hf : F (a, b) = 0) (hg : G (a, b) = 0)
    (hJ : sysJ F G (a, b) ≠ 0) :
    ∃ (I : Set (Rn n)) (J : Set (Rn 2)) (g : Rn n → Rn 2),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ D ∧
      g a = b ∧ MapsTo g I J ∧ ContDiffOn ℝ 1 g I ∧
      (∀ x ∈ I, ∀ y ∈ J, F (x, y) = 0 ∧ G (x, y) = 0 ↔ g x = y) ∧
      (∀ i j, ContinuousOn (Partial (fun t => g t j) i) I) ∧
      ∀ x ∈ I, sysJ F G (x, g x) ≠ 0 ∧ ∀ i, sysPairPartials F G g x i := by
  have hc : ContDiffOn ℝ 1 (rows F G) D := by
    apply (contDiffOn_piLp 2).mpr
    intro j
    fin_cases j
    · exact hF
    · exact hG
  have hd (q) (hq : q ∈ D) := (hc.contDiffAt (hD.mem_nhds hq)).differentiableAt_one
  have hdet : (sysMatrix (rows F G) (a, b)).det ≠ 0 := by
    rwa [twoRowDet (hd _ hp)]
  obtain ⟨I, J, g, hI, ha, hJ', hb, hs, hga, hgj, hgc, he, hcont, hpart⟩ :=
    p786_l27 hD hp hc (rows_zero.mpr ⟨hf, hg⟩) hdet
  refine ⟨I, J, g, hI, ha, hJ', hb, hs, hga, hgj, hgc, ?_, hcont, ?_⟩
  · exact fun x hx y hy => rows_zero.symm.trans (he x hx y hy)
  intro x hx
  have d := hd (x, g x) (hs ⟨hx, hgj hx⟩)
  obtain ⟨hdet', hpart'⟩ := hpart x hx
  rw [twoRowDet d] at hdet' hpart'
  refine ⟨hdet', fun i => ?_⟩
  have h₁ := hpart' i 0
  have h₂ := hpart' i 1
  rw [(twoRowColumns d i).1] at h₁
  rw [(twoRowColumns d i).2] at h₂
  exact ⟨h₁, h₂⟩

abbrev TwoImplicitFunctionsAndTheirFourPartials := @theorem_12_48

/-- Even a branch initially known only to be continuous at the point
agrees near it with the branch from the theorem. This gives both rows
for both free coordinates, not only the first quotient shown in print. -/
theorem exercise_12_6_7 {D : Set (Rn 2 × Rn 2)} {F G : Rn 2 × Rn 2 → ℝ}
    {a : Rn 2} {g : Rn 2 → Rn 2} (hD : IsOpen D) (hp : (a, g a) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (hc : ContinuousAt g a) (he : ∀ᶠ x in 𝓝 a, F (x, g x) = 0 ∧ G (x, g x) = 0)
    (hJ : sysJ F G (a, g a) ≠ 0) :
    sysPairPartials F G g a 0 ∧ sysPairPartials F G g a 1 := by
  obtain ⟨I, J, k, hI, ha, hj, hb, _, hk, _, _, hu, _, hd⟩ :=
    theorem_12_48 hD hp hF hG he.self_of_nhds.1 he.self_of_nhds.2 hJ
  have hag : g =ᶠ[𝓝 a] k := by
    filter_upwards [hI.mem_nhds ha, hc.preimage_mem_nhds (hj.mem_nhds hb), he] with x hx hy hxy
    exact ((hu x hx (g x) hy).mp hxy).symm
  have hp' (i : Fin 2) : sysPairPartials F G g a i := by
    have h := (hd a ha).2 i
    unfold sysPairPartials at h
    rw [hk] at h
    exact ⟨h.1.congr_of_eventuallyEq (hag.mono fun _ ht => congrArg (fun v : Rn 2 => v 0) ht),
      h.2.congr_of_eventuallyEq (hag.mono fun _ ht => congrArg (fun v : Rn 2 => v 1) ht)⟩
  exact ⟨hp' 0, hp' 1⟩

abbrev BothCramerRowsForBothFreeVariables := @exercise_12_6_7

end Bruckner.ElementaryRealAnalysis.Chapter12

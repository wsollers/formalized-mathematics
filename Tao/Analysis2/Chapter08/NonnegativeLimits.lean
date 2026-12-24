import Tao.Analysis2.Chapter08.NonnegativeProperties

/-! Transport Lemma 7.5.10 to nonnegative extended values.
The embedding into the full extended line preserves nonempty
countable suprema and infima. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)}
variable {f : ℕ → Coordinates n → ℝ≥0∞} {g h : Coordinates n → ℝ≥0∞}

theorem measurableCongr (hg : NonnegativeMeasurable Ω g) (he : EqOn g h Ω) :
    NonnegativeMeasurable Ω h := by
  intro a
  have eq : Ω ∩ (fun x => (h x:EReal)) ⁻¹' Ioi (a:EReal) =
      Ω ∩ (fun x => (g x:EReal)) ⁻¹' Ioi (a:EReal) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx,he hx]
    · simp [hx]
  rw [eq]
  exact hg a

theorem coeSup (v : ℕ → ℝ≥0∞) : ((⨆ k, v k : ℝ≥0∞):EReal) = ⨆ k, (v k:EReal) := by
  refine le_antisymm ?_ (iSup_le fun k =>
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup _ k))
  have h : (0:EReal) ≤ ⨆ k, (v k:EReal) :=
    (EReal.coe_ennreal_nonneg (v 0)).trans (le_iSup (fun k => (v k:EReal)) 0)
  have hex : (⨆ k, (v k:EReal)) ∈ range ((↑) : ℝ≥0∞ → EReal) := by
    rw [EReal.range_coe_ennreal]
    exact h
  obtain ⟨r,hr⟩ := hex
  rw [← hr,EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun k => EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
  rw [hr]
  exact le_iSup (fun i => (v i:EReal)) k

theorem coeInf (v : ℕ → ℝ≥0∞) : ((⨅ k, v k : ℝ≥0∞):EReal) = ⨅ k, (v k:EReal) := by
  refine le_antisymm (le_iInf fun k =>
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le _ k)) ?_
  have h : (0:EReal) ≤ ⨅ k, (v k:EReal) := le_iInf fun _ => EReal.coe_ennreal_nonneg _
  have hex : (⨅ k, (v k:EReal)) ∈ range ((↑) : ℝ≥0∞ → EReal) := by
    rw [EReal.range_coe_ennreal]
    exact h
  obtain ⟨r,hr⟩ := hex
  rw [← hr,EReal.coe_ennreal_le_coe_ennreal_iff]
  refine le_iInf fun k => EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
  rw [hr]
  exact iInf_le (fun i => (v i:EReal)) k

theorem measurableSup (hf : ∀ k, NonnegativeMeasurable Ω (f k)) :
    NonnegativeMeasurable Ω (fun x => ⨆ k, f k x) := by
  have he : (fun x => ((⨆ k, f k x : ℝ≥0∞):EReal)) =
      (fun x => ⨆ k, (f k x:EReal)) := funext fun x => coeSup fun k => f k x
  unfold NonnegativeMeasurable
  rw [he]
  exact p178_l31 (f := fun k x => (f k x:EReal)) hf

theorem measurableInf (hf : ∀ k, NonnegativeMeasurable Ω (f k)) :
    NonnegativeMeasurable Ω (fun x => ⨅ k, f k x) := by
  have he : (fun x => ((⨅ k, f k x : ℝ≥0∞):EReal)) =
      (fun x => ⨅ k, (f k x:EReal)) := funext fun x => coeInf fun k => f k x
  unfold NonnegativeMeasurable
  rw [he]
  exact p178_l41 (f := fun k x => (f k x:EReal)) hf

end

end Tao.Analysis2.Chapter08

import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative

/-! §7.8. The four Dini derivatives are extended-real bounds on one-sided secant slopes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

abbrev UpperRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y => (slope f x y : EReal)) (𝓝[>] x)

abbrev LowerRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y => (slope f x y : EReal)) (𝓝[>] x)

abbrev UpperLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y => (slope f x y : EReal)) (𝓝[<] x)

abbrev LowerLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y => (slope f x y : EReal)) (𝓝[<] x)

abbrev definition_7_27_1 := UpperRightDini
abbrev UpperRightDiniDerivate := definition_7_27_1
abbrev definition_7_27_2 := LowerRightDini
abbrev LowerRightDiniDerivate := definition_7_27_2
abbrev definition_7_27_3 := UpperLeftDini
abbrev UpperLeftDiniDerivate := definition_7_27_3
abbrev definition_7_27_4 := LowerLeftDini
abbrev LowerLeftDiniDerivate := definition_7_27_4

theorem definition_7_27 (f : ℝ → ℝ) (x : ℝ) :
    let q := fun y => (((f y - f x) / (y - x) : ℝ) : EReal)
    UpperRightDini f x = limsup q (𝓝[>] x) ∧
    LowerRightDini f x = liminf q (𝓝[>] x) ∧
    UpperLeftDini f x = limsup q (𝓝[<] x) ∧
    LowerLeftDini f x = liminf q (𝓝[<] x) := by
  simp [UpperRightDini, LowerRightDini, UpperLeftDini, LowerLeftDini, slope_def_field]

abbrev FourDiniDerivatesByDifferenceQuotients := definition_7_27

theorem p462_l12 (f : ℝ → ℝ) (x : ℝ) :
    let q := fun y => (slope f x y : EReal)
    IsLeast {d | MapClusterPt d (𝓝[>] x) q} (LowerRightDini f x) ∧
    IsGreatest {d | MapClusterPt d (𝓝[>] x) q} (UpperRightDini f x) ∧
    IsLeast {d | MapClusterPt d (𝓝[<] x) q} (LowerLeftDini f x) ∧
    IsGreatest {d | MapClusterPt d (𝓝[<] x) q} (UpperLeftDini f x) := by
  have hr := Chapter05.p324_l26 (slope f x) (𝓝[>] x)
  exact ⟨hr.1, hr.2, Chapter05.p324_l26 (slope f x) (𝓝[<] x)⟩

abbrev DiniExtremesExistWithoutRegularity := p462_l12

theorem p462_l14 {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    UpperRightDini f x = UpperRightDini g x ∧ LowerRightDini f x = LowerRightDini g x ∧
    UpperLeftDini f x = UpperLeftDini g x ∧ LowerLeftDini f x = LowerLeftDini g x := by
  have hs : (fun y => (slope f x y : EReal)) =ᶠ[𝓝 x] (fun y => (slope g x y : EReal)) := by
    filter_upwards [h] with y hy
    rw [slope_def_field, slope_def_field, hy, h.eq_of_nhds]
  have hr := hs.filter_mono (show 𝓝[>] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  have hl := hs.filter_mono (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  exact ⟨limsup_congr hr, liminf_congr hr, limsup_congr hl, liminf_congr hl⟩

abbrev DiniDerivatesDependOnlyOnANeighborhood := @p462_l14

end

end Bruckner.ElementaryRealAnalysis.Chapter07

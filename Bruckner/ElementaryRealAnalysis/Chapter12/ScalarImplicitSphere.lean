import Bruckner.ElementaryRealAnalysis.Chapter12.ScalarImplicit
import Bruckner.ElementaryRealAnalysis.Chapter12.HigherChain
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! §12.6.2. The two graphs over the disk and the choice of a sheet
through a specified point on the sphere. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set ScalarImplicit HigherChainProof
open scoped Topology

namespace ScalarImplicit

def sphereEq (p : Rn 3) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 9
def cap (u : Rn 2) : ℝ := √(9 - u 0 ^ 2 - u 1 ^ 2)
def sheet (b : ℝ) (u : Rn 2) : ℝ := if 0 < b then cap u else -cap u
def disk : Set (Rn 2) := {u | u 0 ^ 2 + u 1 ^ 2 < 9}

theorem three (u : Rn 2) (z : ℝ) : point u z = !₂[u 0, u 1, z] := by
  ext i
  fin_cases i
  · exact point_cast u z 0
  · exact point_cast u z 1
  · exact point_last u z

theorem sphere_value (u : Rn 2) (z : ℝ) :
    sphereEq (point u z) = u 0 ^ 2 + u 1 ^ 2 + z ^ 2 - 9 := by
  rw [three]
  rfl

theorem coord_cont {n : ℕ} (i : Fin n) : Continuous (fun x : Rn n => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i

theorem open_disk : IsOpen disk :=
  isOpen_lt (((coord_cont (n := 2) 0).pow 2).add ((coord_cont 1).pow 2))
    (continuous_const (y := (9 : ℝ)))

theorem cap_cont : Continuous cap :=
  Real.continuous_sqrt.comp
    (((continuous_const (y := (9 : ℝ))).sub ((coord_cont (n := 2) 0).pow 2)).sub
      ((coord_cont 1).pow 2))

theorem sheet_cont (b : ℝ) : Continuous (sheet b) := by
  unfold sheet
  by_cases h : 0 < b
  · simpa only [if_pos h] using (show Continuous (fun u => cap u) from cap_cont)
  · simpa only [if_neg h] using (show Continuous (fun u => -cap u) from cap_cont.neg)

theorem cap_pos {u : Rn 2} (hu : u ∈ disk) : 0 < cap u := by
  change u 0 ^ 2 + u 1 ^ 2 < 9 at hu
  exact Real.sqrt_pos.2 (by linarith)

end ScalarImplicit

variable {u a : Rn 2} {z b : ℝ}

/-- Equations (83)–(84), including the exact projection of the sphere. -/
theorem p776_l11 (u : Rn 2) (z : ℝ) :
    sphereEq (point u z) = 0 ↔
      u 0 ^ 2 + u 1 ^ 2 ≤ 9 ∧ (z = cap u ∨ z = -cap u) := by
  rw [sphere_value, ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    have hδ : 0 ≤ 9 - u 0 ^ 2 - u 1 ^ 2 := by linarith [sq_nonneg z]
    refine ⟨by linarith, ?_⟩
    rw [cap, Real.sq_sqrt hδ]
    linarith
  · rintro ⟨hr, hz⟩
    rw [cap, Real.sq_sqrt (by linarith : 0 ≤ 9 - u 0 ^ 2 - u 1 ^ 2)] at hz
    linarith

abbrev SphereEquationIffEitherSquareRootOnClosedDisk := p776_l11

theorem p776_l16 (h : u 0 ^ 2 + u 1 ^ 2 ≤ 3) :
    sphereEq (point u z) = 0 ↔ z = cap u ∨ z = -cap u := by
  rw [p776_l11, and_iff_right (show u 0 ^ 2 + u 1 ^ 2 ≤ 9 by linarith)]

abbrev BothRootsOnTheSmallerPrintedDisk := @p776_l16

theorem p776_l17 (hu : u ∈ disk) :
    cap u ≠ -cap u ∧ sphereEq (point u (cap u)) = 0 ∧ sphereEq (point u (-cap u)) = 0 := by
  have hr : u 0 ^ 2 + u 1 ^ 2 < 9 := hu
  exact ⟨by linarith [cap_pos hu], (p776_l11 _ _).mpr ⟨hr.le, .inl rfl⟩,
    (p776_l11 _ _).mpr ⟨hr.le, .inr rfl⟩⟩

abbrev TwoDistinctHeightsOverEveryInteriorPoint := @p776_l17

theorem example_12_43 (ha : a ∈ disk) (hz : sphereEq (point a b) = 0) :
    IsOpen disk ∧ a ∈ disk ∧ sheet b a = b ∧ ContinuousOn (sheet b) disk ∧
      ∀ u ∈ disk, sphereEq (point u (sheet b u)) = 0 ∧
        (0 < b → sheet b u = cap u) ∧ (b < 0 → sheet b u = -cap u) := by
  refine ⟨open_disk, ha, ?_, (sheet_cont b).continuousOn, fun u hu => ?_⟩
  · have hp := cap_pos ha
    rcases ((p776_l11 a b).mp hz).2 with h | h
    · rw [sheet, if_pos (show 0 < b by linarith), h]
    · rw [sheet, if_neg (show ¬0 < b by linarith), h]
  · obtain ⟨_, h₁, h₂⟩ := p776_l17 hu
    refine ⟨?_, fun hp => if_pos hp, fun hn => if_neg hn.not_gt⟩
    unfold sheet
    split <;> assumption

abbrev ContinuousSphereSheetThroughAPrescribedPoint := @example_12_43

/-- Dropping the restriction to the dependent neighborhood would allow an
arbitrary switch of sheets, even while keeping the prescribed central value. -/
theorem p777_l22_counterexample (I : Set (Rn 2)) (hI : I ∈ 𝓝 (0 : Rn 2))
    (φ : Rn 2 → ℝ) (hφ : φ 0 = 3) (hz : ∀ u ∈ I, sphereEq (point u (φ u)) = 0) :
    ∃ ψ : Rn 2 → ℝ, ψ 0 = 3 ∧ (∀ u ∈ I, sphereEq (point u (ψ u)) = 0) ∧ ¬EqOn ψ φ I := by
  classical
  let ψ (u : Rn 2) := if u = 0 then φ u else -φ u
  refine ⟨ψ, by simp [ψ, hφ], fun u hu => ?_, ?_⟩
  · have h := hz u hu
    rw [sphere_value] at h ⊢
    unfold ψ
    split
    · exact h
    · rw [neg_sq]; exact h
  · have h₀ : (0 : Rn 2) ∈ disk := by
      change (0 : ℝ) ^ 2 + 0 ^ 2 < 9
      norm_num
    have hnear : ∀ᶠ u in 𝓝[≠] (0 : Rn 2), u ∈ I ∩ disk :=
      (eventually_mem_set.mpr (inter_mem hI (open_disk.mem_nhds h₀))).filter_mono
        nhdsWithin_le_nhds
    have hne : ∀ᶠ u in 𝓝[≠] (0 : Rn 2), u ≠ 0 := self_mem_nhdsWithin
    obtain ⟨u, ⟨hu, hd⟩, hn⟩ := (hnear.and hne).exists
    intro heq
    have he := heq hu
    rw [show ψ u = -φ u from if_neg hn] at he
    have hp := cap_pos hd
    rcases ((p776_l11 u (φ u)).mp (hz u hu)).2 with h | h <;> linarith

abbrev UnrestrictedUniquenessFailsBySwitchingSphereSheets := p777_l22_counterexample

theorem p780_l07 (p : Rn 3) (i : Fin 3) : HasPartialAt sphereEq i p (2 * p i) := by
  have h := partSub (partAdd (partAdd (partPow (coordPart p 0 i) 2)
    (partPow (coordPart p 1 i) 2)) (partPow (coordPart p 2 i) 2)) (partConst p i 9)
  unfold sphereEq
  fin_cases i <;> simpa [show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide] using h

abbrev SpherePartialsAreTwiceTheCoordinates := p780_l07

theorem p780_l10 (u : Rn 2) (z : ℝ) (hz : z ≠ 0) :
    ContDiffOn ℝ 1 sphereEq univ ∧ Partial sphereEq (Fin.last 2) (point u z) ≠ 0 := by
  constructor
  · refine (continuousPartials_iff isOpen_univ).mp
      ⟨fun p _ i => ⟨_, p780_l07 p i⟩, fun i => ?_⟩
    have hc : Continuous (fun p : Rn 3 => 2 * p i) := continuous_const.mul (coord_cont i)
    exact hc.continuousOn.congr fun p _ => p713_l18 (p780_l07 p i)
  · rw [p713_l18 (p780_l07 _ _), point_last]
    exact mul_ne_zero two_ne_zero hz

abbrev SmoothSphereEquationWithNonzeroVerticalPartial := p780_l10

theorem example_12_45_counterexample :
    (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 ≤ 9 ∧ (1 : ℝ) ≠ 0 ∧
    Partial sphereEq (Fin.last 2) (point (0 : Rn 2) 1) ≠ 0 ∧
    ¬∃ φ : Rn 2 → ℝ, LocalScalarSolution sphereEq 0 1 φ := by
  refine ⟨by norm_num, one_ne_zero, (p780_l10 0 1 one_ne_zero).2, ?_⟩
  rintro ⟨φ, hφ, hz⟩
  have h := hz.self_of_nhds
  rw [hφ, sphere_value] at h
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 - 9 = 0 at h
  norm_num at h

abbrev InsideTheBallDoesNotGiveASolutionThroughThePoint := example_12_45_counterexample

/-- Even the printed weak inequality puts the base strictly inside the disk.
It selects a sign, but need not give the prescribed height. -/
theorem p780_l14 (h : a 0 ^ 2 + a 1 ^ 2 + b ^ 2 ≤ 9) (hb : b ≠ 0) :
    IsOpen disk ∧ a ∈ disk ∧ ContinuousOn (sheet b) disk ∧
    ∀ u ∈ disk, sphereEq (point u (sheet b u)) = 0 ∧ sheet b u ≠ 0 ∧
      ∀ i, HasPartialAt (sheet b) i u (-u i / sheet b u) := by
  have ha : a ∈ disk := by
    change a 0 ^ 2 + a 1 ^ 2 < 9
    linarith [sq_pos_of_ne_zero hb]
  have hg (u : Rn 2) (hu : u ∈ disk) :
      sphereEq (point u (sheet b u)) = 0 ∧ sheet b u ≠ 0 := by
    obtain ⟨_, h₁, h₂⟩ := p776_l17 hu
    have hp := cap_pos hu
    unfold sheet
    split
    · exact ⟨h₁, hp.ne'⟩
    · exact ⟨h₂, neg_ne_zero.mpr hp.ne'⟩
  refine ⟨open_disk, ha, (sheet_cont b).continuousOn, fun u hu => ?_⟩
  obtain ⟨hz, hn⟩ := hg u hu
  obtain ⟨hc, hv⟩ := p780_l10 u (sheet b u) hn
  refine ⟨hz, hn, fun i => ?_⟩
  have he : ∀ᶠ v in 𝓝 u, sphereEq (point v (sheet b v)) = 0 :=
    (open_disk.eventually_mem hu).mono fun v hv => (hg v hv).1
  have hd := exercise_12_6_3 isOpen_univ hc (mem_univ _) hv (sheet_cont b).continuousAt he i
  rw [p713_l18 (p780_l07 _ _), p713_l18 (p780_l07 _ _), point_cast, point_last] at hd
  have heq : -(2 * u i) / (2 * sheet b u) = -u i / sheet b u := by
    field_simp
    <;> ring
  rw [heq] at hd
  exact hd

abbrev SignedSphereSheetAndBothPartialFormulasOnTheOpenDisk := @p780_l14

theorem example_12_45_corrected (ha : a 0 ^ 2 + a 1 ^ 2 + b ^ 2 = 9) (hb : b ≠ 0) :
    IsOpen disk ∧ a ∈ disk ∧ sheet b a = b ∧ ContDiffOn ℝ 1 (sheet b) disk ∧
      ∀ u ∈ disk, sphereEq (point u (sheet b u)) = 0 ∧
        (0 < b → sheet b u = cap u) ∧ (b < 0 → sheet b u = -cap u) ∧
        HasPartialAt (sheet b) 0 u (-u 0 / sheet b u) ∧
        HasPartialAt (sheet b) 1 u (-u 1 / sheet b u) := by
  obtain ⟨ho, hm, hc, hg⟩ := p780_l14 ha.le hb
  have hz : sphereEq (point a b) = 0 := by rw [sphere_value, ha, sub_self]
  obtain ⟨_, _, hbase, _, he⟩ := example_12_43 hm hz
  have hd : ContDiffOn ℝ 1 (sheet b) disk := by
    refine (continuousPartials_iff ho).mp
      ⟨fun u hu i => ⟨_, (hg u hu).2.2 i⟩, fun i => ?_⟩
    exact ((coord_cont i).continuousOn.neg.div hc (fun u hu => (hg u hu).2.1)).congr
      (fun u hu => p713_l18 ((hg u hu).2.2 i))
  refine ⟨ho, hm, hbase, hd, fun u hu => ?_⟩
  obtain ⟨h, hpos, hneg⟩ := he u hu
  exact ⟨h, hpos, hneg, (hg u hu).2.2 0, (hg u hu).2.2 1⟩

abbrev SphereGraphThroughANonEquatorialPoint := @example_12_45_corrected

end Bruckner.ElementaryRealAnalysis.Chapter12

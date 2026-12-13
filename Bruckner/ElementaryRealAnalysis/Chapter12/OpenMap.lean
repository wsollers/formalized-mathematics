import Bruckner.ElementaryRealAnalysis.Chapter12.SmoothPartials
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! §12.6. An omitted value would give a continuous logarithm of the
antipodal chord map on a small circle. No Jacobian hypothesis is needed. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Metric Set
open scoped unitInterval

private theorem liftPlaneLog {A : Type*} [TopologicalSpace A]
    (e : Rn 2 ≃L[ℝ] ℂ) (H : I × A → Rn 2) (hc : Continuous H)
    (hn : ∀ p, H p ≠ 0) (l : C(A, ℂ))
    (hl : ∀ u, Complex.exp (l u) = e (H (0, u))) :
    ∃ k : C(A, ℂ), ∀ u, Complex.exp (k u) = e (H (1, u)) := by
  let q : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨_, Complex.exp_ne_zero z⟩
  have hq : IsCoveringMap q := Complex.isCoveringMap_exp
  have hne (p : I × A) : e (H p) ≠ 0 :=
    fun h => hn p (e.injective (h.trans (map_zero e).symm))
  let G : C(I × A, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨e (H p), hne p⟩, (e.continuous.comp hc).subtype_mk hne⟩
  have h₀ (u : A) : G (0, u) = q (l u) := Subtype.ext (hl u).symm
  let L := hq.liftHomotopy G l h₀
  refine ⟨⟨fun u => L (1, u), L.continuous.comp (Continuous.prodMk_right (1 : I))⟩, ?_⟩
  intro u
  exact congrArg Subtype.val (congrFun (hq.liftHomotopy_lifts G l h₀) (1, u))

private theorem noOddPlaneExp {r : ℝ} (hr : 0 < r)
    (l : C(sphere (0 : Rn 2) r, ℂ))
    (hodd : ∀ u, Complex.exp (l (-u)) = -Complex.exp (l u)) : False := by
  have hrank : 1 < Module.rank ℝ (Rn 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    decide
  have hs := isConnected_sphere hrank (0 : Rn 2) hr.le
  letI : PreconnectedSpace (sphere (0 : Rn 2) r) := Subtype.preconnectedSpace hs.isPreconnected
  obtain ⟨w, hw⟩ := hs.nonempty
  let a : sphere (0 : Rn 2) r := ⟨w, hw⟩
  let f : sphere (0 : Rn 2) r → ℝ := fun u => (l u).im
  have hf : Continuous f := Complex.continuous_im.comp l.continuous
  have hg : Continuous (fun u => f (-u)) := hf.comp continuous_neg
  have hex : ∃ v, f v = f (-v) := by
    rcases le_total (f a) (f (-a)) with h | h
    · exact intermediate_value_univ₂ (a := a) (b := -a) hf hg h (by simpa using h)
    · exact intermediate_value_univ₂ (a := -a) (b := a) hf hg (by simpa using h) h
  obtain ⟨v, hv⟩ := hex
  have hre : (l (-v)).re = (l v).re := by
    apply Real.exp_injective
    rw [← Complex.norm_exp, ← Complex.norm_exp, hodd, norm_neg]
  have he : l (-v) = l v := Complex.ext hre hv.symm
  have h := hodd v
  rw [he] at h
  exact Complex.exp_ne_zero _ (CharZero.eq_neg_self_iff.mp h)

set_option maxHeartbeats 800000 in
private theorem openImagePlane {D : Set (Rn 2)} {T : Rn 2 → Rn 2}
    (hD : IsOpen D) (hc : ContinuousOn T D) (hi : InjOn T D) : IsOpen (T '' D) := by
  let e : Rn 2 ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  let S : Type := ↥(sphere (0 : Rn 2) r)
  let P : I × S → Rn 2 := fun p => x + (p.1 : ℝ) • (show ↥(sphere (0 : Rn 2) r) from p.2).val
  have hP : Continuous P := by unfold P; fun_prop
  have hPD (p : I × S) : P p ∈ D := by
    apply hsub
    rw [mem_closedBall, dist_eq_norm]
    unfold P
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1,
      norm_eq_of_mem_sphere p.2]
    exact mul_le_of_le_one_left hr.le p.1.2.2
  let F : I × S → Rn 2 := T ∘ P
  have hF : Continuous F := hc.comp_continuous hP hPD
  have hF₀ (u : S) : F (0, u) = T x := by simp [F, P]
  have hsep (t : I) (u : S) : F (1, u) ≠ F (t, -u) := by
    intro h
    have hp := hi (hPD (1, u)) (hPD (t, -u)) h
    change x + (1 : ℝ) • u.val = x + (t : ℝ) • (-u.val) at hp
    rw [one_smul, smul_neg] at hp
    have hu : u.val = -((t : ℝ) • u.val) := add_left_cancel hp
    have hz : (1 + (t : ℝ)) • u.val = 0 := by
      rw [add_smul, one_smul]
      exact eq_neg_iff_add_eq_zero.mp hu
    exact smul_ne_zero (add_pos_of_pos_of_nonneg zero_lt_one t.2.1).ne'
      (ne_zero_of_mem_sphere hr.ne' u) hz
  -- At y = T x, injectivity separates the two points throughout this homotopy.
  -- Compactness makes the same nonvanishing condition open in y.
  let G (y : Rn 2) (p : I × S) :=
    F (1, p.2) - ((1 - (p.1 : ℝ)) • (y - T x) + F (p.1, -p.2))
  have hG : Continuous (fun p : Rn 2 × I × S => G p.1 p.2) := by
    have h₁ : Continuous (fun p : Rn 2 × I × S => ((1 : I), p.2.2)) := by fun_prop
    have h₂ : Continuous (fun p : Rn 2 × I × S => (p.2.1, -p.2.2)) := by fun_prop
    have h₃ : Continuous (fun p : Rn 2 × I × S =>
        (1 - (p.2.1 : ℝ)) • (p.1 - T x)) := by fun_prop
    exact (hF.comp h₁).sub (h₃.add (hF.comp h₂))
  have hbad : IsClosed (Prod.fst '' {p : Rn 2 × I × S | G p.1 p.2 = 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq hG continuous_const)
  refine ⟨_, ?_, hbad.isOpen_compl, ?_⟩
  · intro y hy
    have hn (p : I × S) : G y p ≠ 0 := fun h => hy ⟨(y, p), h, rfl⟩
    by_contra hmiss
    have hrad (p : I × S) : F p - y ≠ 0 :=
      fun h => hmiss ⟨P p, hPD p, sub_eq_zero.mp h⟩
    have hxy : e (T x - y) ≠ 0 := by
      intro h
      exact hmiss ⟨x, hx, sub_eq_zero.mp (e.injective (h.trans (map_zero e).symm))⟩
    -- Lift along radii from the constant central value, then along moving chords.
    obtain ⟨k, hk⟩ := liftPlaneLog e (fun p => F p - y) (hF.sub continuous_const) hrad
      (ContinuousMap.const S (Complex.log (e (T x - y)))) (fun u => by
        change Complex.exp (Complex.log (e (T x - y))) = e (F (0, u) - y)
        rw [Complex.exp_log hxy, hF₀])
    have hGy : Continuous (G y) := hG.comp (Continuous.prodMk_right y)
    obtain ⟨l, hl⟩ := liftPlaneLog e (G y) hGy hn k (fun u => by
      rw [hk]
      simp only [G, Set.Icc.coe_zero, sub_zero, one_smul, hF₀, sub_add_cancel])
    apply noOddPlaneExp hr l
    intro u
    rw [hl, hl, ← map_neg]
    simp only [G, Set.Icc.coe_one, sub_self, zero_smul, zero_add, neg_neg, neg_sub]
  · rintro ⟨⟨y, p⟩, hp, he⟩
    change y = T x at he
    subst y
    change G (T x) p = 0 at hp
    apply hsep p.1 p.2
    simpa [G, sub_eq_zero] using hp

theorem exercise_12_6_15 {D : Set (Rn 2)} {f g : Rn 2 → ℝ} (hD : IsOpen D)
    (hf : (∀ x ∈ D, ∀ i, ∃ a, HasPartialAt f i x a) ∧ (∀ i, ContinuousOn (Partial f i) D))
    (hg : (∀ x ∈ D, ∀ i, ∃ a, HasPartialAt g i x a) ∧ (∀ i, ContinuousOn (Partial g i) D))
    (hi : InjOn (fun x => (!₂[f x, g x] : Rn 2)) D) :
    IsOpen ((fun x => (!₂[f x, g x] : Rn 2)) '' D) := by
  have hp : ContinuousOn (fun x => ![f x, g x]) D := by
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact ((p772_l17 (f := f) hD).mp hf).continuousOn
    · exact ((p772_l17 (f := g) hD).mp hg).continuousOn
  exact openImagePlane hD
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn hp) hi

abbrev InjectivePlaneMapWithContinuousPartialsHasOpenImage := @exercise_12_6_15

end Bruckner.ElementaryRealAnalysis.Chapter12

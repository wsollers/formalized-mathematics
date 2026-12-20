import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Rigidity
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric Chapter02
open scoped Topology ComplexConjugate
variable {a z : ℂ} {f : ℂ → ℂ} {U : Set ℂ}

-- Keep the finite index set fixed while the sum of multiplicities decreases.
private lemma clearedFactors (o : IsOpen U) (c : IsPreconnected U)
    (s : closedBall (0:ℂ) 1 ⊆ U) (d : Holomorphic f U) (h : unitBoundary f) :
    ∃ (u : ℂ) (A : List ℂ), ‖u‖ = 1 ∧ (∀ a ∈ A, a ∈ disc) ∧
      ∀ z ∈ U, f z * (A.map fun a => 1-conj a*z).prod = u * (A.map fun a => z-a).prod := by
  classical
  let S := (exercise_3_5_8_a o c s d h).toFinset
  have hs : ∀ z ∈ S, z ∈ disc := by
    intro z hz
    exact ((Set.Finite.mem_toFinset _).mp hz).1
  have q : disc ⊆ U := by rw [unitDisc]; exact ball_subset_closedBall.trans s
  have init : ∀ z ∈ disc, f z = 0 → z ∈ S := fun z hz e =>
    (Set.Finite.mem_toFinset _).mpr ⟨hz,e⟩
  let count := fun g : ℂ → ℂ => ∑ z ∈ S, analyticOrderNatAt g z
  suffices ∀ n : ℕ, ∀ g : ℂ → ℂ, count g = n → Holomorphic g U → unitBoundary g →
      (∀ z ∈ disc, g z = 0 → z ∈ S) → ∃ (u : ℂ) (A : List ℂ), ‖u‖ = 1 ∧
      (∀ a ∈ A, a ∈ disc) ∧ ∀ z ∈ U, g z * (A.map fun a => 1-conj a*z).prod =
        u * (A.map fun a => z-a).prod from this _ f rfl d h init
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g N D H Z
    by_cases t : ∀ z ∈ disc, g z ≠ 0
    · obtain ⟨u,hu,r⟩ := exercise_3_5_8_b o c s D H t
      exact ⟨u,[],hu,by simp,fun z hz => by simp [r z hz]⟩
    push Not at t
    obtain ⟨a,ha,v⟩ := t
    obtain ⟨E,B,_,L⟩ := exercise_3_5_8_c o ha (q ha) D H v
    have r (z) (hz : z ∈ disc) : analyticOrderNatAt g z =
        analyticOrderNatAt (Shift a) z + analyticOrderNatAt (remove a g) z := by
      have l : g =ᶠ[𝓝 z] (Shift a * remove a g) :=
        (discOpen.eventually_mem hz).mono fun w hw =>
          (L w (mem_closedBall_zero_iff.mpr (show ‖w‖ < 1 from hw).le)).symm
      have J := (((p027_l15 discOpen).mp (exercise_3_5_4_iii ha).1.2.1).analyticOnNhd discOpen) z hz
      have K := (((p027_l15 o).mp E).analyticOnNhd o) z (q hz)
      have P : analyticOrderAt g z ≠ ⊤ := by
        intro e
        obtain ⟨w,hw,j⟩ := boundaryNotZero s H
        have h₀ := analyticOrderAt_eq_top.mp e
        exact j ((propagate o c ((p027_l15 o).mp D) (q hz)
          (h₀.mono fun _ hy => hy.trans h₀.self_of_nhds.symm) _ hw).trans h₀.self_of_nhds)
      rw [analyticOrderAt_congr l,analyticOrderAt_mul J K] at P
      rw [← analyticOrderNatAt_mul J K (fun e => P (by rw [e,top_add]))
        (fun e => P (by rw [e,add_top]))]
      exact congrArg ENat.toNat (analyticOrderAt_congr l)
    have less : count (remove a g) < n := by
      rw [← N]
      apply Finset.sum_lt_sum (fun z hz => by rw [r z (hs z hz)]; omega)
      refine ⟨a,Z a ha v,?_⟩
      have e := (((p027_l15 discOpen).mp (exercise_3_5_4_iii ha).1.2.1).analyticOnNhd discOpen a
        ha).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (exercise_3_5_4_i ha).1
        ((p035_l26 discOpen (exercise_3_5_4_iii ha).1.2.1
          (exercise_3_5_4_iii (negDisc ha)).1.2.1 (shiftMaps ha)
          (exercise_3_5_4_iii ha).2.1 ha).2.1)
      rw [r a ha]; simp [analyticOrderNatAt,e]
    obtain ⟨u,A,hu,w,F⟩ := ih _ less _ rfl E B (fun z hz l => Z z hz (by
      rw [← L z (mem_closedBall_zero_iff.mpr (show ‖z‖ < 1 from hz).le),l,mul_zero]))
    refine ⟨u,a::A,hu,by simp only [List.forall_mem_cons]; exact ⟨ha,w⟩,fun z hz => ?_⟩
    have l : g z*(1-conj a*z) = (z-a)*remove a g z := by
      unfold remove
      rw [← mul_assoc,← smul_eq_mul (z-a) (dslope g a z),sub_smul_dslope,v,sub_zero]
    simp only [List.map_cons,List.prod_cons,← mul_assoc,l]
    linear_combination (z-a)*F z hz

theorem exercise_3_5_8_d (o : IsOpen U) (c : IsPreconnected U)
    (s : closedBall (0:ℂ) 1 ⊆ U) (d : Holomorphic f U) (h : unitBoundary f) :
    ∃ (u : ℂ) (A : List ℂ), ‖u‖ = 1 ∧ (∀ a ∈ A, a ∈ disc) ∧
      ∀ z ∈ U, (A.map fun a => 1-conj a*z).prod ≠ 0 ∧
        f z = u * (A.map fun a => z-a).prod / (A.map fun a => 1-conj a*z).prod := by
  obtain ⟨u,A,hu,m,e⟩ := clearedFactors o c s d h
  refine ⟨u,A,hu,m,fun z hz => ?_⟩
  have n : (A.map fun a => 1-conj a*z).prod ≠ 0 := by
    intro q
    have v := e z hz
    rw [q,mul_zero] at v
    have j := (mul_eq_zero.mp v.symm).resolve_left (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
    obtain ⟨a,ha,t⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp j)
    have b : ‖z‖ < 1 := (sub_eq_zero.mp t).symm ▸ m a ha
    obtain ⟨w,hw,l⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp q)
    exact denom (m w hw) b.le l
  exact ⟨n,(eq_div_iff n).mpr (e z hz)⟩
abbrev FiniteBlaschkeFormula := @exercise_3_5_8_d

def normalized (f : ℂ → ℂ) (a : ℂ) := Shift (f a) ∘ f ∘ Shift (-a)

lemma normalizedData (d : Holomorphic f disc) (m : MapsTo f disc disc) (ha : a ∈ disc) :
    Holomorphic (normalized f a) disc ∧ MapsTo (normalized f a) disc disc ∧
    normalized f a 0 = 0 ∧
    (∀ z ∈ disc, normalized f a (Shift a z) = Shift (f a) (f z)) ∧
    ‖deriv (normalized f a) 0‖ = ‖deriv f a‖ / (1-‖f a‖^2) * (1-‖a‖^2) := by
  have B := (exercise_3_5_4_iii (negDisc ha)).1
  have C := (exercise_3_5_4_iii (m ha)).1
  have l : Shift (-a) 0 = a := by simp [(exercise_3_5_4_i (negDisc ha)).2.1]
  refine ⟨fun z hz => (C.2.1 _ (m (B.1.mapsTo hz))).comp z
    ((d _ (B.1.mapsTo hz)).comp z (B.2.1 _ hz)),C.1.mapsTo.comp (m.comp B.1.mapsTo),
    by simp [normalized,l,(exercise_3_5_4_i (m ha)).1],fun z hz =>
      by simp [normalized,undo ha hz],?_⟩
  have j := (C.2.1 _ (m (B.1.mapsTo zeroDisc))).hasDerivAt.comp 0
    ((d _ (B.1.mapsTo zeroDisc)).hasDerivAt.comp 0 (B.2.1 _ zeroDisc).hasDerivAt)
  have p {z} (hz : z ∈ disc) : 0 < 1-‖z‖^2 := by
    nlinarith [show ‖z‖ < 1 from hz,norm_nonneg z]
  rw [show deriv (normalized f a) 0 = _ from j.deriv]
  simp only [Function.comp_apply,l,(exercise_3_5_4_i (m ha)).2.2.2,
    (exercise_3_5_4_i (negDisc ha)).2.2.1,norm_neg,norm_mul,norm_div,norm_one,
    ← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_pos (p ha),abs_of_pos (p (m ha))]
  ring

theorem p090_l63 (d : Holomorphic f disc) (m : MapsTo f disc disc) (ha : a ∈ disc) :
    ‖deriv f a‖ ≤ (1-‖f a‖^2)/(1-‖a‖^2) ∧
    (‖deriv f a‖ = (1-‖f a‖^2)/(1-‖a‖^2) →
      ∃ θ : ℝ, ∀ z ∈ disc, f z = Shift (-(f a)) (exp (θ*I)*Shift a z)) := by
  obtain ⟨h,k,e,t,v⟩ := normalizedData d m ha
  have j := lemma_3_5_1 h k e
  have p : 0 < 1-‖a‖^2 := by nlinarith [show ‖a‖ < 1 from ha,norm_nonneg a]
  have q : 0 < 1-‖f a‖^2 := by nlinarith [show ‖f a‖ < 1 from m ha,norm_nonneg (f a)]
  constructor
  · have y := j.2.1; rw [v] at y
    field_simp at y ⊢; linarith
  intro l
  obtain ⟨θ,u⟩ := j.2.2 (Or.inr (by rw [v,l]; field_simp))
  exact ⟨θ,fun z hz => by rw [← u _ (shiftMaps ha hz),t z hz,undo (m ha) (m hz)]⟩
abbrev PickDerivativeExtremizers := @p090_l63

theorem exercise_3_5_10 (d : Holomorphic f disc) (m : MapsTo f disc disc) (ha : a ∈ disc) :
    (∀ z ∈ disc, ‖Shift (f a) (f z)‖ ≤ ‖Shift a z‖) ∧
    ‖deriv f a‖ / (1-‖f a‖^2) ≤ 1/(1-‖a‖^2) ∧
    (((∃ z ∈ disc, z ≠ a ∧ ‖Shift (f a) (f z)‖ = ‖Shift a z‖) ∨
      ‖deriv f a‖ / (1-‖f a‖^2) = 1/(1-‖a‖^2)) → f ∈ Automorphisms disc) ∧
    (f ∈ Automorphisms disc → (∀ z ∈ disc, ‖Shift (f a) (f z)‖ = ‖Shift a z‖) ∧
      ‖deriv f a‖ / (1-‖f a‖^2) = 1/(1-‖a‖^2)) := by
  obtain ⟨h,k,e,t,v⟩ := normalizedData d m ha
  have j := lemma_3_5_1 h k e
  have p : 0 < 1-‖a‖^2 := by nlinarith [show ‖a‖ < 1 from ha,norm_nonneg a]
  refine ⟨fun z hz => by rw [← t z hz]; exact j.1 _ (shiftMaps ha hz),
    (le_div_iff₀ p).mpr (v.ge.trans j.2.1),?_,?_⟩
  · intro l
    obtain ⟨θ,u⟩ := j.2.2 (by
      rcases l with ⟨z,hz,n,q⟩ | q
      · exact Or.inl ⟨_,shiftMaps ha hz,fun r => n ((exercise_3_5_4_iii ha).1.1.injOn hz ha
          (r.trans (exercise_3_5_4_i ha).1.symm)),(congrArg norm (t z hz)).trans q⟩
      exact Or.inr (v.trans ((eq_div_iff p.ne').mp q)))
    have R := rotation (u := exp (θ*I)) (by simp [norm_exp])
    apply bioCongr discOpen (composeBio (composeBio (exercise_3_5_4_iii ha).1 R)
      (exercise_3_5_4_iii (negDisc (m ha))).1)
    intro z hz
    simp only [Function.comp_apply]
    rw [← u _ (shiftMaps ha hz),t z hz,undo (m ha) (m hz)]
  intro H
  have J : normalized f a ∈ Automorphisms disc :=
    composeBio (composeBio (exercise_3_5_4_iii (negDisc ha)).1 H)
      (exercise_3_5_4_iii (m ha)).1
  obtain ⟨L,D⟩ := autoNorm J e
  exact ⟨fun z hz => by rw [← t z hz]; exact L _ (shiftMaps ha hz),
    (eq_div_iff p.ne').mpr (v.symm.trans D)⟩
abbrev SchwarzPick := @exercise_3_5_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

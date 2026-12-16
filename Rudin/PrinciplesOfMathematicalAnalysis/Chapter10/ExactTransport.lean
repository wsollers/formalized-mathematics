import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Poincare

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}


local notation "pb" => definition_10_21
local notation "eqf" => definition_10_13
local notation "F" => definition_10_11_integral
variable {T S : (R n) → R n} {U : Set (R n)}

theorem helper_pullback_regular {m : ℕ} {T : (R n) → R m} {U : Set (R m)}
    {A : (Fin k → Fin m) → (R m) → ℝ} (o : IsOpen E) (u : IsOpen U) (t : MapsTo T E U)
    (c : ContDiffOn ℝ 2 T E) (a : ∀ I, ContDiffOn ℝ 1 (A I) U) (L) :
    ContDiffOn ℝ 1 (pb T A L) E := by
  intro x hx
  have h := c.contDiffAt (o.mem_nhds hx)
  apply ContDiffAt.contDiffWithinAt
  unfold definition_10_21 definition_10_18_df
  apply ContDiffAt.sum
  intro I _
  apply ContDiffAt.mul (((a I).contDiffAt (u.mem_nhds (t hx))).comp x (h.of_le (by decide)))
  apply contDiffAt_prod
  intro i _
  exact ((contDiffAt_pi.mp h (I i)).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
noncomputable abbrev SmoothFormPullback := @helper_pullback_regular

theorem helper_pullback_eq {m : ℕ} {T : (R n) → R m} {U : Set (R m)}
    {A B : (Fin k → Fin m) → (R m) → ℝ} (o : IsOpen E)
    (t : MapsTo T E U) (c : ContDiffOn ℝ 2 T E) (e : eqf U A B) :
    eqf E (pb T A) (pb T B) := by
  intro D Φ h m p
  have v (x) (hx : x ∈ D) := c.contDiffAt (o.mem_nhds (m hx))
  have i (x) (hx : x ∈ D) := (p x hx).differentiableAt one_ne_zero
  have j (x) (hx : x ∈ D) := (v x hx).differentiableAt (by simp)
  have r := (definition_10_10_compact h).measurableSet
  rw [← theorem_10_25 i j r,← theorem_10_25 i j r]
  exact e _ _ h (t.comp m) (fun x hx => ((v x hx).of_le (by decide)).comp x (p x hx))
noncomputable abbrev PullbackRespectsEquality := @helper_pullback_eq

theorem theorem_10_40_pullback (o : IsOpen E) (t : MapsTo T E U) (c : ContDiffOn ℝ 2 T E)
    (a : definition_10_34_closed U A) : definition_10_34_closed E (pb T A) := by
  refine ⟨o,helper_pullback_regular o a.1 t c a.2.1,?_⟩
  have b := helper_pullback_eq o t c a.2.2
  rw [show pb T (0 : (Fin (k+1) → Fin n) → (R n) → ℝ) = 0 by
    funext I x; simp [definition_10_21]] at b
  intro D Φ h m p
  exact (theorem_10_22_c o a.1 t c a.2.1 D Φ h m p).trans (b D Φ h m p)
noncomputable abbrev PullbackClosed := @theorem_10_40_pullback

theorem theorem_10_40_inverse (o : IsOpen E) (u : IsOpen U) (s : MapsTo S U E)
    (c : ContDiffOn ℝ 2 T E) (b : ContDiffOn ℝ 2 S U)
    (r : RightInvOn S T U) : eqf U A (pb S (pb T A)) := by
  intro D Φ h m p
  have v (x) (hx : x ∈ D) := b.contDiffAt (u.mem_nhds (m hx))
  have w (x) (hx : x ∈ D) := c.contDiffAt (o.mem_nhds (s (m hx)))
  have i (x) (hx : x ∈ D) := (p x hx).differentiableAt one_ne_zero
  have j (x) (hx : x ∈ D) := (v x hx).differentiableAt (by simp)
  have q := (definition_10_10_compact h).measurableSet
  rw [← theorem_10_25 i j q,← theorem_10_25
    (fun x hx => (j x hx).comp x (i x hx)) (fun x hx => (w x hx).differentiableAt (by simp)) q]
  apply setIntegral_congr_fun q
  intro x hx
  have e : (T ∘ S ∘ Φ) =ᶠ[𝓝 x] Φ := by
    filter_upwards [(p x hx).continuousAt (u.mem_nhds (m hx))] with y hy
    exact r hy
  simp only [definition_10_11_jacobian,e.eq_of_nhds]
  apply Finset.sum_congr rfl
  intro I _
  have l : (fun y j => (T ∘ S ∘ Φ) y (I j)) =ᶠ[𝓝 x] (fun y j => Φ y (I j)) :=
    e.mono fun y hy => congrArg (fun z : R n => fun j => z (I j)) hy
  rw [l.fderiv_eq]
noncomputable abbrev InversePullbackIdentity := @theorem_10_40_inverse

theorem theorem_10_40 {B : (Fin (k+1) → Fin n) → (R n) → ℝ}
    (o : IsOpen E) (t : MapsTo T E U) (s : MapsTo S U E)
    (c : ContDiffOn ℝ 2 T E) (b : ContDiffOn ℝ 2 S U) (r : RightInvOn S T U)
    (e : ∀ A : (Fin (k+1) → Fin n) → (R n) → ℝ,
      definition_10_34_closed E A → definition_10_34 E A)
    (a : definition_10_34_closed U B) : definition_10_34 U B := by
  obtain ⟨_,P,h,z⟩ := e _ (theorem_10_40_pullback o t c a)
  refine ⟨a.1,pb S P,helper_pullback_regular a.1 o s b h,?_⟩
  intro D Φ q m p
  exact (theorem_10_40_inverse o a.1 s c b r D Φ q m p).trans
    ((helper_pullback_eq a.1 s b z D Φ q m p).trans (theorem_10_22_c a.1 o s b h D Φ q m p).symm)
noncomputable abbrev ExactnessUnderEquivalence := @theorem_10_40

theorem theorem_10_40_convex {B : (Fin (k+1) → Fin n) → (R n) → ℝ}
    (o : IsOpen E) (v : Convex ℝ E) (t : MapsTo T E U) (s : MapsTo S U E)
    (c : ContDiffOn ℝ 2 T E) (b : ContDiffOn ℝ 2 S U) (r : RightInvOn S T U)
    (a : definition_10_34_closed U B) : definition_10_34 U B :=
  theorem_10_40 o t s c b r (fun _ => theorem_10_39 v) a
noncomputable abbrev ConvexEquivalentDomain := @theorem_10_40_convex

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Directions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}


local notation "M" => helper_minor
local notation "valf" => helper_value
local notation "U" => Icc (0:ℝ) 1
variable {a : R n} {f : (R n) → ℝ}

def helper_ray (a x : R n) (t : ℝ) := a + t • (x - a)
noncomputable abbrev RadialPath := @helper_ray
local notation "ray" => helper_ray

def helper_average (k : ℕ) (a : R n) (f : (R n) → ℝ) (x : R n) :=
  ∫ t in U, t^k * f (ray a x t)
noncomputable abbrev WeightedRadialAverage := @helper_average
local notation "avg" => helper_average

theorem helper_average_diff (k : ℕ) (o : IsOpen E) (v : Convex ℝ E) (m : a ∈ E)
    (c : ContDiffOn ℝ 1 f E) :
    ContDiffOn ℝ 1 (avg k a f) E ∧ ∀ x ∈ E, ∀ w : R n,
      fderiv ℝ (avg k a f) x w = ∫ t in U, t^(k+1) * fderiv ℝ f (ray a x t) w := by
  have q (x) (hx : x ∈ E) (t) (ht : t ∈ U) : ray a x t ∈ E :=
    helper_segment_maps (g := fun _ => a) v (fun _ _ => m) hx ht
  let H (x : R n) (t : ℝ) := t^k * f (ray a x t)
  have h (x) (hx : x ∈ E) (t) (ht : t ∈ U) : ContDiffAt ℝ 1 (uncurry H) (x,t) := by
    have u : ContDiffAt ℝ 1 (fun z : (R n) × ℝ => ray a z.1 z.2) (x,t) := by
      unfold helper_ray; fun_prop
    exact (contDiffAt_snd.pow k).mul ((c.contDiffAt (o.mem_nhds (q x hx t ht))).comp (x,t) u)
  obtain ⟨b,r⟩ := helper_integral_c1 o H h
  refine ⟨b,fun x hx w => (r x hx w).trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have l := ((c.contDiffAt (o.mem_nhds (q x hx t ht))).differentiableAt one_ne_zero).hasFDerivAt
  have j := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul t).const_add a)
  have e : HasFDerivAt (fun y => H y t) _ x := (l.comp x j).const_smul (t^k)
  dsimp only
  rw [e.fderiv]
  simp [pow_succ,mul_assoc]
noncomputable abbrev RadialAverageDerivative := @helper_average_diff

theorem helper_average_cont (k : ℕ) (o : IsOpen E) (v : Convex ℝ E) (m : a ∈ E)
    (c : ContDiffOn ℝ 1 f E) {x : R n} (hx : x ∈ E) (w : R n) :
    ContinuousOn (fun t => t^(k+1) * fderiv ℝ f (ray a x t) w) U := by
  have r : MapsTo (ray a x) U E := fun _ ht =>
    helper_segment_maps (g := fun _ => a) v (fun _ _ => m) hx ht
  refine (by fun_prop : ContinuousOn (fun t : ℝ => t^(k+1)) U).mul
    (((c.continuousOn_fderiv_of_isOpen o le_rfl).comp ?_ r).clm_apply continuousOn_const)
  unfold helper_ray; fun_prop
noncomputable abbrev RadialDerivativeContinuous := @helper_average_cont

theorem helper_average_identity (k : ℕ) (o : IsOpen E) (v : Convex ℝ E) (m : a ∈ E)
    (c : ContDiffOn ℝ 1 f E) {x : R n} (hx : x ∈ E) :
    ((k:ℝ)+1) * avg k a f x + fderiv ℝ (avg k a f) x (x-a) = f x := by
  have r : MapsTo (ray a x) U E := fun _ ht =>
    helper_segment_maps (g := fun _ => a) v (fun _ _ => m) hx ht
  have b : ContinuousOn (fun t => ((k:ℝ)+1) * (t^k * f (ray a x t))) U :=
    continuousOn_const.mul ((by fun_prop : ContinuousOn (fun t : ℝ => t^k) U).mul
      (c.continuousOn.comp (by unfold helper_ray; fun_prop) r))
  have j := helper_average_cont k o v m c hx (x-a)
  rw [(helper_average_diff k o v m c).2 x hx,helper_average,← integral_const_mul,
    ← integral_add (b.integrableOn_compact isCompact_Icc) (j.integrableOn_compact isCompact_Icc),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  let g : ℝ → ℝ := fun t => t^(k+1) * f (ray a x t)
  trans g 1 - g 0
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le zero_le_one]
      intro t ht
      have u := ((c.contDiffAt (o.mem_nhds (r ht))).differentiableAt one_ne_zero).hasFDerivAt
      have e : HasDerivAt (ray a x) (x-a) t :=
        helper_segment_deriv (g := fun _ => a) x t
      simpa [g,Nat.cast_add,mul_assoc] using!
        (((hasDerivAt_id' t).pow (k+1)).mul (u.comp_hasDerivAt t e))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact b.add j
  simp [g,helper_ray]
noncomputable abbrev RadialFundamentalIdentity := @helper_average_identity

variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ}

theorem helper_average_closed (v : Convex ℝ E) (m : a ∈ E) (c : definition_10_34_closed E B) :
    definition_10_34_closed E (fun I => avg k a (B I)) := by
  refine ⟨c.1,fun I => (helper_average_diff k c.1 v m (c.2.1 I)).1,helper_value_eq ?_⟩
  intro x hx W
  have r : MapsTo (ray a x) U E := fun _ ht =>
    helper_segment_maps (g := fun _ => a) v (fun _ _ => m) hx ht
  let g (I : Fin (k+2) → Fin n) (t : ℝ) :=
    t^(k+1) * d B I (ray a x t) * M I W
  have h (I) : IntegrableOn (g I) U :=
    ((helper_average_cont k c.1 v m (c.2.1 (I ∘ Fin.succ)) hx (vec (I 0))).mul
      continuousOn_const).integrableOn_compact isCompact_Icc
  have q : (∫ t in U, ∑ I, g I t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have y := helper_value_zero c.1 (definition_10_18_continuous c.1 c.2.1) c.2.2 (r ht) W
    simp only [g,mul_assoc,← Finset.mul_sum]
    exact mul_eq_zero_of_right _ y
  rw [integral_finsetSum _ (fun I _ => h I)] at q
  simp only [helper_value,Pi.zero_apply,zero_mul,Finset.sum_const_zero,definition_10_18]
  refine Eq.trans ?_ q
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [(helper_average_diff k c.1 v m (c.2.1 _)).2 x hx,← integral_mul_const]
  rfl
noncomputable abbrev AveragingPreservesClosedness := @helper_average_closed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

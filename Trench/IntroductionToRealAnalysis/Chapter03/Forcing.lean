import Trench.IntroductionToRealAnalysis.Chapter03.Reduction

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {p h u v U V : ℝ → ℝ} {a b c W : ℝ}

def coeffA (v h : ℝ → ℝ) (a W x : ℝ) := a-area (fun t => h t*v t) 0 x/W
def coeffB (u h : ℝ → ℝ) (b W x : ℝ) := b+area (fun t => h t*u t) 0 x/W
def response (u v h : ℝ → ℝ) (a b W x : ℝ) :=
  a*u x+b*v x+area (fun t => h t*((u t*v x-u x*v t)/W)) 0 x

theorem coefficients (H : Solves p 0 u U) (K : Solves p 0 v V)
    (G : ContinuousOn h (Ici 0)) (a b W : ℝ) {x : ℝ} (e : 0 ≤ x) :
    response u v h a b W x = coeffA v h a W x*u x+coeffB u h b W x*v x := by
  have i : ContinuousOn u (Ici 0) := fun t ht => (H.1 t ht).continuousWithinAt
  have j : ContinuousOn v (Ici 0) := fun t ht => (K.1 t ht).continuousWithinAt
  have I := (lemma_5_2_7 e ((G.mul i).mono Icc_subset_Ici_self)).scale (v x/W)
  have J := (lemma_5_2_7 e ((G.mul j).mono Icc_subset_Ici_self)).scale (u x/W)
  have R := I.1.sub J.1
  have T := p188_l43 R.1 (g := fun t => h t*((u t*v x-u x*v t)/W))
    (fun t _ => by simp only [Pi.mul_apply]; ring)
  unfold response coeffA coeffB
  rw [T.2,R.2,I.2,J.2]; simp only [Pi.mul_def]; ring

theorem variation_of_constants (H : Solves p 0 u U) (K : Solves p 0 v V)
    (G : ContinuousOn h (Ici 0)) (w : W ≠ 0)
    (M : ∀ x ≥ 0, u x*V x-U x*v x = W) (a b : ℝ) :
    Solves p h (response u v h a b W)
      (fun x => coeffA v h a W x*U x+coeffB u h b W x*V x) := by
  have i : ContinuousOn u (Ici 0) := fun t ht => (H.1 t ht).continuousWithinAt
  have j : ContinuousOn v (Ici 0) := fun t ht => (K.1 t ht).continuousWithinAt
  have D (x : ℝ) (hx : x ∈ Ici (0:ℝ)) := ((rayFTC (G.mul j) x hx).div_const W).const_sub a
  have E (x : ℝ) (hx : x ∈ Ici (0:ℝ)) := ((rayFTC (G.mul i) x hx).div_const W).const_add b
  constructor
  · intro x hx
    have T := ((D x hx).mul (H.1 x hx)).add ((E x hx).mul (K.1 x hx))
    apply (T.congr_of_mem (fun _ ht => coefficients H K G a b W ht) hx).congr_deriv
    unfold coeffA coeffB; simp only [Pi.mul_def]; ring
  intro x hx
  have T := ((D x hx).mul (H.2 x hx)).add ((E x hx).mul (K.2 x hx))
  apply T.congr_deriv
  dsimp only
  rw [coefficients H K G a b W hx]
  unfold coeffA coeffB
  simp only [Pi.zero_apply, Pi.mul_def]
  field_simp
  linear_combination h x * (M x hx)

theorem exercise_3_4_28_a (P : BasisPair p u U v V) (G : ContinuousOn h (Ici 0))
    (a b : ℝ) :
    Solves p h (fun x => a*u x+b*v x+area (fun t => h t*(u t*v x-u x*v t)) 0 x)
      (fun x => coeffA v h a 1 x*U x+coeffB u h b 1 x*V x) ∧
    ∀ x ≥ 0, a*u x+b*v x+area (fun t => h t*(u t*v x-u x*v t)) 0 x =
      coeffA v h a 1 x*u x+coeffB u h b 1 x*v x := by
  obtain ⟨H,K,W,_⟩ := P
  have M (x : ℝ) (hx : 0 ≤ x) : u x*V x-U x*v x = 1 := by
    rcases hx.eq_or_lt with rfl|e
    · have T := (((H.1 0 (mem_Ici.mpr le_rfl)).continuousWithinAt.mul (K.2 0 (mem_Ici.mpr le_rfl)).continuousWithinAt).sub
        ((H.2 0 (mem_Ici.mpr le_rfl)).continuousWithinAt.mul (K.1 0 (mem_Ici.mpr le_rfl)).continuousWithinAt)).mono
          (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
      exact tendsto_nhds_unique T.tendsto (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz using (W z hz).2.2.1.symm))
    exact (W x e).2.2.1
  have R : response u v h a b 1 = fun x => a*u x+b*v x+area (fun t => h t*(u t*v x-u x*v t)) 0 x := by
    funext x; simp [response]
  simpa only [R] using And.intro (variation_of_constants H K G one_ne_zero M a b)
    (show ∀ x ≥ 0, response u v h a b 1 x = coeffA v h a 1 x*u x+coeffB u h b 1 x*v x
      from fun _ e => coefficients H K G a b 1 e)
abbrev InhomogeneousSolutionFromNormalizedPair := @exercise_3_4_28_a -- 180:30-46

def forced (h : ℝ → ℝ) (a b x : ℝ) :=
  a*exp (-x)+b*exp x+area (fun t => h t*sinh (x-t)) 0 x

private theorem hyperbolic :
    Solves (fun _ => -1) 0 (fun x => exp (-x)) (fun x => -exp (-x)) ∧
    Solves (fun _ => -1) 0 exp exp ∧
    ∀ x ≥ (0:ℝ), exp (-x)*exp x-(-exp (-x))*exp x = 2 := by
  refine ⟨⟨fun x _ => ?_,fun x _ => ?_⟩,⟨fun x _ => (hasDerivAt_exp x).hasDerivWithinAt,
    fun x _ => ?_⟩,fun x _ => ?_⟩
  · simpa using ((hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Ici 0))
  · simpa using! ((hasDerivAt_id' x).neg.exp.neg.hasDerivWithinAt (s := Ici 0))
  · simpa using ((hasDerivAt_exp x).hasDerivWithinAt (s := Ici 0))
  rw [neg_mul,← exp_add,neg_add_cancel,exp_zero]; norm_num

private theorem forced_eq (h : ℝ → ℝ) (a b : ℝ) :
    forced h a b = response (fun x => exp (-x)) exp h a b 2 := by
  ext x
  have A (t : ℝ) : sinh (x-t) = (exp (-t)*exp x-exp (-x)*exp t)/2 := by
    rw [sinh_eq,← exp_add,← exp_add]; ring_nf
  simp only [forced,response,A]

theorem exercise_3_4_27_a (G : ContinuousOn h (Ici 0)) (a b : ℝ) :
    Solves (fun _ => -1) h (forced h a b)
      (fun x => coeffA exp h a 2 x*(-exp (-x))+coeffB (fun t => exp (-t)) h b 2 x*exp x) := by
  rw [forced_eq]
  exact variation_of_constants hyperbolic.1 hyperbolic.2.1 G (by norm_num) hyperbolic.2.2 a b
abbrev HyperbolicSineGreenKernel := @exercise_3_4_27_a -- 180:3-11

theorem exercise_3_4_27_b (G : ContinuousOn h (Ici 0)) (a b : ℝ) :
    let A := coeffA exp h a 2
    let B := coeffB (fun t => exp (-t)) h b 2
    (∀ x ≥ 0, forced h a b x = A x*exp (-x)+B x*exp x) ∧
    DerivativesOn (forced h a b) (fun x => -(A x*exp (-x))+B x*exp x) (Ici 0) := by
  intro A B
  exact ⟨fun _ hx => by rw [forced_eq]; exact coefficients hyperbolic.1 hyperbolic.2.1 G _ _ _ hx,
    by simpa [A,B] using (exercise_3_4_27_a G a b).1⟩
abbrev ExponentialCoefficientsAndVelocity := @exercise_3_4_27_b -- 180:12-16

end Trench.IntroductionToRealAnalysis.Chapter03

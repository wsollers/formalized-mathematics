import Zorich.MathematicalAnalysis1.AppendixC.Contact
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

namespace Zorich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {I : Set ℝ} {f : ℝ → ℝ} {x p : ℝ}

-- (C.7), including its continuation at the top of printed p. 575.
theorem p591_l46 (hx : x ∈ I) (hp : p ∈ (YoungDual I f).1) :
    x*p - (YoungDual I f).2 p ≤ f x :=
  sub_le_iff_le_add.mpr (problem_c_1_1_d hx hp)
abbrev ReverseDualBound := @p591_l46

theorem p592_l06 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (df : HasDerivAt f p x) :
    p ∈ (YoungDual I f).1 ∧ f x = x*p - (YoungDual I f).2 p := by
  obtain ⟨m,e⟩ := (p591_l20 hf hx df).2.2
  exact ⟨m,by rw [e]; ring⟩
abbrev ContactRecoversHeight := @p592_l06

abbrev twice (I : Set ℝ) (f : ℝ → ℝ) :=
  YoungDual (YoungDual I f).1 (YoungDual I f).2

-- (C.8). On a restricted domain compare the two functions there, not
-- the arbitrary total real extensions of conditionally complete suprema.
theorem p592_l08 (hf : ConvexOn ℝ I f) (df : ∀ x ∈ I, DifferentiableAt ℝ f x) :
    I ⊆ (twice I f).1 ∧ EqOn (twice I f).2 f I := by
  have point (x : ℝ) (hx : x ∈ I) : x ∈ (twice I f).1 ∧ (twice I f).2 x = f x := by
    obtain ⟨hm,he⟩ := p592_l06 hf hx (df x hx).hasDerivAt
    have m : IsGreatest ((fun p => x*p-(YoungDual I f).2 p) '' (YoungDual I f).1) (f x) := by
      refine ⟨⟨deriv f x,hm,he.symm⟩,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      exact p591_l46 hx hp
    exact ⟨m.bddAbove,m.csSup_eq⟩
  exact ⟨fun x hx => (point x hx).1,fun x hx => (point x hx).2⟩
abbrev BiconjugacyOnOriginalDomain := @p592_l08

-- Reading (C.8) as equality of domains can add a missing endpoint.
theorem p592_l11_obstruction :
    let F := fun x : ℝ => x^2
    let S := Ioi (0:ℝ)
    ContDiff ℝ ∞ F ∧ StrictConvexOn ℝ S F ∧ (YoungDual S F).1.Nonempty ∧
      0 ∈ (twice S F).1 ∧ (0:ℝ) ∉ S := by
  intro F S
  have cv : StrictConvexOn ℝ univ F :=
    (by decide : Even (2:ℕ)).strictConvexOn_pow (by decide)
  refine ⟨by unfold F; fun_prop,cv.subset (subset_univ _) (convex_Ioi _),
    ⟨0,0,?_⟩,⟨0,?_⟩,by simp [S]⟩
  · rintro _ ⟨x,_,rfl⟩
    simpa [F] using sq_nonneg x
  · rintro _ ⟨p,hp,rfl⟩
    have c : Continuous (fun x => p*x-F x) := by unfold F; fun_prop
    have lim : Tendsto (fun x => p*x-F x) (𝓝[>] (0:ℝ)) (𝓝 (p*0-F 0)) :=
      (c.tendsto 0).mono_left nhdsWithin_le_nhds
    have k : p*0-F 0 ≤ (YoungDual S F).2 p := by
      apply le_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact le_csSup hp (mem_image_of_mem _ hx)
    have z : F 0 = 0 := by norm_num [F]
    change 0*p-(YoungDual S F).2 p ≤ 0
    linarith
abbrev BiconjugationAddsMissingEndpoint := @p592_l11_obstruction

theorem p592_l13 (hf : StrictConvexOn ℝ univ f) (df : Differentiable ℝ f) :
    twice univ f = (univ,f) := by
  obtain ⟨m,e⟩ := p592_l08 hf.convexOn (fun x _ => df x)
  exact Prod.ext (Subset.antisymm (subset_univ _) m) (funext fun x => e (mem_univ x))
abbrev StrictlyConvexInvolution := @p592_l13

-- The two wells pin the biconjugate at zero below the central hill.
theorem problem_c_3_3_a :
    let F := fun x : ℝ => (x^2-1)^2
    ContDiff ℝ ∞ F ∧ 0 ∈ (twice univ F).1 ∧
    (twice univ F).2 0 = 0 ∧ (twice univ F).2 0 ≠ F 0 := by
  intro F
  let D := YoungDual univ F
  have h0 : 0 ∈ D.1 ∧ D.2 0 = 0 := by
    have h := Chapter05.exercise_5_4_8_d_corrected (f := F) (p := 0)
      (mem_univ (1:ℝ)) (by intro y _; simpa [F] using sq_nonneg (y^2-1))
    simpa [D,F] using h
  have m : IsGreatest ((fun p => 0*p-D.2 p) '' D.1) 0 := by
    refine ⟨⟨0,h0.1,by simp [h0.2]⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have l : -1*p ≤ F (-1)+D.2 p := problem_c_1_1_d (mem_univ (-1:ℝ)) hp
    have r : 1*p ≤ F 1+D.2 p := problem_c_1_1_d (mem_univ (1:ℝ)) hp
    have z : F (-1) = 0 ∧ F 1 = 0 := by norm_num [F]
    change 0*p-D.2 p ≤ 0
    linarith [z.1,z.2]
  have e : (twice univ F).2 0 = 0 := m.csSup_eq
  exact ⟨by unfold F; fun_prop,m.bddAbove,e,by rw [e]; norm_num [F]⟩
abbrev SmoothDoubleWellCounterexample := @problem_c_3_3_a

-- For (b) a function such as −x² may have no finite dual slope.
-- Extend by +∞ off a domain and take every supremum in the complete order.
def profile (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : EReal := by
  classical
  exact if x ∈ I then (f x : EReal) else ⊤

def fullDual (F : ℝ → EReal) (p : ℝ) : EReal := ⨆ x : ℝ, (↑(p*x) : EReal) - F x

theorem p592_l17_bridge (hI : I.Nonempty) (f : ℝ → ℝ) :
    fullDual (profile I f) = profile (YoungDual I f).1 (YoungDual I f).2 := by
  classical
  funext p
  have bound (c : ℝ) : fullDual (profile I f) p ≤ (c : EReal) ↔
      c ∈ upperBounds ((fun x => p*x-f x) '' I) := by
    rw [fullDual, iSup_le_iff]
    constructor
    · intro h
      rintro _ ⟨x,hx,rfl⟩
      simpa only [profile,if_pos hx,← EReal.coe_sub,EReal.coe_le_coe_iff] using h x
    · intro h x
      by_cases hx : x ∈ I
      · have k : p*x-f x ≤ c := h (mem_image_of_mem _ hx)
        simpa only [profile,if_pos hx,← EReal.coe_sub,EReal.coe_le_coe_iff] using k
      · simp [profile,hx]
  by_cases hp : p ∈ (YoungDual I f).1
  · rw [show profile (YoungDual I f).1 (YoungDual I f).2 p =
        ((YoungDual I f).2 p : EReal) by simp [profile,hp]]
    have lub : IsLUB ((fun x => p*x-f x) '' I) ((YoungDual I f).2 p) :=
      isLUB_csSup (hI.image _) hp
    refine le_antisymm ((bound _).mpr lub.1) ?_
    by_contra! h
    obtain ⟨c,hc,lt⟩ := EReal.exists_between_coe_real h
    exact (EReal.coe_lt_coe_iff.mp lt).not_ge (lub.2 ((bound c).mp hc.le))
  · rw [show profile (YoungDual I f).1 (YoungDual I f).2 p = ⊤ by simp [profile,hp]]
    by_contra h
    obtain ⟨c,hc,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    exact hp ⟨c,(bound c).mp hc.le⟩
abbrev ExtendedDualFiniteProfile := @p592_l17_bridge

private theorem reverseGap (z : ℝ) (u v : EReal) :
    (z : EReal)-u ≤ v ↔ (z : EReal)-v ≤ u := by
  cases u <;> cases v <;> simp [← EReal.coe_sub]
  constructor <;> intro h <;> linarith

private theorem twice_le (F : ℝ → EReal) (x : ℝ) : fullDual (fullDual F) x ≤ F x := by
  apply iSup_le
  intro p
  rw [reverseGap, mul_comm x p]
  exact le_iSup (fun y : ℝ => (↑(p*y) : EReal)-F y) x

theorem problem_c_3_3_b (F : ℝ → EReal) :
    fullDual (fullDual (fullDual F)) = fullDual F := by
  funext p
  exact le_antisymm (twice_le (fullDual F) p)
    (iSup_mono fun x => EReal.sub_le_sub le_rfl (twice_le F x))
abbrev TripleDualEqualsDual := @problem_c_3_3_b

end
end Zorich.MathematicalAnalysis1.AppendixC

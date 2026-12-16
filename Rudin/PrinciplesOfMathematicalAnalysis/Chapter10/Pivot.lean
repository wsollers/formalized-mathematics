import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Flips
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.LocalInverse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section
open Function
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ) )
variable {n m : ℕ}
variable {F H : (R n) → R n}

def theorem_10_7_regular (F : (R n) → R n) : Prop :=
  F 0 = 0 ∧ ContDiffAt ℝ 1 F 0 ∧ Bijective (fderiv ℝ F 0)
noncomputable abbrev RegularAtOrigin := @theorem_10_7_regular

def theorem_10_7_prefix (m : ℕ) (F : (R n) → R n) : Prop :=
  ∀ᶠ x in 𝓝 0, ∀ i : Fin n, i.val < m → F x i = x i
noncomputable abbrev FixesInitialCoordinates := @theorem_10_7_prefix

theorem theorem_10_7_chain (f : theorem_10_7_regular F) (h : theorem_10_7_regular H) :
    theorem_10_7_regular (F ∘ H) := by
  have g : ContDiffAt ℝ 1 F (H 0) := h.1.symm ▸ f.2.1
  refine ⟨by simp [h.1,f.1],g.comp _ h.2.1,?_⟩
  rw [fderiv_comp _ (g.differentiableAt one_ne_zero) (h.2.1.differentiableAt one_ne_zero),h.1]
  exact f.2.2.comp h.2.2
noncomputable abbrev RegularComposition := @theorem_10_7_chain

theorem theorem_10_7_pivot (f : theorem_10_7_regular F) (i : Fin n)
    (p : theorem_10_7_prefix i.val F) :
    ∃ k : Fin n, i ≤ k ∧ lineDeriv ℝ (fun x => F x k) 0 (vec i) ≠ 0 := by
  have D := (f.2.1.differentiableAt one_ne_zero).hasFDerivAt
  let proj (j : Fin n) : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have E (j : Fin n) := ((proj j).hasFDerivAt.comp 0 D).hasLineDerivAt (vec i)
  by_contra! H
  have Z : fderiv ℝ F 0 (vec i) = 0 := by
    funext j
    rcases le_or_gt i j with h | h
    · exact (E j).lineDeriv.symm.trans (H j h)
    have eq : (proj j) ∘ F =ᶠ[𝓝 0] (proj j) := p.mono fun _ a => a j h
    have K := congrArg (fun L : (R n) →L[ℝ] ℝ => L (vec i)) (eq.fderiv_eq (𝕜 := ℝ))
    rw [((proj j).hasFDerivAt.comp 0 D).fderiv,(proj j).hasFDerivAt.fderiv] at K
    exact K.trans (by simp [proj,ne_of_lt h])
  have a := f.2.2.1 (Z.trans (map_zero _).symm)
  simpa using congrFun a i
noncomputable abbrev NonzeroPivot := @theorem_10_7_pivot

theorem theorem_10_7_inverse (f : theorem_10_7_regular F) :
    ∃ H, theorem_10_7_regular H ∧ (∀ᶠ x in 𝓝 0, H (F x) = x) ∧
      ∀ᶠ y in 𝓝 0, F (H y) = y := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F 0)
    (LinearMap.ker_eq_bot.mpr f.2.2.1) (LinearMap.range_eq_top.mpr f.2.2.2)
  obtain ⟨s,hs,o,u⟩ := mem_nhds_iff.mp (f.2.1.eventually (by simp))
  have D : HasFDerivAt F (A : (R n) →L[ℝ] (R n)) 0 :=
    (f.2.1.differentiableAt one_ne_zero).hasFDerivAt
  have c : ContDiffOn ℝ 1 F s := fun x hx => (show ContDiffAt ℝ 1 F x from hs hx).contDiffWithinAt
  obtain ⟨U,V,H,a,b,_,e,d,_,_,l,r,g,t,_⟩ := Chapter09.theorem_9_24 o u c D
  have z := l b
  rw [f.1] at z d t
  refine ⟨H,⟨z,g.contDiffAt (e.mem_nhds d),?_⟩,
    eventually_of_mem (a.mem_nhds b) (fun _ h => l h),
    eventually_of_mem (e.mem_nhds d) (fun _ h => r h)⟩
  rw [t.fderiv]
  exact A.symm.bijective
noncomputable abbrev RegularLocalInverse := @theorem_10_7_inverse

theorem theorem_10_7_primitive (f : theorem_10_7_regular F) (i k : Fin n)
    (h : lineDeriv ℝ (fun x => F x k) 0 (vec i) ≠ 0) :
    theorem_10_7_regular (definition_10_5 i (fun x => F x k)) := by
  have c := contDiffAt_pi.mp f.2.1 k
  refine ⟨by simp [definition_10_5,f.1],contDiffAt_pi.mpr fun j => ?_,
    (definition_10_5_invertible i (c.differentiableAt one_ne_zero)).mpr h⟩
  by_cases e : j = i
  · subst j; simpa [definition_10_5] using c
  simpa [definition_10_5,e] using
    (show ContDiffAt ℝ 1 (fun x : R n => x j) 0 from contDiffAt_apply ℝ ℝ _ _)
noncomputable abbrev PivotPrimitive := @theorem_10_7_primitive

theorem theorem_10_7_step (f : theorem_10_7_regular F) (i : Fin n)
    (p : theorem_10_7_prefix i.val F) :
    ∃ (k : Fin n) (G T : (R n) → R n),
      G = definition_10_5 i (fun x => F x k) ∧ theorem_10_7_regular G ∧
      theorem_10_7_regular T ∧ theorem_10_7_prefix (i.val + 1) T ∧
      ∀ᶠ x in 𝓝 0, F x = definition_10_6 i k (T (G x)) := by
  obtain ⟨k,hk,b⟩ := theorem_10_7_pivot f i p
  let G := definition_10_5 i (fun x => F x k)
  have g : theorem_10_7_regular G := theorem_10_7_primitive f i k b
  obtain ⟨H,a,l,r⟩ := theorem_10_7_inverse g
  let B := definition_10_6 i k
  have c : theorem_10_7_regular B := by
    refine ⟨map_zero _,B.contDiff.contDiffAt,?_⟩
    rw [B.hasFDerivAt.fderiv]
    exact B.bijective
  refine ⟨k,G,B ∘ F ∘ H,rfl,g,theorem_10_7_chain c (theorem_10_7_chain f a),?_,?_⟩
  · have t : Tendsto H (𝓝 0) (𝓝 0) := by simpa [a.1] using a.2.1.continuousAt.tendsto
    filter_upwards [t.eventually p,r] with y u v
    intro j hj
    change F (H y) (Equiv.swap i k j) = y j
    refine Eq.trans ?_ (congrFun v j)
    by_cases e : j = i
    · subst j; simp [G,definition_10_5]
    have w : j < i := by omega
    rw [Equiv.swap_apply_of_ne_of_ne e (ne_of_lt (w.trans_le hk)), u j w]
    simp [G,definition_10_5,e]
  filter_upwards [l] with x h
  funext j
  change F x j = F (H (G x)) (Equiv.swap i k (Equiv.swap i k j))
  simp [h]
noncomputable abbrev ExtendFixedPrefix := @theorem_10_7_step

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Implicit
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

def helper_graph (f : ℝ × ℝ → ℝ) (x y : ℝ) :=
  ∃ g : ℝ → ℝ, g y = x ∧ ContinuousAt g y ∧
    ∀ᶠ p in 𝓝 (x,y), f p = 0 ↔ p.1 = g p.2
noncomputable abbrev LocalCoordinateGraph := @helper_graph

theorem helper_regular_graph {f : ℝ × ℝ → ℝ} {x y a : ℝ} (h : ContDiff ℝ 1 f)
    (z : f (x,y) = 0) (d : HasDerivAt (fun t => f (t,y)) a x) (ha : a ≠ 0) :
    helper_graph f x y := by
  let L := fderiv ℝ f (x,y)
  let A : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun r => a*r
      invFun := fun r => a⁻¹*r
      left_inv := fun r => inv_mul_cancel_left₀ ha r
      right_inv := fun r => mul_inv_cancel_left₀ ha r
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := by intros; simp; ring }
  let B := L.comp (.inr ℝ ℝ ℝ)
  have D : HasFDerivAt f L (x,y) := (h.differentiable (by norm_num) _).hasFDerivAt
  have e : L (1,0) = a :=
    (D.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).unique d
  have E : L = (A : ℝ →L[ℝ] ℝ).coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    rw [notation_9_26 L]
    change L (u,0) + L (0,v) = a*u + L (0,v)
    rw [show (u,(0:ℝ)) = u • ((1,0):ℝ × ℝ) by simp, map_smul, e, smul_eq_mul,mul_comm]
  rw [E] at D
  obtain ⟨U,W,g,o,m,_,p,v,c,b,H,_⟩ :=
    theorem_9_28 isOpen_univ (mem_univ _) h.contDiffOn z D
  refine ⟨g,b,c.continuousOn.continuousAt (p.mem_nhds v),?_⟩
  filter_upwards [o.mem_nhds m, (continuous_snd.tendsto (x,y)).eventually (p.mem_nhds v)]
    with q hq hw
  exact (and_iff_right hq).symm.trans (H q.2 hw q.1)
noncomputable abbrev RegularLevelGraph := @helper_regular_graph

theorem helper_fold {f : ℝ × ℝ → ℝ} {x y : ℝ} (A B : ℝ × ℝ → ℝ)
    (ca : Continuous A) (cb : Continuous B) (a : A (x,y) ≠ 0) (b : B (x,y) ≠ 0)
    (h : ∀ u v, f (u,v) = (u-x)^2*A (u,v)+(v-y)*B (u,v)) :
    ¬ helper_graph f x y := by
  rintro ⟨g,e,c,G⟩
  let k := A (x,y)*B (x,y)
  have k0 : k ≠ 0 := mul_ne_zero a b
  let p := fun t : ℝ => (g (y+t*k), y+t*k)
  have T : Tendsto (fun t => y+t*k) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    have C : Continuous (fun t : ℝ => y+t*k) := by fun_prop
    simpa only [zero_mul,add_zero] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have P : Tendsto p (𝓝[>] 0) (𝓝 (x,y)) := by
    have l := c.tendsto.comp T
    rw [e] at l
    exact l.prodMk_nhds T
  have K := ((ca.mul cb).tendsto (x,y) |>.comp P).mul_const k
  obtain ⟨t,ht,F,H⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((P.eventually G).and (K.eventually (lt_mem_nhds (mul_self_pos.mpr k0))))).exists
  have L : f (p t) = 0 := F.mpr rfl
  rw [h (p t).1 (p t).2,show (p t).2 - y = t*k by simp [p]] at L
  change 0 < A (p t)*B (p t)*k at H
  have M := mul_pos ht H
  have N := mul_nonneg (sq_nonneg ((p t).1-x)) (sq_nonneg (A (p t)))
  linarith [congrArg (fun r => r * A (p t)) L]
noncomputable abbrev FoldObstruction := @helper_fold

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09

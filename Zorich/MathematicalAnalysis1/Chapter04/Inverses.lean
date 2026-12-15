import Zorich.MathematicalAnalysis1.Chapter04.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Real

-- 187:23-35 example InverseSine | Closed principal sine branch and its increasing inverse with endpoint values.
theorem example_4_2_8 :
    let X := Icc (-(π/2)) (π/2)
    let Y := Icc (-1:ℝ) 1
    ContinuousOn sin X ∧ StrictMonoOn sin X ∧ BijOn sin X Y ∧ InvOn arcsin sin X Y ∧
      StrictMonoOn arcsin Y ∧ ContinuousOn arcsin Y ∧ arcsin (-1) = -(π/2) ∧ arcsin 1 = π/2 :=
  ⟨continuousOn_sin,strictMonoOn_sin,bijOn_sin,⟨fun _ i => arcsin_sin' i,fun _ i => sin_arcsin' i⟩,
    strictMonoOn_arcsin,continuous_arcsin.continuousOn,arcsin_neg_one,arcsin_one⟩

-- 187:36-39 example InverseCosine | The decreasing closed branch reverses the endpoint order.
theorem example_4_2_9 :
    let X := Icc 0 π
    let Y := Icc (-1:ℝ) 1
    ContinuousOn cos X ∧ StrictAntiOn cos X ∧ BijOn cos X Y ∧ InvOn arccos cos X Y ∧
      StrictAntiOn arccos Y ∧ ContinuousOn arccos Y ∧ arccos (-1) = π ∧ arccos 1 = 0 :=
  ⟨continuousOn_cos,strictAntiOn_cos,bijOn_cos,
    ⟨fun _ i => arccos_cos i.1 i.2,fun _ i => cos_arccos i.1 i.2⟩,
    strictAntiOn_arccos,continuous_arccos.continuousOn,arccos_neg_one,arccos_one⟩

-- 187:40-47 example InverseTangent | Tangent on the open branch runs from minus to plus infinity.
theorem example_4_2_10 :
    let X := Ioo (-(π/2)) (π/2)
    ContinuousOn tan X ∧ StrictMonoOn tan X ∧ tan '' X = univ ∧
      Tendsto tan (𝓝[>] (-(π/2))) atBot ∧ Tendsto tan (𝓝[<] (π/2)) atTop ∧
      InvOn arctan tan X univ ∧ range arctan = X ∧ StrictMono arctan ∧ Continuous arctan :=
  ⟨continuousOn_tan_Ioo,strictMonoOn_tan,image_tan_Ioo,tendsto_tan_neg_pi_div_two,
    tendsto_tan_pi_div_two,⟨fun _ i => arctan_tan i.1 i.2,fun _ _ => tan_arctan _⟩,
    range_arctan,arctan_strictMono,continuous_arctan⟩

-- 187:47-56 claim InverseTangentRadius | Use the smaller of the two tangent increments.
theorem p187_l47 (y ε : ℝ) (p : 0 < ε) (h : -(π/2) < arctan y-ε)
    (k : arctan y+ε < π/2) :
    let l := y-tan (arctan y-ε)
    let r := tan (arctan y+ε)-y
    0 < min l r ∧ arctan (y-l) = arctan y-ε ∧ arctan (y+r) = arctan y+ε ∧
    (∀ z : ℝ, -l < z-y → z-y < r → |arctan z-arctan y| < ε) ∧
    ∀ z : ℝ, |z-y| < min l r → |arctan z-arctan y| < ε := by
  intro l r
  have u : arctan (y-l) = arctan y-ε := by
    unfold l; rw [sub_sub_cancel,arctan_tan h (by linarith)]
  have v : arctan (y+r) = arctan y+ε := by
    rw [show y+r = tan (arctan y+ε) by unfold r; ring,arctan_tan (by linarith) k]
  have s := arctan_lt_arctan_iff.mp (u.trans_lt (sub_lt_self _ p))
  have t := arctan_lt_arctan_iff.mp ((lt_add_of_pos_right _ p).trans_eq v.symm)
  have asymmetric (z : ℝ) (i : -l < z-y) (j : z-y < r) : |arctan z-arctan y| < ε := by
    have m := arctan_strictMono (show y-l < z by linarith)
    have n := arctan_strictMono (show z < y+r by linarith)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨lt_min (by linarith) (by linarith),u,v,asymmetric,fun z i => ?_⟩
  have q := abs_lt.mp (i.trans_le (min_le_left _ _))
  have w := abs_lt.mp (i.trans_le (min_le_right _ _))
  exact asymmetric z q.1 w.2

abbrev cotangent (x : ℝ) := tan (π/2-x)
def arccot (y : ℝ) := π/2-arctan y

-- 187:57-188:6 example InverseCotangent | Reflect the tangent branch to obtain a decreasing bijection with inverse valued in (0,π).
theorem example_4_2_11 :
    (∀ x, cotangent x = (tan x)⁻¹) ∧ ContinuousOn cotangent (Ioo 0 π) ∧
    StrictAntiOn cotangent (Ioo 0 π) ∧ InvOn arccot cotangent (Ioo 0 π) univ ∧
    range arccot = Ioo 0 π ∧ Continuous arccot ∧ StrictAnti arccot ∧
    Tendsto cotangent (𝓝[>] 0) atTop ∧ Tendsto cotangent (𝓝[<] π) atBot ∧
    Tendsto arccot atBot (𝓝 π) ∧ Tendsto arccot atTop (𝓝 0) := by
  have m : MapsTo (fun x => π/2-x) (Ioo 0 π) (Ioo (-(π/2)) (π/2)) := by
    rintro x ⟨i,j⟩; constructor <;> linarith
  have u (x : ℝ) (i : x ∈ Ioo 0 π) : arccot (cotangent x) = x := by
    rw [arccot,cotangent,arctan_tan (m i).1 (m i).2,sub_sub_cancel]
  have v (y : ℝ) : cotangent (arccot y) = y := by
    rw [cotangent,arccot,sub_sub_cancel,tan_arctan]
  refine ⟨tan_pi_div_two_sub,continuousOn_tan_Ioo.comp
    (continuous_const.sub continuous_id).continuousOn m,
    fun _ i _ j h => strictMonoOn_tan (m j) (m i) (sub_lt_sub_left h _),
    ⟨fun x i => u x i,fun y _ => v y⟩,?_,continuous_const.sub continuous_arctan,
    fun _ _ h => sub_lt_sub_left (arctan_strictMono h) _,?_,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩; unfold arccot; constructor <;>
        linarith [neg_pi_div_two_lt_arctan x,arctan_lt_pi_div_two x]
    exact fun x i => ⟨_,u x i⟩
  · apply tendsto_tan_pi_div_two.comp (f := fun x => π/2-x)
    have e : Tendsto (fun x : ℝ => π/2-x) (𝓝[>] 0) (𝓝 (π/2-0)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at e
    refine tendsto_nhdsWithin_iff.mpr ⟨e,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x i using sub_lt_self _ (show 0 < x from i)
  · apply tendsto_tan_neg_pi_div_two.comp (f := fun x => π/2-x)
    have e : Tendsto (fun x : ℝ => π/2-x) (𝓝[<] π) (𝓝 (π/2-π)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [show π/2-π = -(π/2) by ring] at e
    refine tendsto_nhdsWithin_iff.mpr ⟨e,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x i
    change -(π/2) < π/2-x
    linarith [show x < π from i]
  · have t := (tendsto_const_nhds (x := π/2)).sub
      (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    rw [show π/2 - -(π/2) = π by ring] at t
    exact t
  change Tendsto (fun x => π/2-arctan x) atTop (𝓝 0)
  simpa using (tendsto_const_nhds (x := π/2)).sub
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

-- 188:7-12 remark InverseGraphReflection | Swapping coordinates in the graph gives precisely the inverse graph.
theorem p188_l07 {E Y : Set ℝ} {f g : ℝ → ℝ} (i : InvOn g f E Y)
    (u : MapsTo f E Y) (v : MapsTo g Y E) :
    Prod.swap '' ((fun x => (x,f x)) '' E) = (fun y => (y,g y)) '' Y := by
  ext ⟨x,y⟩
  rw [image_image]
  constructor
  · rintro ⟨z,k,h⟩
    exact ⟨f z,u k,by change (f z,g (f z)) = _; rw [i.1 k]; exact h⟩
  rintro ⟨z,k,h⟩
  exact ⟨g z,v k,by simp only [Function.comp_apply,Prod.swap_prod_mk,i.2 k]; exact h⟩

abbrev InverseSine := @example_4_2_8
abbrev InverseCosine := @example_4_2_9
abbrev InverseTangent := @example_4_2_10
abbrev InverseTangentRadius := @p187_l47
abbrev InverseCotangent := @example_4_2_11
abbrev InverseGraphReflection := @p188_l07

end
end Zorich.MathematicalAnalysis1.Chapter04

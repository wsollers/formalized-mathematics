import Kinsey.TopologyOfSurfaces.Chapter04.PuncturedRings
import Kinsey.TopologyOfSurfaces.Chapter04.Collars

/-! Figure 4.44 with the radii that the punctured disc allows. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Metric Rings
noncomputable section

/-- The picture of Figure 4.44 on `A`: ring `n` has radius `r n`, the corners
are where it meets the axes, there are eight triangles between rings `n` and
`n+1` for each `n` in `S`, and ring `n` is made of their sides. -/
def RingDrawing (A : Set ℂ) (S : Set ℤ) (r : ℤ → ℝ) : Prop :=
  ∃ T : Triangulation (Tiles S) Corner A, (∀ i, T.labels i = corners i.1) ∧
    (∀ i p v, weight p v = 1 → (T.chart i p : ℂ) = (r v.2 : ℝ) * compass v) ∧
    ∀ n ∈ S, ∀ z : A, ‖(z : ℂ)‖ = r n ↔
      ∃ i p, T.chart i p = z ∧ ∀ v, weight p v ≠ 0 → v.2 = n

lemma Rings.Spacing.drawing {S : Set ℤ} {P : Set ℝ} (R : Spacing S P) :
    RingDrawing {z | ‖z‖ ∈ P} S (fun n => R.radius n) :=
  ⟨rings R,fun _ => rfl,corner_place R,ring_circle R⟩

/-- Rings of radius `1, 1/2, 1/3, …`. -/
def closedSpacing : Spacing {n | 0 ≤ n} (Ioc 0 1) where
  radius h := (h+1)⁻¹
  depth r := r⁻¹ - 1
  pos r h := h.1
  out n hn h h1 _ := by
    have : (0:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩,by rw [inv_inv]; ring⟩
  back r h := ⟨Int.floor_nonneg.mpr (by linarith [(one_le_inv₀ h.1).mpr h.2]),by
    rw [sub_add_cancel,inv_inv]⟩
  radius_cont := by
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    rintro h ⟨n,hn,h1,_⟩
    have : (0:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  depth_cont := (continuousOn_id.inv₀ fun r h => h.1.ne').sub continuousOn_const

/-- Rings of radius `1/2, 1/3, …` inward and `1/2, 2/3, 3/4, …` outward. -/
def openSpacing : Spacing univ (Ioo 0 1) where
  radius h := if 0 ≤ h then (h+2)⁻¹ else 1 - (2-h)⁻¹
  depth r := if r ≤ 1/2 then r⁻¹ - 2 else 2 - (1-r)⁻¹
  pos r h := h.1
  out n _ h _ _ := by
    by_cases k : 0 ≤ h
    · have a : (h+2)⁻¹ ≤ 1/2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      rw [if_pos k,if_pos a,inv_inv]
      exact ⟨⟨by positivity,by linarith⟩,by ring⟩
    · have k' : h < 0 := not_le.mp k
      have a : (2-h)⁻¹ < 1/2 := by
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
      have b : 0 < (2-h)⁻¹ := inv_pos.mpr (by linarith)
      rw [if_neg k,if_neg (by linarith),sub_sub_cancel,inv_inv]
      exact ⟨⟨by linarith,by linarith⟩,by ring⟩
  back r h := by
    refine ⟨mem_univ _,?_⟩
    by_cases k : r ≤ 1/2
    · have a : 2 ≤ r⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) h.1]; linarith
      rw [if_pos k,if_pos (by linarith),sub_add_cancel,inv_inv]
    · have k' : 1/2 < r := not_le.mp k
      have a : 2 < (1-r)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by linarith [h.2])]; linarith
      rw [if_neg k,if_neg (by linarith),sub_sub_cancel,inv_inv,sub_sub_cancel]
  radius_cont := by
    apply Continuous.continuousOn
    rw [show (fun h : ℝ => if 0 ≤ h then (h+2)⁻¹ else 1 - (2-h)⁻¹) =
      fun h => if 0 ≤ h then (max h 0+2)⁻¹ else 1 - (2-min h 0)⁻¹ by
        funext h; split_ifs with k
        · rw [max_eq_left k]
        · rw [min_eq_left (not_le.mp k).le]]
    refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
    · exact Continuous.inv₀ (by fun_prop) fun h => by positivity
    · exact continuous_const.sub (Continuous.inv₀ (by fun_prop) fun h => by
        have := min_le_right h 0; linarith)
    · rintro h rfl; norm_num
  depth_cont := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.if_le (f' := fun r : Ioo (0:ℝ) 1 => r.1⁻¹ - 2)
      (g' := fun r : Ioo (0:ℝ) 1 => 2 - (1-r.1)⁻¹) ?_ ?_
      (continuous_subtype_val : Continuous fun r : Ioo (0:ℝ) 1 => r.1)
      (continuous_const : Continuous fun _ : Ioo (0:ℝ) 1 => (1/2:ℝ)) ?_
    · exact (continuous_subtype_val.inv₀ fun r => r.2.1.ne').sub continuous_const
    · exact continuous_const.sub (Continuous.inv₀ (by fun_prop) fun r => by
        have := r.2.2; linarith)
    · intro r h
      rw [h]; norm_num

lemma open_region : {z : ℂ | ‖z‖ ∈ Ioo 0 1} = ball (0:ℂ) 1 \ {0} := by
  ext z; simp [and_comm]

lemma closed_region : {z : ℂ | ‖z‖ ∈ Ioc 0 1} = closedBall (0:ℂ) 1 \ {0} := by
  ext z; simp [and_comm]

/-- No drawing on the punctured open disc has a ring of radius one. -/
theorem figure_4_44_counterexample (S : Set ℤ) (h : 0 ∈ S) (r : ℤ → ℝ) (one : r 0 = 1) :
    ¬ RingDrawing (ball (0:ℂ) 1 \ {0}) S r := by
  rintro ⟨T,hl,hc,_⟩
  let i : Tiles S := ⟨((true,true),0,true),h⟩
  let v : Corner := ((false,true),0)
  have hv : v ∈ T.labels i := by rw [hl,mem_corners]; exact Or.inl rfl
  let p : Face (T.labels i) := ⟨Pi.single ⟨v,hv⟩ 1,single_mem_stdSimplex ℝ _⟩
  have w : weight p v = 1 := by simp [weight,hv,p]
  have a := hc i p v w
  have b := (T.chart i p).2.1
  rw [mem_ball_zero_iff,a,one] at b
  simp [compass,v,Rings.sign] at b
abbrev NoRingOfRadiusOne := figure_4_44_counterexample

/-- The punctured open disc is a surface, is not compact, and is filled by
rings of radius `1/2, 1/3, 1/4, …` toward the center and `2/3, 3/4, …` toward
the missing rim. With its rim added, the rings of radius `1, 1/2, 1/3, …` of the
figure fill it. No triangulation of either has finitely many triangles. -/
-- rings on both sides: added because of Errata Kinsey-057.
theorem figure_4_44_corrected :
    (Surface ↥(ball (0:ℂ) 1 \ {0}) ∧
      RingDrawing (ball (0:ℂ) 1 \ {0}) univ
        (fun n => if 0 ≤ n then 1/((n:ℝ)+2) else 1 - 1/(2-(n:ℝ))) ∧
      ∀ (I V : Type) [DecidableEq V], Triangulation I V ↥(ball (0:ℂ) 1 \ {0}) → Infinite I) ∧
    (RingDrawing (closedBall (0:ℂ) 1 \ {0}) {n | 0 ≤ n} (fun n => 1/((n:ℝ)+1)) ∧
      ∀ (I V : Type) [DecidableEq V],
        Triangulation I V ↥(closedBall (0:ℂ) 1 \ {0}) → Infinite I) := by
  have big {A : Set ℂ} (h : ¬ IsCompact A) (I V : Type) [DecidableEq V]
      (T : Triangulation I V A) : Infinite I := by
    by_contra k
    have := (theorem_4_12 T).mpr (not_infinite_iff_finite.mp k)
    exact h (isCompact_iff_compactSpace.mpr this)
  refine ⟨⟨⟨inferInstance,round_plane (isOpen_ball.sdiff isClosed_singleton)⟩,?_,
    big p084_l02.2⟩,?_,big fun h => ?_⟩
  · rw [← open_region]
    convert openSpacing.drawing using 1
    funext n
    simp [openSpacing]
  · rw [← closed_region]
    convert closedSpacing.drawing using 1
    funext n
    simp [closedSpacing]
  · have a : ball (0:ℂ) 1 ∩ (closedBall (0:ℂ) 1 \ {0})ᶜ = {0} := by
      ext z
      constructor
      · rintro ⟨b,c⟩
        by_contra k
        exact c ⟨ball_subset_closedBall b,k⟩
      · rintro rfl
        exact ⟨mem_ball_self one_pos,fun c => c.2 rfl⟩
    exact not_isOpen_singleton (0:ℂ) (a ▸ isOpen_ball.inter h.isClosed.isOpen_compl)
abbrev RingsInPuncturedDisc := figure_4_44_corrected

end
end Kinsey.TopologyOfSurfaces.Chapter04

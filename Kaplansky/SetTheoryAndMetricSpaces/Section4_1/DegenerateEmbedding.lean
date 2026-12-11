import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1

set_option maxHeartbeats 4000000 in
/-- Five points exclude the exceptional degenerate four-point metric. -/
theorem exercise_13 {α : Type*} [MetricSpace α]
    (hfive : ∃ e : Fin 5 → α, Function.Injective e)
    (hdeg : ∀ a b c : α, dist a b + dist b c = dist a c ∨
      dist a c + dist c b = dist a b ∨ dist b a + dist a c = dist b c) :
    ∃ f : α → ℝ, Isometry f := by
  classical
  have geometry (ab ax ay az bx byy bz xy xz yz : ℝ)
      (hab : 0 < ab) (hax : 0 ≤ ax) (hay : 0 ≤ ay) (haz : 0 < az)
      (hbx : 0 ≤ bx) (hby : 0 ≤ byy) (hbz : 0 < bz)
      (hxy : 0 ≤ xy) (hxz : 0 < xz) (hyz : 0 < yz)
      (t1 : ab + bx = ax ∨ ab + ax = bx ∨ ax + bx = ab)
      (t2 : ab + byy = ay ∨ ab + ay = byy ∨ ay + byy = ab)
      (t3 : ax + xy = ay ∨ ax + ay = xy ∨ ay + xy = ax)
      (t4 : bx + xy = byy ∨ bx + byy = xy ∨ byy + xy = bx)
      (t5 : ab + bz = az ∨ ab + az = bz ∨ az + bz = ab)
      (t6 : ax + xz = az ∨ ax + az = xz ∨ az + xz = ax)
      (t7 : ay + yz = az ∨ ay + az = yz ∨ az + yz = ay)
      (t8 : bx + xz = bz ∨ bx + bz = xz ∨ bz + xz = bx)
      (t9 : byy + yz = bz ∨ byy + bz = yz ∨ bz + yz = byy)
      (t10 : xy + yz = xz ∨ xy + xz = yz ∨ xz + yz = xy) :
      |(if ax + ab = bx then -ax else ax) - (if ay + ab = byy then -ay else ay)| = xy := by
    split_ifs <;> rw [abs_eq hxy] <;> grind (splits := 30)
  
  
  obtain ⟨e, he⟩ := hfive
  let a := e 0
  let b := e 1
  have hab : a ≠ b := fun h => (by norm_num : (0 : Fin 5) ≠ 1) (he h)
  let f : α → ℝ := fun x => if dist a x + dist a b = dist b x then -dist a x else dist a x
  refine ⟨f, Isometry.of_dist_eq fun x y => ?_⟩
  have hc : ({a, b, x, y} : Finset α).card ≤ 4 := Finset.card_le_four
  have ht : (Finset.univ.image e).card = 5 := by
    rw [Finset.card_image_iff.mpr he.injOn]
    simp
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, x, y} : Finset α)) (t := Finset.univ.image e) (by omega)
  have hz' : z ≠ a ∧ z ≠ b ∧ z ≠ x ∧ z ≠ y := by simpa using hz
  have tri (u v w : α) : dist u v + dist v w = dist u w ∨
      dist u v + dist u w = dist v w ∨ dist u w + dist v w = dist u v := by
    rcases hdeg u v w with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by simpa only [dist_comm w v] using h))
    · exact Or.inr (Or.inl (by simpa only [dist_comm v u] using h))
  simpa only [f, Real.dist_eq] using geometry
    (dist a b) (dist a x) (dist a y) (dist a z) (dist b x) (dist b y)
    (dist b z) (dist x y) (dist x z) (dist y z)
    (dist_pos.mpr hab) dist_nonneg dist_nonneg (dist_pos.mpr hz'.1.symm)
    dist_nonneg dist_nonneg (dist_pos.mpr hz'.2.1.symm)
    dist_nonneg (dist_pos.mpr hz'.2.2.1.symm) (dist_pos.mpr hz'.2.2.2.symm)
    (tri a b x) (tri a b y) (tri a x y) (tri b x y)
    (tri a b z) (tri a x z) (tri a y z) (tri b x z) (tri b y z) (tri x y z)

abbrev DegenerateTrianglesAndRealEmbedding := @exercise_13

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1

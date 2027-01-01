import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds
import Kinsey.TopologyOfSurfaces.Chapter01.Globe

/-!
Three half-discs glued along one diameter do not fit into the plane. Exercise 6.13 uses this, and it
shows that no edge of a triangulated surface, with or without boundary, lies on three triangles.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
noncomputable section

open Complex Metric Chapter01

private lemma noOddRim (d : Chapter01.Disc → ℂ) (hd : Continuous d) (hn : ∀ z, d z ≠ 0)
    (ho : ∀ z : Circle, d (rim (-z)) = -d (rim z)) : False := by
  obtain ⟨L,hL⟩ := disk_log d hd hn
  obtain ⟨z,_,he⟩ := p012_l23 (fun z => (L (rim z)).im)
    (continuous_im.comp (L.continuous.comp rim_continuous))
  have h : exp (L (rim z) - L (rim (-z))) = -1 := by
    rw [exp_sub,hL,hL,ho,div_neg,div_self (hn _)]
  have hi : (L (rim z) - L (rim (-z))).im = 0 := sub_eq_zero.mpr he
  have hr := congrArg Complex.re h
  rw [exp_re,hi,Real.cos_zero,mul_one,neg_re,one_re] at hr
  exact (Real.exp_pos _).not_ge (hr.le.trans (by norm_num))

/-- Two of the sheets make a disc. A third supplies a way to move one
of two opposite test points off that disc before the other reaches zero. -/
theorem three_sheets {X : Type*} [TopologicalSpace X] {U : Set X} (hu : IsOpen U) {j : U → ℂ}
    (jc : Continuous j) (ji : Function.Injective j) {sheet : ℂ → X} {spur : ℝ → X}
    (sheet_cont : Continuous sheet) (spur_cont : Continuous spur) (base : spur 0 = sheet 0)
    (ho : sheet 0 ∈ U)
    (inj : ∀ {z w : ℂ}, ‖z‖ < 1 → ‖w‖ < 1 → sheet z = sheet w → z = w)
    (separate : ∀ {z : ℂ}, ‖z‖ < 1 → ∀ {t : ℝ}, 0 < t → t < 1 → sheet z ≠ spur t) : False := by
  obtain ⟨a,ha,hA⟩ := Metric.isOpen_iff.mp (hu.preimage sheet_cont) 0 ho
  obtain ⟨b,hb,hB⟩ := Metric.isOpen_iff.mp (hu.preimage spur_cont) 0
    (show spur 0 ∈ U by rw [base]; exact ho)
  obtain ⟨r,hr,h⟩ := exists_between (lt_min (lt_min ha hb) zero_lt_one)
  obtain ⟨h',hr1⟩ := lt_min_iff.mp h
  obtain ⟨hra,hrb⟩ := lt_min_iff.mp h'
  let f (z : Chapter01.Disc) := r • z.val
  let t (z : Chapter01.Disc) := 1 - 2*‖z.val‖
  let g (z : Chapter01.Disc) := t z • f z
  have fc : Continuous f := by unfold f; fun_prop
  have tc : Continuous t := by unfold t; fun_prop
  have bound (z : Chapter01.Disc) : ‖f z‖ ≤ r ∧ ‖g z‖ ≤ r ∧ t z ≤ 1 := by
    have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have ht : |t z| ≤ 1 := by unfold t; rw [abs_le]; constructor <;> linarith [norm_nonneg z.val]
    have hf : ‖f z‖ ≤ r := by
      rw [show f z = r • z.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz
    refine ⟨hf,?_,(le_abs_self _).trans ht⟩
    rw [show g z = t z • f z from rfl,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hf
  let p (z : Chapter01.Disc) := sheet (f z)
  let q (z : Chapter01.Disc) := if t z ≤ 0 then sheet (g z) else spur (r*t z)
  have pc : Continuous p := sheet_cont.comp fc
  have qc : Continuous q := by
    apply Continuous.if_le (sheet_cont.comp (tc.smul fc))
      (spur_cont.comp (continuous_const.mul tc)) tc continuous_const
    intro z hz
    simp [hz,base]
  have inside (z : ℂ) (hz : ‖z‖ ≤ r) : sheet z ∈ U :=
    hA (show z ∈ ball 0 a by simpa [mem_ball] using hz.trans_lt hra)
  have pu (z) : p z ∈ U := inside _ (bound z).1
  have qu (z) : q z ∈ U := by
    unfold q
    split
    · exact inside _ (bound z).2.1
    · rename_i ht
      have hl := mul_pos hr (lt_of_not_ge ht)
      apply hB
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hl]
      exact (mul_le_of_le_one_right hr.le (bound z).2.2).trans_lt hrb
  have ne (z) : p z ≠ q z := by
    unfold p q
    split
    · rename_i ht
      intro e
      have eq := inj ((bound z).1.trans_lt hr1) ((bound z).2.1.trans_lt hr1) e
      have hz : (1 - t z) • f z = 0 := by rw [sub_smul,one_smul]; exact sub_eq_zero.mpr eq
      have hf := (smul_eq_zero.mp hz).resolve_left (by linarith)
      change r • z.val = 0 at hf
      have h0 := (smul_eq_zero.mp hf).resolve_left hr.ne'
      norm_num [t,h0] at ht
    · rename_i ht
      exact separate ((bound z).1.trans_lt hr1) (mul_pos hr (lt_of_not_ge ht))
        ((mul_le_of_le_one_right hr.le (bound z).2.2).trans_lt hr1)
  let u (z) : U := ⟨p z,pu z⟩
  let v (z) : U := ⟨q z,qu z⟩
  apply noOddRim (fun z => j (u z) - j (v z))
    ((jc.comp (pc.subtype_mk pu)).sub (jc.comp (qc.subtype_mk qu)))
    (fun z e => ne z (congrArg Subtype.val (ji (sub_eq_zero.mp e))))
  have swap (z : Circle) : v (rim z) = u (rim (-z)) := by
    apply Subtype.ext
    change q _ = p _
    norm_num [q,p,g,t,f,rim,z.norm_coe]
  intro z
  rw [swap,swap,neg_neg,neg_sub]

end
end Kinsey.TopologyOfSurfaces.Chapter04

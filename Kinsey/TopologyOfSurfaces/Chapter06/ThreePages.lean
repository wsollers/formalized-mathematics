import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds
import Kinsey.TopologyOfSurfaces.Chapter01.Globe

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Complex Metric Chapter01

/-! Three cones on intervals. Glue their bases in the same direction,
and glue the right radial side of sector i to the next left side.
Clipping the two real parameters gives the same quotient as restricting
to the closed rectangles: the clipping map has a continuous section. -/
namespace TripleSeam
abbrev Pieces := Fin 3 × ℝ × ℝ
def code (p : Pieces) : Pieces :=
  let x := max (-1) (min 1 p.2.1)
  let y := max 0 (min 1 p.2.2)
  if y = 1 then (0,0,1)
  else if y = 0 then (0,if x = 1 then -1 else x,0)
  else if x = 1 then (p.1+1,-1,y)
  else (p.1,x,y)

abbrev Space := Quotient (Setoid.ker code)
def project : Pieces → Space := Quotient.mk _
lemma cont : Continuous project := continuous_quotient_mk'

def sheet (z : ℂ) : Space :=
  if 0 ≤ z.im then project (0,z.re,z.im) else project (1,z.re,-z.im)
def spur (t : ℝ) : Space := project (2,0,t)

lemma sheet_cont : Continuous sheet := by
  unfold sheet
  refine Continuous.if_le ?_ ?_ continuous_const continuous_im ?_
  · exact cont.comp (show Continuous (fun z : ℂ => ((0,z.re,z.im) : Pieces)) by fun_prop)
  · exact cont.comp (show Continuous (fun z : ℂ => ((1,z.re,-z.im) : Pieces)) by fun_prop)
  intro z h
  apply Quotient.sound
  change code _ = code _
  norm_num [code,← h]

lemma spur_cont : Continuous spur :=
  cont.comp (show Continuous (fun t : ℝ => ((2,0,t) : Pieces)) by fun_prop)

lemma base : spur 0 = sheet 0 := by
  simp only [sheet,zero_im,le_refl,if_true]
  apply Quotient.sound
  change code _ = code _
  norm_num [code]

lemma local_code (i : Fin 3) (x y : ℝ) (hx : |x| < 1) (h : 0 ≤ y) (hy : y < 1) :
    code (i,x,y) = (if y = 0 then 0 else i,x,y) := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  by_cases e : y = 0 <;>
    simp [code,min_eq_right b.le,max_eq_right a.le,min_eq_right hy.le,max_eq_right h,
      hy.ne,b.ne,e]

def side (z : ℂ) : Fin 3 := if 0 ≤ z.im then 0 else 1

lemma coord (z : ℂ) : sheet z = project (side z,z.re,|z.im|) := by
  by_cases h : 0 ≤ z.im
  · simp [sheet,side,h,abs_of_nonneg h]
  · simp [sheet,side,h,abs_of_neg (not_le.mp h)]

lemma pointCode (z : ℂ) (h : ‖z‖ < 1) :
    code (side z,z.re,|z.im|) = (side z,z.re,|z.im|) := by
  rw [local_code _ _ _ ((abs_re_le_norm z).trans_lt h) (abs_nonneg _)
    ((abs_im_le_norm z).trans_lt h)]
  by_cases hz : z.im = 0 <;> simp [side,hz]

lemma inj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (e : sheet z = sheet w) : z = w := by
  rw [coord,coord] at e
  have h : code (side z,z.re,|z.im|) = code (side w,w.re,|w.im|) := Quotient.exact e
  rw [pointCode z hz,pointCode w hw] at h
  obtain ⟨a,h'⟩ := Prod.mk.inj h
  obtain ⟨b,c⟩ := Prod.mk.inj h'
  apply Complex.ext b
  by_cases s : 0 ≤ z.im <;> by_cases t : 0 ≤ w.im
  · simpa [abs_of_nonneg s,abs_of_nonneg t] using c
  · simp only [side,if_pos s,if_neg t] at a
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1) a)
  · simp only [side,if_neg s,if_pos t] at a
    exact False.elim ((by decide : (1 : Fin 3) ≠ 0) a)
  · simpa [abs_of_neg (not_le.mp s),abs_of_neg (not_le.mp t)] using c

lemma separate {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    sheet z ≠ spur t := by
  intro e
  rw [coord] at e
  have h : code (side z,z.re,|z.im|) = code (2,0,t) := Quotient.exact e
  rw [pointCode z hz,local_code _ _ _ (by norm_num) ht.le ht',if_neg ht.ne'] at h
  have a : side z = 2 := congrArg Prod.fst h
  unfold side at a
  split at a
  · exact (by decide : (0 : Fin 3) ≠ 2) a
  · exact (by decide : (1 : Fin 3) ≠ 2) a

private lemma noOddRim (d : Disc → ℂ) (hd : Continuous d) (hn : ∀ z, d z ≠ 0)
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

/-- Two sheets make a disc. A third supplies a way to move one
of two opposite test points off that disc before the other reaches zero. -/
theorem exercise_6_13 : ¬ Chapter04.Surface Space := by
  intro hs
  obtain ⟨U,hu,ho,⟨chart⟩⟩ := (Chapter04.p071_l04 _).mp (hs.2 (sheet 0))
  obtain ⟨a,ha,hA⟩ := Metric.isOpen_iff.mp (hu.preimage sheet_cont) 0 ho
  obtain ⟨b,hb,hB⟩ := Metric.isOpen_iff.mp (hu.preimage spur_cont) 0
    (show spur 0 ∈ U by rw [base]; exact ho)
  obtain ⟨r,hr,h⟩ := exists_between (lt_min (lt_min ha hb) zero_lt_one)
  obtain ⟨h',hr1⟩ := lt_min_iff.mp h
  obtain ⟨hra,hrb⟩ := lt_min_iff.mp h'
  let f (z : Disc) := r • z.val
  let t (z : Disc) := 1 - 2*‖z.val‖
  let g (z : Disc) := t z • f z
  have fc : Continuous f := by unfold f; fun_prop
  have tc : Continuous t := by unfold t; fun_prop
  have bound (z : Disc) : ‖f z‖ ≤ r ∧ ‖g z‖ ≤ r ∧ t z ≤ 1 := by
    have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have ht : |t z| ≤ 1 := by unfold t; rw [abs_le]; constructor <;> linarith [norm_nonneg z.val]
    have hf : ‖f z‖ ≤ r := by
      rw [show f z = r • z.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz
    refine ⟨hf,?_,(le_abs_self _).trans ht⟩
    rw [show g z = t z • f z from rfl,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hf
  let p (z : Disc) := sheet (f z)
  let q (z : Disc) := if t z ≤ 0 then sheet (g z) else spur (r*t z)
  have pc : Continuous p := sheet_cont.comp fc
  have qc : Continuous q := by
    apply Continuous.if_le (sheet_cont.comp (tc.smul fc))
      (spur_cont.comp (continuous_const.mul tc)) tc continuous_const
    intro z hz
    simp [g,hz,base]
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
  let j : U → ℂ := Complex.orthonormalBasisOneI.repr.symm ∘ chart
  have jc : Continuous j := Complex.orthonormalBasisOneI.repr.symm.continuous.comp chart.continuous
  have ji : Function.Injective j := Complex.orthonormalBasisOneI.repr.symm.injective.comp chart.injective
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
abbrev TripleSeamIsNotASurface := exercise_6_13

end TripleSeam
end
end Kinsey.TopologyOfSurfaces.Chapter06

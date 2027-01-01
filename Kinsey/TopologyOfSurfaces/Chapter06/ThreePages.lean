import Kinsey.TopologyOfSurfaces.Chapter04.ThreeSheets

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

/-- Two sheets make a disc around a seam point, and the third sheet leaves it. -/
theorem exercise_6_13 : ¬ Chapter04.Surface Space := by
  intro hs
  obtain ⟨U,hu,ho,⟨chart⟩⟩ := (Chapter04.p071_l04 _).mp (hs.2 (sheet 0))
  exact Chapter04.three_sheets hu (j := Complex.orthonormalBasisOneI.repr.symm ∘ chart)
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp chart.continuous)
    (Complex.orthonormalBasisOneI.repr.symm.injective.comp chart.injective)
    sheet_cont spur_cont base ho inj separate
abbrev TripleSeamIsNotASurface := exercise_6_13

end TripleSeam
end
end Kinsey.TopologyOfSurfaces.Chapter06

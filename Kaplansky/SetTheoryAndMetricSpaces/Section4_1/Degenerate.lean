import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set

theorem exercise_13a (a b c : ℝ) :
    dist a b + dist b c = dist a c ∨ dist a c + dist c b = dist a b ∨
      dist b a + dist a c = dist b c := by
  rcases le_total a b with hab | hab <;>
    rcases le_total a c with hac | hac <;>
    rcases le_total b c with hbc | hbc <;>
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hac),
      abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hbc)] <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
abbrev RealTrianglesDegenerate := exercise_13a

theorem exercise_13c : ∃ m : MetricSpace (Fin 4),
    (∀ a b c, @dist _ m.toDist a b + @dist _ m.toDist b c = @dist _ m.toDist a c ∨
      @dist _ m.toDist a c + @dist _ m.toDist c b = @dist _ m.toDist a b ∨
      @dist _ m.toDist b a + @dist _ m.toDist a c = @dist _ m.toDist b c) ∧
    ¬ ∃ f : Fin 4 → ℝ, ∀ a b, dist (f a) (f b) = @dist _ m.toDist a b := by
  let v : Fin 4 → ℝ × ℝ := ![(0,0), (1,0), (1,1), (0,1)]
  let f : Fin 4 → WithLp 1 (ℝ × ℝ) := fun i => WithLp.toLp 1 (v i)
  have hf : Function.Injective f := by
    intro a b h
    have hh := (WithLp.toLp_injective 1) h
    fin_cases a <;> fin_cases b <;> simp_all [v]
  let m := MetricSpace.induced f hf inferInstance
  have hd (i j : Fin 4) : @dist _ m.toDist i j =
      |(v i).1-(v j).1| + |(v i).2-(v j).2| := taxicabPlane (f i) (f j)
  refine ⟨m, ?_, ?_⟩
  · intro a b c
    simp only [hd]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [v]
  · rintro ⟨g, hg⟩
    have h01 := hg 0 1
    have h03 := hg 0 3
    have h13 := hg 1 3
    have h02 := hg 0 2
    have h12 := hg 1 2
    have h23 := hg 2 3
    norm_num [hd, v, Real.dist_eq, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h01 h03 h13 h02 h12 h23
    rcases (abs_eq (by norm_num)).mp h01 with h01 | h01 <;>
      rcases (abs_eq (by norm_num)).mp h03 with h03 | h03 <;>
      rcases (abs_eq (by norm_num)).mp h13 with h13 | h13 <;>
      rcases (abs_eq (by norm_num)).mp h02 with h02 | h02 <;>
      rcases (abs_eq (by norm_num)).mp h12 with h12 | h12 <;>
      rcases (abs_eq (by norm_num)).mp h23 with h23 | h23 <;> linarith
abbrev FourPointDegenerateCounterexample := exercise_13c

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1

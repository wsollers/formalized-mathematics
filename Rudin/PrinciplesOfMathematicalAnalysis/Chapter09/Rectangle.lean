import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.MeanValue
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Partials

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Chapter05
variable {a b h k : ℝ} {f p q d : ℝ → ℝ → ℝ}

def definition_9_39 {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) :=
  fun x => lineDeriv ℝ (fun y => lineDeriv ℝ g y (EuclideanSpace.single j 1))
    x (EuclideanSpace.single i 1)
noncomputable abbrev SecondCoordinateDerivative := @definition_9_39

theorem helper_segment_mean {u v : ℝ → ℝ} (h : a ≠ b)
    (D : ∀ t ∈ uIcc a b, HasDerivAt u (v t) t) :
    ∃ t ∈ uIoo a b, u b - u a = (b-a) * v t := by
  rcases h.lt_or_gt with e|e
  · rw [uIcc_of_le e.le] at D
    rw [uIoo_of_lt e]
    exact theorem_5_10 e (fun x hx => (D x hx).continuousAt.continuousWithinAt)
      (fun x hx => D x (Ioo_subset_Icc_self hx))
  rw [uIcc_of_ge e.le] at D
  rw [uIoo_of_gt e]
  obtain ⟨t,m,q⟩ := theorem_5_10 (f := u) (F := v) e
    (fun x hx => (D x hx).continuousAt.continuousWithinAt)
    (fun x hx => D x (Ioo_subset_Icc_self hx))
  exact ⟨t,m,by linarith⟩
noncomputable abbrev OrientedMeanValue := @helper_segment_mean

theorem theorem_9_40 (hh : h ≠ 0) (hk : k ≠ 0)
    (D : ∀ x ∈ uIcc a (a+h), ∀ y ∈ uIcc b (b+k),
      HasDerivAt (fun t => f t y) (p x y) x ∧ HasDerivAt (p x) (d x y) y) :
    ∃ x ∈ uIoo a (a+h), ∃ y ∈ uIoo b (b+k),
      f (a+h) (b+k) - f (a+h) b - f a (b+k) + f a b = h * k * d x y := by
  obtain ⟨x,hx,E⟩ := helper_segment_mean (a := a) (b := a+h)
    (u := fun t => f t (b+k) - f t b) (v := fun t => p t (b+k) - p t b)
    (by simpa [eq_comm] using hh)
    (fun t ht => (D t ht _ right_mem_uIcc).1.sub (D t ht _ left_mem_uIcc).1)
  obtain ⟨y,hy,F⟩ := helper_segment_mean (a := b) (b := b+k) (u := p x) (v := d x)
    (by simpa [eq_comm] using hk) (fun t ht => (D x (uIoo_subset_uIcc_self hx) t ht).2)
  refine ⟨x,hx,y,hy,?_⟩
  rw [F] at E
  linarith
noncomputable abbrev RectangleMeanValue := @theorem_9_40

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09

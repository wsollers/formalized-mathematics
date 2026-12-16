import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Independence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

variable {E : Set (R n)}

def helper_density (A : (Fin k → Fin n) → (R n) → ℝ) (L : (R k) →L[ℝ] (R n)) (x : R n) :=
  ∑ I, A I x * J I L 0
noncomputable abbrev FormOnLinearDirections := @helper_density

theorem helper_density_detect (o : IsOpen E) (a : ∀ I, ContinuousOn (A I) E)
    (h : ∀ Φ : (R k) → R n, definition_10_30 E Φ → F A (Q k) Φ = 0)
    (L : (R k) →L[ℝ] (R n)) {x : R n} (m : x ∈ E) : helper_density A L x = 0 := by
  let g := helper_density A L
  by_contra b
  have c : ContinuousOn g E := continuousOn_finsetSum _ fun I _ => (a I).mul continuousOn_const
  have w : ContinuousAt (fun y => g x * g y) x :=
    continuousAt_const.mul (c.continuousAt (o.mem_nhds m))
  obtain ⟨U,t,p,u⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds m) (w (Ioi_mem_nhds (mul_self_pos.mpr b))))
  let T : ℝ × (R k) → R n := fun y => x + y.1 • L y.2
  have z : ({0} : Set ℝ) ×ˢ Q k ⊆ T ⁻¹' U := by
    rintro ⟨r,y⟩ ⟨hr,_⟩
    change r = 0 at hr
    simpa [T,hr] using u
  obtain ⟨O,W,i,_,j,l,q⟩ := generalized_tube_lemma isCompact_singleton example_10_4_compact
    (p.preimage (show Continuous T by unfold T; fun_prop)) z
  obtain ⟨r,v,rp⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (i.mem_nhds (j rfl))) (self_mem_nhdsWithin (s := Ioi (0:ℝ))))
  let Φ := fun y => x + r • L y
  have e (y) (hy : y ∈ Q k) : Φ y ∈ U := q (a := (r,y)) ⟨v,l hy⟩
  have M : MapsTo Φ (Q k) E := fun y hy => (t (e y hy)).1
  have P (y) (hy : y ∈ Q k) : 0 < g x * g (Φ y) := (t (e y hy)).2
  have C : ContDiff ℝ 2 Φ := by unfold Φ; fun_prop
  have H := h Φ ⟨o,M,fun _ _ => C.contDiffAt⟩
  have D (I : Fin k → Fin n) (y : R k) : J I Φ y = r^k * J I L 0 := by
    have f : HasFDerivAt Φ (r • L) y := (L.hasFDerivAt.const_smul r).const_add _
    rw [definition_10_11_matrix _ f.differentiableAt,
      definition_10_11_matrix _ L.hasFDerivAt.differentiableAt,f.fderiv,L.hasFDerivAt.fderiv]
    have H' := Matrix.det_smul (Matrix.of fun i j => L (vec j) (I i)) r
    rw [Fintype.card_fin] at H'
    exact H'
  have G : (∫ y in Q k, g (Φ y)) = 0 := by
    have B : F A (Q k) Φ = r^k * ∫ y in Q k, g (Φ y) := by
      unfold definition_10_11_integral
      rw [← integral_const_mul]
      congr 1
      funext y
      simp only [g,helper_density,Finset.mul_sum,D]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [B] at H
    exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (ne_of_gt rp))
  have ne : (interior (Q k)).Nonempty := by
    by_contra! f
    have l' := helper_simplex_dense k
    rw [f,closure_empty] at l'
    have hx : (0 : R k) ∈ Q k := by simp [example_10_4_simplex]
    rw [← l'] at hx
    exact hx
  have sc : ContinuousOn (fun y => g x * g (Φ y)) (Q k) :=
    continuousOn_const.mul (c.comp C.continuous.continuousOn M)
  have pos : 0 < ∫ y in Q k, g x * g (Φ y) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (sc.integrableOn_compact example_10_4_compact)).mpr
    · exact (isOpen_interior.measure_pos volume ne).trans_le
        (measure_mono fun y hy => ⟨(P y (interior_subset hy)).ne',interior_subset hy⟩)
    exact (ae_restrict_mem example_10_4_closed.measurableSet).mono fun y hy => (P y hy).le
  rw [integral_const_mul,G,mul_zero] at pos
  exact lt_irrefl _ pos
noncomputable abbrev AffineSimplexDetection := @helper_density_detect

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

import Kinsey.TopologyOfSurfaces.Chapter11.SectorTurn
import Kinsey.TopologyOfSurfaces.Chapter11.IndexTheorem
import Kinsey.TopologyOfSurfaces.Chapter11.TurnDegree

/-! The change of angle across one sector, and its sum when the sectors are bounded by
straight rays. Curved boundary lines are treated in `CurvedIndex.lean`. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
namespace Phase
open Set Filter
open scoped Topology Real
noncomputable section

/-- A neighborhood of `x` in which a continuous field has no zero other than `x`. -/
def Clear (v : ℂ → ℂ) (x : ℂ) (N : Set ℂ) : Prop :=
  IsOpen N ∧ x ∈ N ∧ ContinuousOn v N ∧ ∀ z ∈ N, z ≠ x → v z ≠ 0

/-- Across a sector the field turns by the angle of the sector plus `0`, `π` or `-π`. The
change is read along the arc of any circle around `x` inside the neighborhood. -/
theorem sector_rule {s : Sector} {v : ℂ → ℂ} {x : ℂ} {α β r : ℝ} {N : Set ℂ} (hab : α < β)
    (hβ : β < α+2*π) (hN : Clear v x N) (h : SectorAt s v x α β N) (hr : 0 < r)
    (ball : Metric.closedBall x r ⊆ N) {l : ℝ → ℂ} (cl : ContinuousOn l (Icc α β))
    (hl : ∀ φ ∈ Icc α β, Complex.exp (l φ) = v (x+r*Complex.exp (φ*Complex.I))) :
    (l β).im - (l α).im = β - α + excess s := by
  obtain ⟨oN,-,cv,nv⟩ := hN
  obtain ⟨e,e0,eα,eβ,al|al⟩ := h
  · exact sector_turn hab hβ hr ball oN cv nv e e0 eα eβ al cl hl
  · have k := sector_turn (s := s) (v := fun z => -v z) hab hβ hr ball oN cv.neg
      (fun z hz n => neg_ne_zero.mpr (nv z hz n)) e e0 eα eβ
      (fun p hp => along_reverse (al p hp)) (l := fun φ => l φ+π*Complex.I)
      (cl.add continuousOn_const) fun φ hφ => by
        rw [Complex.exp_add,Complex.exp_pi_mul_I,hl φ hφ]; ring
    simpa using k

end
end Phase

open Phase Set Filter
open scoped Topology Real
noncomputable section
section Rules
variable {v : ℂ → ℂ} {x : ℂ} {α β r : ℝ} {N : Set ℂ} (hab : α < β) (hβ : β < α+2*π)
  (hN : Clear v x N) (hr : 0 < r) (ball : Metric.closedBall x r ⊆ N) {l : ℝ → ℂ}
  (cl : ContinuousOn l (Icc α β))
  (hl : ∀ φ ∈ Icc α β, Complex.exp (l φ) = v (x+r*Complex.exp (φ*Complex.I)))
include hab hβ hN hr ball cl hl

theorem exercise_11_12_2 (h : SectorAt .radial v x α β N) :
    (l β).im - (l α).im = β - α := by
  simpa [excess] using sector_rule hab hβ hN h hr ball cl hl

theorem exercise_11_12_3 (h : SectorAt .returning v x α β N) :
    (l β).im - (l α).im = β - α + π := sector_rule hab hβ hN h hr ball cl hl

theorem exercise_11_12_4 (h : SectorAt .crossing v x α β N) :
    (l β).im - (l α).im = β - α - π := sector_rule hab hβ hN h hr ball cl hl

end Rules
abbrev ParabolicSectorAngle := @exercise_11_12_2
abbrev EllipticSectorAngle := @exercise_11_12_3
abbrev HyperbolicSectorAngle := @exercise_11_12_4

/-- A lifted angle around a closed curve changes by a whole number of turns. -/
lemma full_turn {g : ℂ → ℂ} {L : ℝ → ℂ} (cL : Continuous L)
    (hL : ∀ φ : ℝ, Complex.exp (L φ) = g (Complex.exp (φ*Complex.I))) {α β : ℝ}
    (close : β = α+2*π) : ∃ k : ℤ, Turns (fun t => g (loop t)) k ∧
      ((L β).im-(L α).im)/(2*π) = k := by
  have turn (φ : ℝ) : Complex.exp ((φ+2*π : ℝ)*Complex.I) = Complex.exp (φ*Complex.I) := by
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have shift (φ : ℝ) : Complex.exp (L (φ+2*π)) = Complex.exp (L φ) := by
    rw [hL,hL,turn]
  have const (φ : ℝ) : L (φ+2*π)-L φ = L (2*π)-L 0 := by
    have e : (fun φ => L (φ+2*π)) = fun φ => L φ+(L (2*π)-L 0) := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
      · funext φ
        apply Subtype.ext
        change Complex.exp (L (φ+2*π)) = Complex.exp (L φ+(L (2*π)-L 0))
        have z := shift 0
        rw [zero_add] at z
        rw [shift,Complex.exp_add,Complex.exp_sub,z,div_self (Complex.exp_ne_zero _),mul_one]
      · simp
    rw [congrFun e φ]; ring
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (shift 0)
  rw [zero_add] at hk
  have lp (t : unitInterval) : loop t = Complex.exp ((2*π*t.val : ℝ)*Complex.I) := by
    unfold loop period; push_cast; ring_nf
  refine ⟨k,⟨by simp only [figure_11_6.1],⟨fun t => L (2*π*t.val),by fun_prop⟩,
    fun t => ?_,?_⟩,?_⟩
  · change Complex.exp (L (2*π*t.val)) = _
    rw [hL,← lp]
  · change L (2*π*(1:ℝ))-L (2*π*(0:ℝ)) = _
    rw [mul_one,mul_zero,hk]; unfold period; ring
  · rw [div_eq_iff Real.two_pi_pos.ne']
    have e := congrArg Complex.im (const α)
    rw [← close,hk] at e
    simp at e
    linarith

/-- Finitely many rays cut a neighborhood of `x` into `n` sectors of the kinds `s`. -/
def StraightSectors (v : ℂ → ℂ) (x : ℂ) (n : ℕ) (s : ℕ → Sector) : Prop :=
  ∃ (θ : ℕ → ℝ) (N : ℕ → Set ℂ), θ n = θ 0 + 2*π ∧
    ∀ i < n, θ i < θ (i+1) ∧ θ (i+1) < θ i + 2*π ∧ Clear v x (N i) ∧
      SectorAt (s i) v x (θ i) (θ (i+1)) (N i)

def kinds (n : ℕ) (s : ℕ → Sector) (k : Sector) : ℕ :=
  ((Finset.range n).filter fun i => s i = k).card

theorem straight_sectors_index {v : ℂ → ℂ} {x : ℂ} {n : ℕ} {s : ℕ → Sector} (h : StraightSectors v x n s) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∃ k : ℤ, Turns (fun t => v (x+r*loop t)) k ∧
      (k : ℝ) = 1 + ((kinds n s .returning : ℝ) - kinds n s .crossing)/2 := by
  obtain ⟨θ,N,close,h⟩ := h
  have pp := Real.pi_pos
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|p
    · linarith
    · exact p
  have small : (⋂ i ∈ Finset.range n, N i) ∈ 𝓝 x :=
    (biInter_finset_mem _).mpr fun i hi =>
      (h i (Finset.mem_range.mp hi)).2.2.1.1.mem_nhds (h i (Finset.mem_range.mp hi)).2.2.1.2.1
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp small
  refine ⟨R,hR,fun r hr rR => ?_⟩
  have ball (i) (hi : i < n) : Metric.closedBall x r ⊆ N i :=
    (Metric.closedBall_subset_closedBall rR).trans
      (sub.trans (biInter_subset_of_mem (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))))
  have on (φ : ℝ) : x+r*Complex.exp (φ*Complex.I) ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall,dist_eq_norm,polar_norm x hr.le]
  have off (φ : ℝ) : x+r*Complex.exp (φ*Complex.I) ≠ x := fun e => by
    have := polar_norm x hr.le φ
    rw [e,sub_self,norm_zero] at this
    exact hr.ne this
  obtain ⟨-,-,⟨-,-,c0,n0⟩,-⟩ := h 0 hn
  have cf : Continuous fun φ : ℝ => v (x+r*Complex.exp (φ*Complex.I)) :=
    c0.comp_continuous (by fun_prop) fun φ => ball 0 hn (on φ)
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0:ℝ) _ cf fun φ => n0 _ (ball 0 hn (on φ)) (off φ)
  have sum := exercise_11_12_5_sum n θ (fun i => (L (θ i)).im) s close fun i hi => by
    obtain ⟨a,b,c,d⟩ := h i hi
    exact sector_rule a b c d hr (ball i hi) L.continuous.continuousOn fun φ _ => hL φ
  obtain ⟨k,tk,ek⟩ := full_turn (g := fun z => v (x+r*z)) L.continuous hL close
  exact ⟨k,tk,by rw [← ek,kinds,kinds]; exact sum⟩

section Index
open Chapter02 Counting TurnDegree Octahedra Chapter10

/-- The plane of chapter 11 in complex notation. -/
def asC (z : Space 0) : ℂ := ⟨z 0,z 1⟩
def asR (w : ℂ) : Space 0 := WithLp.toLp 2 ![w.re,w.im]

lemma asC_cont : Continuous asC := by
  have : asC = fun z : Space 0 => (z 0 : ℂ)+(z 1 : ℂ)*Complex.I := by
    funext z
    apply Complex.ext <;> simp [asC]
  rw [this]
  fun_prop
lemma asR_asC (z : Space 0) : asR (asC z) = z := by
  ext i; fin_cases i <;> rfl
lemma asC_zero {z : Space 0} (h : asC z = 0) : z = 0 := by
  rw [← asR_asC z,h]
  ext i; fin_cases i <;> rfl
lemma asC_norm (z : Space 0) : ‖asC z‖ = ‖z‖ := by
  rw [Complex.norm_def,Complex.normSq_apply,EuclideanSpace.norm_eq]
  congr 1
  refine Eq.trans ?_ (Fin.sum_univ_two _).symm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq,sq]
  rfl

/-- The degree of a planar field along the circle is its number of turns. -/
theorem spin_turns {u : Rim 0 → Space 0} (hu : Continuous u) (u0 : ∀ x, u x ≠ 0) {k : ℤ}
    (hk : Turns (fun t => asC (u (TurnDegree.around t))) k) : spin u = k := by
  let v : C(Rim 0,ℂ) := ⟨fun x => asC (u x),asC_cont.comp hu⟩
  have hv : ∀ x, v x ≠ 0 := fun x e => u0 x (asC_zero e)
  have d := p230_l31 (octahedron 1) (topCount 0).symm v hv hk
  have same : haircut v hv = Direction ⟨u,hu⟩ u0 := by
    ext x i
    have n : ‖v x‖ = ‖u x‖ := asC_norm _
    change (WithLp.toLp 2 ![(v x/(‖v x‖ : ℂ)).re,(v x/(‖v x‖ : ℂ)).im] : Space 0) i = ‖u x‖⁻¹ * u x i
    rw [n]
    fin_cases i
    · change (v x/(‖u x‖ : ℂ)).re = _
      rw [Complex.div_ofReal_re,div_eq_inv_mul]; rfl
    · change (v x/(‖u x‖ : ℂ)).im = _
      rw [Complex.div_ofReal_im,div_eq_inv_mul]; rfl
  rw [same] at d
  exact (spin_eq hu u0).trans d

end Index
end
end Kinsey.TopologyOfSurfaces.Chapter11

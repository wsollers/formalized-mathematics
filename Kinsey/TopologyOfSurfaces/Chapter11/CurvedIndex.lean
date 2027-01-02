import Kinsey.TopologyOfSurfaces.Chapter11.SectorIndex
import Kinsey.TopologyOfSurfaces.Chapter11.CurvedSectors

/-! Theorem 11.9: the numbers of elliptic and hyperbolic sectors determine the index. The
lines that bound the sectors may be curved. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Phase Set Filter Topology
open scoped Real
noncomputable section

/-- The lines drawn in Fig. 11.12, placed between the rays in the directions `α` and `β`,
are carried by `H` to flow lines of `v`, with all directions kept or all reversed. -/
def SectorDrawing (s : Sector) (v H : ℂ → ℂ) (α β : ℝ) : Prop :=
  ∃ e : Quadrant ≃ₜ ↥(wedge 0 α β ∩ univ), (e Phase.corner).val = 0 ∧
    (∀ p, p.val.im = 0 ↔ (e p).val ∈ Phase.ray 0 α) ∧
    (∀ p, p.val.re = 0 ↔ (e p).val ∈ Phase.ray 0 β) ∧
    ((∀ p ≠ Phase.corner, Along v fun t => H (e (drift s t p)).val) ∨
      ∀ p ≠ Phase.corner, Along v fun t => H (e (drift s (-t) p)).val)

/-- Finitely many flow lines ending at `x` cut a neighborhood of `x` into `n` sectors, which
have the kinds `s` in counterclockwise order: a homeomorphism `H` of the plane onto the
neighborhood takes `0` to `x`, rays to the boundary lines, and the drawn lines of each
sector to flow lines. The field is continuous there and vanishes at most at `x`. -/
def Sectored (v : ℂ → ℂ) (x : ℂ) (n : ℕ) (s : ℕ → Sector) : Prop :=
  ∃ (H : ℂ → ℂ) (θ : ℕ → ℝ), IsOpenEmbedding H ∧ H 0 = x ∧
    Turns (fun t => H (loop t)-H 0) 1 ∧ ContinuousOn v (range H) ∧ (∀ z ≠ 0, v (H z) ≠ 0) ∧
    θ n = θ 0+2*π ∧ ∀ i < n, θ i < θ (i+1) ∧ θ (i+1) < θ i+2*π ∧
      SectorDrawing (s i) v H (θ i) (θ (i+1))

lemma Sectored.turns {v : ℂ → ℂ} {x : ℂ} {n : ℕ} {s : ℕ → Sector} (h : Sectored v x n s) :
    ∃ (H : ℂ → ℂ) (k : ℤ), IsOpenEmbedding H ∧ H 0 = x ∧ Turns (fun t => H (loop t)-H 0) 1 ∧
      ContinuousOn v (range H) ∧ (∀ z ≠ 0, v (H z) ≠ 0) ∧ Turns (fun t => v (H (loop t))) k ∧
      (k : ℝ) = 1+((kinds n s .returning : ℝ)-kinds n s .crossing)/2 := by
  obtain ⟨H,θ,oH,H0,one,cv,nv,close,h⟩ := h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|p
    · linarith [Real.pi_pos]
    · exact p
  have cv' (z : ℂ) : ContinuousAt v (H z) :=
    cv.continuousAt (oH.isOpen_range.mem_nhds (mem_range_self z))
  obtain ⟨κ,b⟩ := bearing_exists oH.continuous oH.injective one
  have cf : Continuous fun φ : ℝ => v (H (Complex.exp (φ*Complex.I))) :=
    cv.comp_continuous (oH.continuous.comp (by fun_prop)) fun φ => mem_range_self _
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0:ℝ) _ cf fun φ => nv _ (Complex.exp_ne_zero _)
  have each (i) (hi : i < n) : ∃ μ ν, Phase.Edge κ (θ i) μ ∧ Phase.Edge κ (θ (i+1)) ν ∧
      (L (θ (i+1))).im-(L (θ i)).im = θ (i+1)-θ i+excess (s i)+ν-μ := by
    obtain ⟨hab,hβ,e,e0,eα,eβ,al|al⟩ := h i hi
    · exact curved_sector b oH.continuous oH.injective hab hβ e e0 eα eβ (fun z _ => cv' z) nv al
        L.continuous.continuousOn fun φ _ => hL φ
    · obtain ⟨μ,ν,a,c,k⟩ := curved_sector (s := s i) (v := fun z => -v z) b oH.continuous
        oH.injective hab hβ e e0 eα eβ (fun z _ => (cv' z).neg)
        (fun z hz => neg_ne_zero.mpr (nv z hz)) (fun p hp => along_reverse (al p hp))
        (l := fun φ => L φ+π*Complex.I) (Continuous.continuousOn (by fun_prop)) fun φ _ => by
          rw [Complex.exp_add,Complex.exp_pi_mul_I,hL φ]; ring
      exact ⟨μ,ν,a,c,by simpa using k⟩
  have limit (i : ℕ) : ∃ μ, i ≤ n → Phase.Edge κ (θ i) μ := by
    rcases lt_trichotomy i n with a|rfl|a
    · obtain ⟨μ,-,hμ,-⟩ := each i a
      exact ⟨μ,fun _ => hμ⟩
    · obtain ⟨-,ν,-,hν,-⟩ := each (i-1) (by omega)
      rw [Nat.sub_add_cancel hn] at hν
      exact ⟨ν,fun _ => hν⟩
    · exact ⟨0,fun c => absurd c (by omega)⟩
  choose μ hμ using limit
  have around : μ n = μ 0 := by
    have k := hμ n le_rfl
    unfold Phase.Edge at k
    rw [close] at k
    push_cast at k
    rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one] at k
    exact edge_unique k (hμ 0 (Nat.zero_le _))
  have sum := exercise_11_12_5_sum n θ (fun i => (L (θ i)).im-μ i) s close fun i hi => by
    obtain ⟨a,c,ha,hc,k⟩ := each i hi
    rw [edge_unique ha (hμ i hi.le),edge_unique hc (hμ (i+1) hi)] at k
    linarith
  simp only [around,sub_sub_sub_cancel_right] at sum
  obtain ⟨k,tk,ek⟩ := full_turn (g := fun z => v (H z)) L.continuous hL close
  exact ⟨H,k,oH,H0,one,cv,nv,tk,by rw [← ek,kinds,kinds]; exact sum⟩

section Index
open Chapter02 Counting TurnDegree Octahedra Chapter10

lemma asC_asR (w : ℂ) : asC (asR w) = w := rfl
lemma asR_cont : Continuous asR := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
lemma asC_around (t : unitInterval) : asC (TurnDegree.around t).val = loop t := rfl

/-- If finitely many sectors of the three types surround the isolated critical point `x`,
and `e` of them are elliptic and `h` hyperbolic, the index at `x` is `1+(e-h)/2`. It is
read on any disc around `x`, with the boundary oriented counterclockwise. -/
theorem theorem_11_9 {v : Space 0 → Space 0} {x : Space 0} {n : ℕ} {s : ℕ → Sector}
    -- finitely many sectors of the three types: added because of Errata Kinsey-061.
    (sectors : Sectored (fun z => asC (v (asR z))) (asC x) n s)
    {D : Set (Space 0)} (hD : IndexDisc v x D) (d : Counting.Ball 0 ≃ₜ D)
    (u : Rim 0 ≃ₜ Rim 0) (positive : Chapter11.orientation d u = 1) :
    (rimWinding v d u : ℝ) =
      1+((kinds n s .returning : ℝ)-kinds n s .crossing)/2 := by
  obtain ⟨H,k,oH,H0,one,cv,nv,tk,ek⟩ := sectors.turns
  let g : Counting.Ball 0 → Space 0 := fun y => asR (H (asC y.val))
  have cg : Continuous g := asR_cont.comp (oH.continuous.comp (asC_cont.comp continuous_subtype_val))
  have invC : Function.Injective asC := Function.LeftInverse.injective (g := asR) asR_asC
  have invR : Function.Injective asR := Function.LeftInverse.injective (g := asC) asC_asR
  have ig : Function.Injective g := fun a b h =>
    Subtype.ext (invC (oH.injective (invR h)))
  let e : Counting.Ball 0 ≃ₜ range g := (cg.isClosedEmbedding ig).isEmbedding.toHomeomorph
  have hx (y : Counting.Ball 0) : g y = x ↔ asC y.val = 0 := by
    constructor
    · intro h
      have := congrArg asC h
      exact oH.injective (this.trans H0.symm)
    · intro h
      change asR (H (asC y.val)) = x
      rw [h,H0,asR_asC]
  have hE : IndexDisc v x (range g) := by
    refine ⟨?_,?_,?_⟩
    · have c : ContinuousOn (fun z : Space 0 => asR (asC (v (asR (asC z))))) (range g) :=
        asR_cont.comp_continuousOn (cv.comp asC_cont.continuousOn (by
          rintro _ ⟨y,rfl⟩; exact ⟨asC y.val,rfl⟩))
      simpa only [asR_asC] using c
    · have o : asC ⁻¹' (H '' Metric.ball 0 1) ∈ 𝓝 x := by
        refine asC_cont.continuousAt ((oH.isOpenMap _ Metric.isOpen_ball).mem_nhds ?_)
        exact ⟨0,Metric.mem_ball_self one_pos,H0⟩
      refine mem_of_superset o ?_
      rintro z ⟨w,hw,h⟩
      refine ⟨⟨asR w,?_⟩,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right,← asC_norm,asC_asR]
        exact (mem_ball_zero_iff.mp hw).le
      · change asR (H w) = z
        rw [h,asR_asC]
    · rintro _ ⟨y,rfl⟩
      rw [hx]
      constructor
      · intro h
        by_contra n
        exact nv _ n (by change asC (v (g y)) = 0; rw [h]; rfl)
      · intro h
        rw [(hx y).mpr h]
        exact (hD.2.2 x (mem_of_mem_nhds hD.2.1)).mpr rfl
  have o : Chapter11.orientation e (Homeomorph.refl _) = 1 := by
    have c0 : asC (clip (0 : Space 0)).val = 0 := by
      simp only [clip,smul_zero]; rfl
    refine spin_turns (k := 1) (u := fun y : Rim 0 => g (includeSkin y)-g (clip 0)) ?_ ?_ ?_
    · exact (cg.comp skin_cont).sub continuous_const
    · intro y h
      have h : y.val = (clip (0 : Space 0)).val := congrArg Subtype.val (ig (sub_eq_zero.mp h))
      have n := asC_norm y.val
      rw [h,c0,norm_zero,← h] at n
      have := mem_sphere_zero_iff_norm.mp y.2
      rw [← n] at this
      exact zero_ne_one this
    · convert one using 2 with t
      change asC (asR (H (loop t))-asR (H (asC (clip (0 : Space 0)).val))) = _
      rw [c0]; rfl
  rw [p234_l12 hD hE d u e (Homeomorph.refl _) (positive.trans o.symm),← ek]
  have : rimWinding v e (Homeomorph.refl _) = k := by
    refine spin_turns (u := fun y : Rim 0 => v (g (includeSkin y))) ?_ ?_ tk
    · exact hE.1.comp_continuous (cg.comp skin_cont) fun y => mem_range_self _
    · intro y h
      have h := (hx _).mp ((hE.2.2 _ (mem_range_self _)).mp h)
      have n := asC_norm y.val
      rw [show asC y.val = 0 from h,norm_zero,mem_sphere_zero_iff_norm.mp y.2] at n
      exact zero_ne_one n
  exact_mod_cast this
abbrev SectorIndexFormula := @theorem_11_9

/-- The exercise asks for Theorem 11.9 with a finite number of sectors of the three types. -/
theorem exercise_11_12_5 {v : Space 0 → Space 0} {x : Space 0} {n : ℕ} {s : ℕ → Sector}
    (sectors : Sectored (fun z => asC (v (asR z))) (asC x) n s)
    {D : Set (Space 0)} (hD : IndexDisc v x D) (d : Counting.Ball 0 ≃ₜ D)
    (u : Rim 0 ≃ₜ Rim 0) (positive : Chapter11.orientation d u = 1) :
    (rimWinding v d u : ℝ) =
      1+((kinds n s .returning : ℝ)-kinds n s .crossing)/2 :=
  theorem_11_9 sectors hD d u positive
abbrev FiniteSectorIndexTheorem := @exercise_11_12_5

end Index
end
end Kinsey.TopologyOfSurfaces.Chapter11

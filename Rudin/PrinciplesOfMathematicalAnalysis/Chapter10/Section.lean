import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function
open scoped Manifold ContDiff
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {E : Set (R n)}
local notation "vec" i:max => (Pi.single i (1 : ℝ))

theorem helper_smooth_selection (o : IsOpen E) (v : Convex ℝ E)
    (P : (R n) →L[ℝ] (R n)) :
    ∃ (U : Set (R n)) (g : (R n) → R n), IsOpen U ∧
      (∀ x, x ∈ U ↔ ∃ y, P y = 0 ∧ x + y ∈ E) ∧
      ContDiffOn ℝ 1 g U ∧ MapsTo g U E ∧ ∀ x ∈ U, P (g x) = P x := by
  classical
  let U := {x | ∃ y, P y = 0 ∧ x + y ∈ E}
  have u : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,h,a⟩
    filter_upwards [(continuousAt_id.add continuousAt_const : ContinuousAt
      (fun z => z + y) x) (o.mem_nhds a)] with z hz
    exact ⟨y,h,hz⟩
  let O : TopologicalSpace.Opens (R n) := ⟨U,u⟩
  let t : O → Set (R n) := fun x => {y | P y = 0 ∧ x.val + y ∈ E}
  have c (x : O) : Convex ℝ (t x) := by
    rintro y ⟨j,h⟩ z ⟨k,b⟩ a d ha hd e
    refine ⟨by simp [j,k],?_⟩
    have r := v h b ha hd e
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul] at r
    exact r
  have l (x : O) : ∃ y : R n, ∀ᶠ z in 𝓝 x, y ∈ t z := by
    obtain ⟨y,h,a⟩ := (show x.val ∈ U from x.property)
    refine ⟨y,?_⟩
    have b : Continuous (fun z : O => z.val + y) := continuous_subtype_val.add continuous_const
    filter_upwards [b.continuousAt (o.mem_nhds a)] with z hz
    exact ⟨h,hz⟩
  letI : LocallyCompactSpace O := u.locallyCompactSpace
  obtain ⟨g,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := 1) 𝓘(ℝ, R n) c l
  let f : (R n) → R n := fun x => if b : x ∈ U then g ⟨x,b⟩ else 0
  have e (x : O) : f x = g x := dif_pos x.property
  refine ⟨U,fun x => x + f x,u,fun _ => Iff.rfl,contDiffOn_id.add ?_,?_,?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt]
    apply (contMDiffAt_subtype_iff (U := O) (x := ⟨x,hx⟩)).mp
    rw [show (fun x : O => f x) = g from funext e]
    exact g.contMDiff _
  · intro x hx
    change x + f x ∈ E
    rw [show f x = g ⟨x,hx⟩ from e ⟨x,hx⟩]
    exact (h ⟨x,hx⟩).2
  intro x hx
  rw [map_add,e ⟨x,hx⟩,(h ⟨x,hx⟩).1,add_zero]
noncomputable abbrev SmoothLiftOfConvexProjection := @helper_smooth_selection

theorem theorem_10_38_section (o : IsOpen E) (v : Convex ℝ E) (p : Fin n) :
    ∃ g : (R n) → R n, ContDiffOn ℝ 1 g E ∧ MapsTo g E E ∧
      (∀ x ∈ E, ∀ i < p, g x i = x i) ∧ ∀ x ∈ E, ∀ j ≥ p, fderiv ℝ g x (vec j) = 0 := by
  let P : (R n) →L[ℝ] (R n) :=
    ContinuousLinearMap.pi fun i => if i < p then ContinuousLinearMap.proj i else 0
  have q (x : R n) (i : Fin n) : P x i = if i < p then x i else 0 := by
    unfold P
    by_cases a : i < p <;> simp [a]
  have j (x : R n) : P (P x) = P x := by funext i; by_cases a : i < p <;> simp [q,a]
  obtain ⟨U,g,u,m,c,h,b⟩ := helper_smooth_selection o v P
  have t : MapsTo P E U := by
    intro x hx
    exact (m _).mpr ⟨x - P x,by rw [map_sub,j,sub_self],by simpa using hx⟩
  refine ⟨g ∘ P,c.comp P.contDiff.contDiffOn t,h.comp t,?_,?_⟩
  · intro x hx i l
    have a := congrFun (b _ (t hx)) i
    simpa [q,l] using a
  intro x hx i l
  have r : P (vec i) = 0 := by
    funext k
    rw [q]
    split
    next a => simp [Pi.single_apply,ne_of_lt (lt_of_lt_of_le a l)]
    rfl
  rw [fderiv_comp x ((c.contDiffAt (u.mem_nhds (t hx))).differentiableAt one_ne_zero)
    P.differentiableAt,P.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,r,map_zero]
noncomputable abbrev SmoothBaseSection := @theorem_10_38_section

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

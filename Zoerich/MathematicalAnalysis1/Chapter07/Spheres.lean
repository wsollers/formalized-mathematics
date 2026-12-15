import Zoerich.MathematicalAnalysis1.Chapter07.Global

namespace Zoerich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Metric
variable {m k : ℕ} {r : ℝ}

-- 445:9-24 example CompactOriginSphere | For nonnegative radius, the sum-of-squares level is compact; each absolute coordinate is at most the radius.
theorem example_7_2_12 (m : ℕ) (hr : 0 ≤ r) :
    sphere (0 : Point m) r = {x : Point m | ∑ i, (x i)^2 = r^2} ∧
    Continuous (fun x : Point m => ∑ i, (x i)^2) ∧
    IsCompact (sphere (0 : Point m) r) ∧
    ∀ x ∈ sphere (0 : Point m) r, ∀ i, |x i| ≤ r := by
  refine ⟨Set.ext (sphereEquation hr),?_,
    proposition_7_1_5.mpr ⟨isClosed_sphere,isBounded_sphere⟩,fun x hx i => ?_⟩
  · simp_rw [← EuclideanSpace.real_norm_sq_eq]
    fun_prop
  · simpa using (PiLp.dist_apply_le x 0 i).trans_eq (mem_sphere.mp hx)

-- 445:25-37 definition SignedQuadratic | Square the first k coordinates with a plus sign and the remaining ones with a minus sign.
def p445_l25 (k : ℕ) (x : Point m) := ∑ i : Fin m, if i.val < k then (x i)^2 else -(x i)^2

-- 445:37-39 claim SignedExtrema | The quadratic form is continuous everywhere, its restriction is continuous and attains a maximum and minimum on every nonempty sphere.
theorem p445_l37 (m k : ℕ) [NeZero m] (hr : 0 ≤ r) :
    Continuous (p445_l25 (m := m) k) ∧
    ContinuousOn (p445_l25 k) (sphere (0 : Point m) r) ∧
    (∃ x ∈ sphere (0 : Point m) r, IsMinOn (p445_l25 k) (sphere 0 r) x) ∧
    (∃ x ∈ sphere (0 : Point m) r, IsMaxOn (p445_l25 k) (sphere 0 r) x) := by
  have c : Continuous (p445_l25 (m := m) k) := by
    unfold p445_l25
    apply continuous_finsetSum
    intro i _
    by_cases h : i.val < k <;> simp only [h,if_true,if_false] <;> fun_prop
  exact ⟨c,c.continuousOn, global_7_2_c_corrected (example_7_2_12 m hr).2.2.1
    (NormedSpace.sphere_nonempty.mpr hr) c.continuousOn⟩

lemma signedAxis (i : Fin m) (k : ℕ) (t : ℝ) :
    p445_l25 k (EuclideanSpace.single i t) = if i.val < k then t^2 else -t^2 := by
  unfold p445_l25
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [PiLp.single_apply,h]
  · simp

-- 445:39-40 counterexample WrongRadiusWitness | At radius two neither unit coordinate vector in the plane belongs to the level set, despite giving the two indicated values.
theorem p445_l39_obstruction :
    let x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let y := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    p445_l25 1 x = 1 ∧ p445_l25 1 y = -1 ∧ x ∉ sphere 0 2 ∧ y ∉ sphere 0 2 := by
  norm_num [signedAxis,mem_sphere]

-- 445:39-40 correction ScaledAxisWitnesses | In a genuine split the radius-scaled first and last axes give r² and −r². In particular unit vectors work at radius one.
theorem p445_l39_corrected {j : ℕ} (hr : 0 ≤ r) (hk : 0 < k) (hj : k ≤ j) :
    let x := EuclideanSpace.single (0 : Fin (j+1)) r
    let y := EuclideanSpace.single (Fin.last j) r
    x ∈ sphere 0 r ∧ y ∈ sphere 0 r ∧ p445_l25 k x = r^2 ∧ p445_l25 k y = -r^2 := by
  simp [signedAxis,mem_sphere,hr,abs_of_nonneg hr,hk,not_lt.mpr hj]

-- 445:40-41 claim HigherSpherePaths | In ambient dimension at least two the sphere of any nonnegative radius is path connected.
theorem p445_l40 (hm : 1 < m) (hr : 0 ≤ r) :
    definition_7_2_9 (sphere (0 : Point m) r) := by
  have dim : 1 < Module.finrank ℝ (Point m) := by simpa [Point,p429_l27] using hm
  exact ((p443_l40 _).mp (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank dim) 0 hr)).2

-- 445:40-43 example SignedQuadraticZero | The two signed values bracket zero on a connected sphere whenever both coordinate groups occur.
theorem example_7_2_12_zero (hr : 0 ≤ r) (hk : 0 < k) (hm : k < m) :
    ∃ x ∈ sphere (0 : Point m) r, p445_l25 k x = 0 := by
  cases m with
  | zero => omega
  | succ j =>
    obtain ⟨x,y,u,v⟩ := p445_l39_corrected (j := j) hr hk (by omega)
    change (0 : ℝ) ∈ p445_l25 k '' sphere (0 : Point (j+1)) r
    refine global_7_2_d (p445_l40 (show 1 < j+1 by omega) hr) (p445_l37 (j+1) k hr).2.1 y x ?_
    rw [v,u]
    exact mem_uIcc_of_le (neg_nonpos.mpr (sq_nonneg r)) (sq_nonneg r)

-- 445:46-66 claim EscapeCrossing | A continuous path from inside to outside meets the sphere, by the intermediate value theorem for squared radius.
theorem p445_l46 {α β : ℝ} (h : α ≤ β) (γ : ℝ → Point m)
    (c : ContinuousOn γ (Icc α β)) (hr : 0 < r)
    (i : ∑ j, (γ α j)^2 < r^2) (o : r^2 < ∑ j, (γ β j)^2) :
    ∃ t ∈ Icc α β, γ t ∈ sphere 0 r := by
  have A := (example_7_2_12 m hr.le).2.1.comp_continuousOn c
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc h A (show r^2 ∈ Icc _ _ from ⟨i.le,o.le⟩)
  exact ⟨t,ht,(sphereEquation hr.le _).mpr e⟩

-- 445:44-66 example SphereSeparates | In positive dimension the complement of a positive-radius sphere is open but not pairwise path connected and hence not a domain.
theorem example_7_2_13 (m : ℕ) [NeZero m] (hr : 0 < r) :
    let S := (sphere (0 : Point m) r)ᶜ
    IsOpen S ∧ ¬ definition_7_2_9 S ∧ ¬ definition_7_2_10 S := by
  have h : ¬ definition_7_2_9 (sphere (0 : Point m) r)ᶜ := by
    intro d
    obtain ⟨x,hx⟩ := exists_norm_eq (Point m) (show 0 ≤ r+1 by linarith)
    obtain ⟨γ,c,a,b,s⟩ := p443_l41.mp (d 0 (by simp [hr.ne',hr.ne]) x
      (by simp [mem_sphere,hx]))
    have i : ∑ j, (γ 0 j)^2 < r^2 := by simpa [a] using (show 0 < r^2 by positivity)
    have o : r^2 < ∑ j, (γ 1 j)^2 := by
      rw [b,← EuclideanSpace.real_norm_sq_eq,hx]
      nlinarith
    obtain ⟨t,ht,e⟩ := p445_l46 zero_le_one γ c hr i o
    exact s ht e
  exact ⟨isClosed_sphere.isOpen_compl,h,fun d => h d.2⟩

abbrev CompactOriginSphere := @example_7_2_12
abbrev SignedQuadratic := @p445_l25
abbrev SignedExtrema := @p445_l37
abbrev WrongRadiusWitness := @p445_l39_obstruction
abbrev ScaledAxisWitnesses := @p445_l39_corrected
abbrev HigherSpherePaths := @p445_l40
abbrev SignedQuadraticZero := @example_7_2_12_zero
abbrev EscapeCrossing := @p445_l46
abbrev SphereSeparates := @example_7_2_13

end
end Zoerich.MathematicalAnalysis1.Chapter07

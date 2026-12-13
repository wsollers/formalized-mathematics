import Bruckner.ElementaryRealAnalysis.Chapter12.ChainExamples

/-! §12.5.1. Branching and missing paths. Restricting all three inputs
to each axis makes the distinction between a constant and a moving input
explicit, including the vertical arrow in Exercise 12.5.3. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 ChainExamples

private theorem slice₀ {f : Rn 3 → ℝ} {r s u d : ℝ} :
    HasLineDerivAt ℝ f d !₂[r, s, u] (Axis 0) ↔
      HasDerivAt (fun a => f !₂[a, s, u]) d r := by
  have he (h : ℝ) : (!₂[r, s, u] : Rn 3) + h • Axis 0 = !₂[r + h, s, u] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  rw [hasLineDerivAt_iff_tendsto_slope_zero, hasDerivAt_iff_tendsto_slope_zero]
  simp only [he]

private theorem slice₁ {f : Rn 3 → ℝ} {r s u d : ℝ} :
    HasLineDerivAt ℝ f d !₂[r, s, u] (Axis 1) ↔
      HasDerivAt (fun b => f !₂[r, b, u]) d s := by
  have he (h : ℝ) : (!₂[r, s, u] : Rn 3) + h • Axis 1 = !₂[r, s + h, u] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  rw [hasLineDerivAt_iff_tendsto_slope_zero, hasDerivAt_iff_tendsto_slope_zero]
  simp only [he]

private theorem slice₂ {f : Rn 3 → ℝ} {r s u d : ℝ} :
    HasLineDerivAt ℝ f d !₂[r, s, u] (Axis 2) ↔
      HasDerivAt (fun c => f !₂[r, s, c]) d u := by
  have he (h : ℝ) : (!₂[r, s, u] : Rn 3) + h • Axis 2 = !₂[r, s, u + h] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  rw [hasLineDerivAt_iff_tendsto_slope_zero, hasDerivAt_iff_tendsto_slope_zero]
  simp only [he]

theorem example_12_32 {x y F : Rn 2 → ℝ} {t : ℝ → ℝ} {r s u a b c d e : ℝ}
    (hxr : HasLineDerivAt ℝ x a !₂[r, s] (Axis 0))
    (hxs : HasLineDerivAt ℝ x b !₂[r, s] (Axis 1))
    (hys : HasLineDerivAt ℝ y c !₂[s, t u] (Axis 0))
    (hyt : HasLineDerivAt ℝ y d !₂[s, t u] (Axis 1))
    (htu : HasDerivAt t e u)
    (hF : DifferentiableAt ℝ F !₂[x !₂[r, s], y !₂[s, t u]]) :
    let z := fun q : Rn 3 => F !₂[x !₂[q 0, q 1], y !₂[q 1, t (q 2)]]
    let p : Rn 2 := !₂[x !₂[r, s], y !₂[s, t u]]
    HasLineDerivAt ℝ z (Partial F 0 p * a) !₂[r, s, u] (Axis 0) ∧
    HasLineDerivAt ℝ z (Partial F 0 p * b + Partial F 1 p * c) !₂[r, s, u] (Axis 1) ∧
    HasLineDerivAt ℝ z (Partial F 1 p * d * e) !₂[r, s, u] (Axis 2) := by
  intro z p
  refine ⟨slice₀.mpr ?_, slice₁.mpr ?_, slice₂.mpr ?_⟩
  · simpa only [mul_zero, add_zero] using!
      example_12_28 (sliceX.mp hxr) (hasDerivAt_const r (y !₂[s, t u])) hF
  · exact example_12_28 (sliceY.mp hxs) (sliceX.mp hys) hF
  · have hy := (sliceY.mp hyt).comp u htu
    simpa only [mul_zero, zero_add, mul_assoc] using!
      example_12_28 (hasDerivAt_const u (x !₂[r, s])) hy hF

abbrev ThreeInputsWithOneSharedAndOneNestedPath := @example_12_32

-- x = r+s, y = s+t, t = u², z = x+y. Compute both by paths and
-- directly on the simplified polynomial.
theorem exercise_12_5_1 (r s u : ℝ) :
    let z := fun q : Rn 3 => (q 0 + q 1) + (q 1 + q 2 ^ 2)
    z = (fun q => q 0 + 2 * q 1 + q 2 ^ 2) ∧
    HasLineDerivAt ℝ z 1 !₂[r, s, u] (Axis 0) ∧
    HasLineDerivAt ℝ z 2 !₂[r, s, u] (Axis 1) ∧
    HasLineDerivAt ℝ z (2 * u) !₂[r, s, u] (Axis 2) ∧
    HasDerivAt (fun a => a + 2 * s + u ^ 2) 1 r ∧
    HasDerivAt (fun b => r + 2 * b + u ^ 2) 2 s ∧
    HasDerivAt (fun c => r + 2 * s + c ^ 2) (2 * u) u := by
  intro z
  let A := fun p : Rn 2 => p 0 + p 1
  have hA (x y : ℝ) : DifferentiableAt ℝ A !₂[x, y] ∧
      HasLineDerivAt ℝ A 1 !₂[x, y] (Axis 0) ∧ HasLineDerivAt ℝ A 1 !₂[x, y] (Axis 1) := by
    have h (i : Fin 2) : DifferentiableAt ℝ (fun p : Rn 2 => p i) !₂[x, y] :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    exact ⟨(h 0).add (h 1), sliceX.mpr ((hasDerivAt_id' x).add_const y),
      sliceY.mpr ((hasDerivAt_id' y).const_add x)⟩
  obtain ⟨_, hr, hs⟩ := hA r s
  obtain ⟨_, hs', ht⟩ := hA s (u ^ 2)
  obtain ⟨hd, hx, hy⟩ := hA (A !₂[r, s]) (A !₂[s, u ^ 2])
  have h := example_12_32 (t := fun u : ℝ => u ^ 2) hr hs hs' ht (square u) hd
  dsimp only at h
  rw [p713_l18 hx, p713_l18 hy] at h
  simp only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h
  refine ⟨by funext q; dsimp only [z]; ring, h.1, h.2.1, h.2.2,
    ((hasDerivAt_id' r).add_const (2 * s)).add_const (u ^ 2), ?_,
    (square u).const_add (r + 2 * s)⟩
  simpa only [mul_one] using
    (((hasDerivAt_id' s).const_mul 2).const_add r).add_const (u ^ 2)

abbrev AdditiveBranchesAndSquarePathCheckedDirectly := exercise_12_5_1

-- Both s and t feed every one of x,y,z, so *each* choice of i has three paths.
theorem exercise_12_5_2 {x y z : Rn 2 → ℝ} {F : Rn 3 → ℝ} {p : Rn 2} {i : Fin 2}
    {a b c : ℝ} (hx : HasLineDerivAt ℝ x a p (Axis i))
    (hy : HasLineDerivAt ℝ y b p (Axis i)) (hz : HasLineDerivAt ℝ z c p (Axis i))
    (hF : DifferentiableAt ℝ F !₂[x p, y p, z p]) :
    let v : Rn 3 := !₂[x p, y p, z p]
    HasLineDerivAt ℝ (fun q => F !₂[x q, y q, z q])
      (Partial F 0 v * a + Partial F 1 v * b + Partial F 2 v * c) p (Axis i) := by
  intro v
  let γ := fun t : ℝ => p + t • Axis i
  have h : HasDerivAt (fun t => ![x (γ t), y (γ t), z (γ t)]) ![a, b, c] (0 : ℝ) := by
    refine hasDerivAt_pi.mpr fun j => ?_
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  let L := (CartesianCoordinateEquivalence 3).symm.toContinuousLinearMap
  have hc : HasDerivAt (fun t => (!₂[x (γ t), y (γ t), z (γ t)] : Rn 3)) !₂[a, b, c] 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h
  have hw := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [γ])
  rw [definition_12_24 hF, Fin.sum_univ_three] at hw
  exact hw

abbrev ThreeIntermediatePathsForEitherInput := @exercise_12_5_2

-- At the intermediate level s and t are independent slots. Down at
-- the source, s = S(t): x is now itself an *outer* function of two
-- moving arguments. Only this last conclusion needs its differential.
theorem exercise_12_5_3 {x F : Rn 2 → ℝ} {S : ℝ → ℝ} {t a b : ℝ}
    (hs : HasLineDerivAt ℝ x a !₂[S t, t] (Axis 0))
    (ht : HasLineDerivAt ℝ x b !₂[S t, t] (Axis 1))
    (hF : DifferentiableAt ℝ F !₂[x !₂[S t, t], t]) :
    let z := fun q : Rn 2 => F !₂[x q, q 1]
    let p : Rn 2 := !₂[x !₂[S t, t], t]
    HasLineDerivAt ℝ z (Partial F 0 p * a) !₂[S t, t] (Axis 0) ∧
    HasLineDerivAt ℝ z (Partial F 0 p * b + Partial F 1 p) !₂[S t, t] (Axis 1) ∧
    ∀ d, HasDerivAt S d t → DifferentiableAt ℝ x !₂[S t, t] →
      HasDerivAt (fun u => z !₂[S u, u])
        (Partial F 1 p + Partial F 0 p * b + Partial F 0 p * a * d) t := by
  intro z p
  refine ⟨sliceX.mpr ?_, sliceY.mpr ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using!
      example_12_28 (sliceX.mp hs) (hasDerivAt_const (S t) t) hF
  · simpa only [mul_one] using! example_12_28 (sliceY.mp ht) (hasDerivAt_id' t) hF
  · intro d hS hx
    have hv := example_12_28 hS (hasDerivAt_id' t) hx
    rw [p713_l18 hs, p713_l18 ht, mul_one] at hv
    have hw := example_12_28 hv (hasDerivAt_id' t) hF
    rw [show Partial F 1 p + Partial F 0 p * b + Partial F 0 p * a * d =
        Partial F 0 p * (a * d + b) + Partial F 1 p * 1 by ring]
    exact hw

abbrev MovingParameterAddsThePathThroughS := @exercise_12_5_3

-- (u,v,w) → x, (u,v) → y, (x,y) → z. The last line exhibits the
-- missing w → y edge, not an extra zero-derivative assumption.
theorem exercise_12_5_4_a (F : Rn 2 → ℝ) (g : Rn 3 → ℝ) (h : Rn 2 → ℝ) (u v w : ℝ) :
    let Y := fun q : Rn 3 => h !₂[q 0, q 1]
    let z := fun q : Rn 3 => F !₂[g q, Y q]
    (∀ a, z !₂[a, v, w] = F !₂[g !₂[a, v, w], h !₂[a, v]]) ∧
    (∀ b, z !₂[u, b, w] = F !₂[g !₂[u, b, w], h !₂[u, b]]) ∧
    (∀ c, z !₂[u, v, c] = F !₂[g !₂[u, v, c], h !₂[u, v]]) ∧
    HasLineDerivAt ℝ Y 0 !₂[u, v, w] (Axis 2) := by
  intro Y z
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, slice₂.mpr (hasDerivAt_const w (h !₂[u, v]))⟩

abbrev RestrictionsOfTheThreeAndTwoInputSchema := exercise_12_5_4_a

theorem exercise_12_5_4_b {F : Rn 2 → ℝ} {g : Rn 3 → ℝ} {h : Rn 2 → ℝ}
    {u v w a b c d e : ℝ}
    (hgu : HasLineDerivAt ℝ g a !₂[u, v, w] (Axis 0))
    (hgv : HasLineDerivAt ℝ g b !₂[u, v, w] (Axis 1))
    (hgw : HasLineDerivAt ℝ g c !₂[u, v, w] (Axis 2))
    (hhu : HasLineDerivAt ℝ h d !₂[u, v] (Axis 0))
    (hhv : HasLineDerivAt ℝ h e !₂[u, v] (Axis 1))
    (hF : DifferentiableAt ℝ F !₂[g !₂[u, v, w], h !₂[u, v]]) :
    let z := fun q : Rn 3 => F !₂[g q, h !₂[q 0, q 1]]
    let p : Rn 2 := !₂[g !₂[u, v, w], h !₂[u, v]]
    HasLineDerivAt ℝ z (Partial F 0 p * a + Partial F 1 p * d) !₂[u, v, w] (Axis 0) ∧
    HasLineDerivAt ℝ z (Partial F 0 p * b + Partial F 1 p * e) !₂[u, v, w] (Axis 1) ∧
    HasLineDerivAt ℝ z (Partial F 0 p * c) !₂[u, v, w] (Axis 2) := by
  intro z p
  refine ⟨slice₀.mpr (example_12_28 (slice₀.mp hgu) (sliceX.mp hhu) hF),
    slice₁.mpr (example_12_28 (slice₁.mp hgv) (sliceY.mp hhv) hF), slice₂.mpr ?_⟩
  simpa only [mul_zero, add_zero] using!
    example_12_28 (slice₂.mp hgw) (hasDerivAt_const w (h !₂[u, v])) hF

abbrev TwoPathsForUAndVAndOneForW := @exercise_12_5_4_b

end Bruckner.ElementaryRealAnalysis.Chapter12

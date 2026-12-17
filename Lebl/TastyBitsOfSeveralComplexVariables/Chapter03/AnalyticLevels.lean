import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Filter Set Chapter02
open scoped Topology ContDiff
variable {n : ℕ}

private def omitCoord (j : Fin (n+1)) : RealSpace (n+1) →L[ℝ] RealSpace n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j.succAbove i)

private lemma omit_axis (j : Fin (n+1)) : omitCoord j (Pi.single j 1) = 0 := by
  funext i; simp [omitCoord,Pi.single_apply,j.succAbove_ne i]

private lemma level_graph {S : Set (RealSpace (n+1))} (h : AnalyticRegularLevel S) :
    AnalyticGraphHypersurface S := by
  intro p hp
  obtain ⟨r,_,V,hV,_,d,e⟩ := h p hp
  obtain ⟨nz,q⟩ := e p (mem_of_mem_nhds hV)
  have rp := q.mp hp
  have a := (d.contDiffAt hV).analyticAt
  let L := fderiv ℝ r p
  obtain ⟨j,hj⟩ : ∃ j, L (Pi.single j 1) ≠ 0 := by
    by_contra! z
    apply nz
    have id (x : RealSpace (n+1)) : (∑ i, x i • (Pi.single i 1 : RealSpace (n+1))) = x := by
      funext i; simp [Finset.sum_apply,Pi.single_apply]
    ext1 x
    change L x = 0
    conv_lhs => rw [← id x]
    simp [map_sum,z]
  let u := (L (Pi.single j 1))⁻¹ • (Pi.single j 1 : RealSpace (n+1))
  have lu : L u = 1 := by simp [u,hj]
  let P := omitCoord j
  have pu : P u = 0 := by simp [u,P,omit_axis]
  -- Use an identity-derivative chart, preserving all but the jth coordinate.
  let A (x : RealSpace (n+1)) := x + (r x - L (x-p)) • u
  have ap : A p = p := by simp [A,rp]
  have pa (x) : P (A x) = P x := by simp [A,pu]
  have la (x) : L (A x-p) = r x := by simp [A,map_sub,lu]; ring
  have aa : AnalyticAt ℝ A p :=
    analyticAt_id.add ((a.sub ((L.analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))).smul analyticAt_const)
  let J := ContinuousLinearEquiv.refl ℝ (RealSpace (n+1))
  have da : HasStrictFDerivAt A (J : RealSpace (n+1) →L[ℝ] RealSpace (n+1)) p := by
    have hr : HasStrictFDerivAt r L p := a.hasStrictFDerivAt
    have dl : HasStrictFDerivAt (fun x => L (x-p)) L p := by
      simpa only [map_sub] using (L.hasStrictFDerivAt (x := p)).sub_const (L p)
    simpa [A,J] using (hasStrictFDerivAt_id p (𝕜 := ℝ)).add ((hr.sub dl).smul_const u)
  let B := da.localInverse A J p
  have ab : AnalyticAt ℝ B p := by
    have z : AnalyticAt ℝ B (A p) :=
      (da.toOpenPartialHomeomorph A).analyticAt_symm' (i := J)
        da.mem_toOpenPartialHomeomorph_source aa da.hasFDerivAt.fderiv
    rwa [ap] at z
  let Q (y : RealSpace n) : RealSpace (n+1) := j.insertNth 0 y
  have aq : AnalyticAt ℝ Q (P p) := by
    apply analyticAt_pi_iff.mpr
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
    · simp [Q,analyticAt_const]
    · simpa [Q] using (ContinuousLinearMap.proj k : RealSpace n →L[ℝ] ℝ).analyticAt (P p)
  let T (y) := Q y - L (Q y-p) • u
  have lT (y) : L (T y-p) = 0 := by simp [T,map_sub,lu]; ring
  have pT (y) : P (T y) = y := by
    unfold T
    rw [map_sub,map_smul,pu,smul_zero,sub_zero]
    exact Fin.insertNth_comp_succAbove j 0 y
  have coord {x y : RealSpace (n+1)} (b : P x = P y) :
      x-y = (x j-y j) • (Pi.single j 1 : RealSpace (n+1)) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
    · simp
    · have t : x (j.succAbove k) = y (j.succAbove k) := congrFun b k
      simp [t,Pi.single_apply,j.succAbove_ne]
  have uniq {x y : RealSpace (n+1)} (b : P x = P y) (e : L (x-p) = L (y-p)) : x = y := by
    have s : L (x-y) = 0 := by simp only [map_sub] at e ⊢; linarith
    rw [coord b,map_smul,smul_eq_mul] at s
    exact sub_eq_zero.mp (by rw [coord b,(mul_eq_zero.mp s).resolve_right hj,zero_smul])
  have tp : T (P p) = p := uniq (pT _) (by simp [lT])
  have atp : AnalyticAt ℝ T (P p) :=
    aq.sub (((L.analyticAt _).comp (aq.sub analyticAt_const)).smul analyticAt_const)
  have bt : AnalyticAt ℝ B (T (P p)) := by rwa [tp]
  refine ⟨j,fun y => B (T y) j,
    ((ContinuousLinearMap.proj j : RealSpace (n+1) →L[ℝ] ℝ).analyticAt _).comp (bt.comp atp),?_⟩
  have inv : ∀ᶠ y in 𝓝 p, A (B y) = y := by simpa [B,ap] using da.eventually_right_inverse
  have t : Tendsto (T ∘ P) (𝓝 p) (𝓝 p) := by
    simpa [tp] using (atp.continuousAt.comp P.continuous.continuousAt).tendsto
  filter_upwards [hV,da.eventually_left_inverse,t.eventually inv] with x hx left right
  change A (B (T (P x))) = T (P x) at right
  change x ∈ S ↔ x j = B (T (P x)) j
  rw [(e x hx).2]
  constructor
  · intro z
    have ax : A x = T (P x) := uniq (by rw [pa,pT]) (by rw [la,lT,z])
    rw [← ax,show B (A x) = x from left]
  · intro z
    have b : P x = P (B (T (P x))) := by rw [← pa (B (T (P x))),right,pT]
    have ex := sub_eq_zero.mp (show x - B (T (P x)) = 0 by rw [coord b,z,sub_self,zero_smul])
    rw [← la,ex,right,lT]

theorem exercise_3_1_8 (S : Set (RealSpace (n+1))) :
    AnalyticGraphHypersurface S ↔ AnalyticRegularLevel S := by
  refine ⟨fun h p hp => ?_,level_graph⟩
  obtain ⟨j,φ,a,e⟩ := h p hp
  let P := omitCoord j
  let J : RealSpace (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let r (x) := J x - φ (P x)
  have b : AnalyticAt ℝ φ (P p) := a
  obtain ⟨V,sub,o,pv⟩ := mem_nhds_iff.mp (inter_mem e
    (P.continuous.continuousAt.eventually b.eventually_analyticAt))
  refine ⟨r,hp,V,o.mem_nhds pv,o,fun x hx =>
    ((J.analyticAt _).sub ((sub hx).2.comp (P.analyticAt x))).contDiffAt.contDiffWithinAt,?_⟩
  intro x hx
  refine ⟨?_,(sub hx).1.trans sub_eq_zero.symm⟩
  have d := (sub hx).2.differentiableAt
  have t := J.hasFDerivAt.sub (d.hasFDerivAt.comp x P.hasFDerivAt)
  intro z
  have w := DFunLike.congr_fun (t.fderiv.symm.trans z) (Pi.single j 1)
  simp [P,J,omit_axis] at w
abbrev GraphIffAnalyticLevel := @exercise_3_1_8

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03

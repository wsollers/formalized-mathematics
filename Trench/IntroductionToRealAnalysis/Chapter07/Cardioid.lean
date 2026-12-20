import Trench.IntroductionToRealAnalysis.Chapter07.Sectors

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Filter Set Real Matrix WithLp
open scoped Classical Matrix Topology

lemma regularInterior {ι : Type} [Fintype ι] {s : Set (X ι)} {g : X ι → X ι}
    (c : IsCompact s) (j : Jordan s) (d : ContDiff ℝ 1 g)
    (z : ∀ x ∈ interior s, Jac g x ≠ 0) : Jordan (g '' s) := by
  have k := c.image d.continuous
  apply fromBoundary k.isBounded
  apply measure_mono_null _ (smoothBoundaryImage (g := g) c j (subset_univ s) d.contDiffOn)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := frontier_subset_iff_isClosed.mpr k.isClosed hy
  refine ⟨x,⟨subset_closure hx,fun m => hy.2 ?_⟩,rfl⟩
  have r : LinearMap.range (fderiv ℝ g x : X ι →ₗ[ℝ] X ι) = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp (by
      by_contra v; exact z x m (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr v))
  have e := (d.contDiffAt.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj r
  rw [mem_interior_iff_mem_nhds,← e]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp m)

def capParameters := {z : Plane | z 0 ∈ Icc 0 π ∧ z 1 ∈ Icc 0 (1-cos (z 0))}
def angleFirst (z : Plane) : Plane := ![z 1*cos (z 0),z 1*sin (z 0)]

private lemma angleFirstJac (z : Plane) : Jac angleFirst z = -z 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-z 1*sin (z 0),cos (z 0);z 1*cos (z 0),sin (z 0)]
  have d := fun i => hasFDerivAt_apply (𝕜 := ℝ) (i : Fin 2) z
  have w : HasFDerivAt angleFirst A.toLin'.toContinuousLinearMap z := by
    rw [hasFDerivAt_pi']; intro i; fin_cases i
    · convert! (d 1).mul (d 0).cos using 1
      ext y; simp [A,mulVec,dotProduct,Fin.sum_univ_two]; ring
    convert! (d 1).mul (d 0).sin using 1
    ext y; simp [A,mulVec,dotProduct,Fin.sum_univ_two]; ring
  rw [Jac,p134_l65,w.fderiv]
  change A.toLin'.det = _
  rw [LinearMap.det_toLin']
  simp [A,det_fin_two]
  linear_combination -z 1 * sin_sq_add_cos_sq (z 0)

theorem example_7_3_3 :
    OnRegion (angleFirst '' capParameters) (fun z => z 1) ∧
      RegionInt (angleFirst '' capParameters) (fun z => z 1) = 4/3 := by
  have i : capParameters ⊆ planeBox 0 π 0 2 := by
    intro z hz
    refine ⟨fun j => ?_,fun j => ?_⟩
    · fin_cases j; exact hz.1.1; exact hz.2.1
    fin_cases j; exact hz.1.2
    exact show z 1 ≤ 2 by linarith [hz.2.2,neg_one_le_cos (z 0)]
  have c : IsCompact capParameters := isCompact_Icc.of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le (continuous_apply 1) (by fun_prop)))) i
  have j : Jordan capParameters := by
    apply fromBoundary c.isBounded
    apply null_frontier_inter (levelBand (fun z : Plane => z 0) 0 π (continuous_apply 0)
      (fun t => Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 t))
    apply null_frontier_inter
    · exact measure_mono_null ((frontier_le_subset_eq continuous_const (continuous_apply 1)).trans
        (fun _ h => Eq.symm h)) (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 0)
    exact measure_mono_null (frontier_le_subset_eq (continuous_apply 1) (by fun_prop))
      (graphNull (fun x => 1-cos x) (by fun_prop))
  have p (z : Plane) (hz : z ∈ interior capParameters) : 0 < z 1 := by
    have m := interior_mono i hz
    unfold planeBox at m
    rw [← pi_univ_Icc,interior_pi_set finite_univ] at m
    simp only [interior_Icc] at m
    exact (m 1 trivial).1
  have d : ContDiff ℝ 1 angleFirst := by
    rw [contDiff_pi]; intro u; fin_cases u <;> simp [angleFirst] <;> fun_prop
  have h := regularInterior c j d (fun z hz => by rw [angleFirstJac]; exact neg_ne_zero.mpr (p z hz).ne')
  have b (z) (hz : z ∈ interior capParameters) : toLp 2 ![z 1,z 0] ∈ Chapter06.sector 0 :=
    ⟨p z hz,(interior_subset hz).1.1,show z 0 < 0+2*π by linarith [(interior_subset hz).1.2,pi_pos]⟩
  have inj : InjOn angleFirst (interior capParameters) := by
    intro x hx y hy e
    have w := (Chapter06.p408_l13 0).injOn (b x hx) (b y hy)
      (show Chapter06.polar (toLp 2 ![x 1,x 0]) = Chapter06.polar (toLp 2 ![y 1,y 0]) from
        congrArg (toLp 2) e)
    ext u; fin_cases u
    · exact congrArg (fun z : Chapter05.E 2 => z 1) w
    exact congrArg (fun z : Chapter05.E 2 => z 0) w
  obtain ⟨r,k,e⟩ := substituteInterior c j isOpen_univ (subset_univ _) d.contDiffOn inj h
    (continuous_apply 1).continuousOn
  refine ⟨r,e.trans ((regionBridge j k).trans ?_)⟩
  let F := fun t r : ℝ => r*sin t*r
  let S := region 0 π (fun _ => 0) (fun t => 1-cos t)
  have L : (∫ x in S, onPair F x) = 4/3 := by
    have v := columnOrders (l := fun _ => 0) (u := fun t => 1-cos t) (F := F)
      pi_pos.le (fun t _ => sub_nonneg.mpr (cos_le_one t)) continuous_const
      (by fun_prop) (by unfold onPair F; fun_prop)
    exact v.1.2.2.symm.trans example_7_3_3_polar.2.2
  let σ : PairAxis ≃ Fin 2 := finSumFinEquiv
  let w := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) σ
  have left (x : X PairAxis) : w x 0 = x (.inl 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x (.inl 0)
  have right (x : X PairAxis) : w x 1 = x (.inr 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) σ x (.inr 0)
  have z : w ⁻¹' capParameters = S := by
    ext x
    simp only [capParameters,S,mem_preimage,region,column,mem_setOf_eq,segmentMem,base,height,left,right]
  have m : MeasurePreserving w := volume_measurePreserving_piCongrLeft _ σ
  have v := setIntegral_map_equiv (μ := volume) w (fun x => angleFirst x 1*|Jac angleFirst x|) capParameters
  rw [m.map_eq,z] at v
  rw [v,← L]
  apply setIntegral_congr_fun
  · rw [← z]; exact c.measurableSet.preimage w.measurable
  intro x hx
  dsimp only; rw [angleFirstJac,abs_neg,right,abs_of_nonneg (show 0 ≤ x (.inr 0) from hx.2.1)]
  simp [angleFirst,left,right,onPair,F]

abbrev UpperCardioidMoment := @example_7_3_3 -- 516:63-517:21
end Trench.IntroductionToRealAnalysis.Chapter07

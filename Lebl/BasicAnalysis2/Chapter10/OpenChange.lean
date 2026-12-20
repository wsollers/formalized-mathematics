import Lebl.BasicAnalysis2.Chapter10.Coverings
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Filter MeasureTheory Metric
open scoped Topology Classical Matrix

abbrev Line := X (Fin 1)
def unitOpen := {x : Line | x 0 ∈ Ioo (0:ℝ) 1}
def rootMap (x : Line) : Line := fun i => Real.sqrt (x i)

lemma rootJac {x : Line} (hx : x ∈ unitOpen) : Jac rootMap x = 1/(2*Real.sqrt (x 0)) := by
  let c := 1/(2*Real.sqrt (x 0))
  have k : HasFDerivAt rootMap (c • (1 : Line →L[ℝ] Line)) x := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    exact (hasFDerivAt_apply (𝕜 := ℝ) (0:Fin 1) x).sqrt hx.1.ne'
  rw [Jac,p134_l65,k.fderiv]
  change LinearMap.det (c • (1 : Line →ₗ[ℝ] Line)) = c
  simp [LinearMap.det_smul,Line,X,Module.finrank_pi]

theorem exercise_10_7_6_counterexample :
    IsOpen unitOpen ∧ Jordan unitOpen ∧ rootMap '' unitOpen = unitOpen ∧
    ContDiffOn ℝ 1 rootMap unitOpen ∧ InjOn rootMap unitOpen ∧
    (∀ x ∈ unitOpen, Jac rootMap x ≠ 0) ∧ OnRegion (rootMap '' unitOpen) (fun _ => 1) ∧
    ¬OnRegion unitOpen (fun x => (1:ℝ)*|Jac rootMap x|) := by
  have j : Jordan unitOpen := by
    apply exercise_10_5_2
    · apply (isCompact_Icc (a := (0:Line)) (b := 1)).isBounded.subset
      exact fun x h => ⟨fun i => by fin_cases i; exact h.1.le,
        fun i => by fin_cases i; exact h.2.le⟩
    intro x hx y hy a b ha hb h
    exact convex_Ioo (0:ℝ) 1 hx hy ha hb h
  have eq : rootMap '' unitOpen = unitOpen := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨Real.sqrt_pos.mpr hy.1,?_⟩
      change Real.sqrt (y 0) < 1
      nlinarith [Real.sq_sqrt hy.1.le,hy.2]
    intro h
    refine ⟨![x 0^2],⟨sq_pos_of_pos h.1,?_⟩,?_⟩
    · change x 0 ^ 2 < 1; nlinarith [h.1,h.2]
    ext i; fin_cases i; exact Real.sqrt_sq h.1.le
  refine ⟨isOpen_Ioo.preimage (continuous_apply 0),j,eq,?_,?_,?_,by rw [eq]; exact j,?_⟩
  · apply contDiffOn_pi.mpr
    intro i; fin_cases i
    exact (show ContDiffOn ℝ 1 (fun x : Line => x 0) unitOpen by fun_prop).sqrt
      (fun _ hx => hx.1.ne')
  · intro x hx y hy h
    ext i; fin_cases i
    have e : Real.sqrt (x 0) = Real.sqrt (y 0) := congrFun h 0
    change x 0 = y 0
    rw [← Real.sq_sqrt hx.1.le,e,Real.sq_sqrt hy.1.le]
  · intro x hx; rw [rootJac hx]
    exact one_div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx.1).ne')
  intro h
  obtain ⟨M,m,l⟩ := ((regionChar j).mp h).1
  let y := 1/(2*(M+1))
  have d : 0 < y := by unfold y; positivity
  have e : y < 1 := (div_lt_iff₀ (by positivity : 0 < 2*(M+1))).mpr (by linarith)
  have w : ![y^2] ∈ unitOpen := ⟨sq_pos_of_pos d,by change y^2 < 1; nlinarith⟩
  have q := l _ w
  have u : Jac rootMap ![y^2] = M+1 := by
    rw [rootJac w]; change 1/(2*Real.sqrt (y^2)) = _
    rw [Real.sqrt_sq d.le]
    unfold y; field_simp
  dsimp only at q
  rw [u,one_mul,abs_abs,abs_of_nonneg (by linarith : 0 ≤ M+1)] at q
  linarith
abbrev RootMapUnboundedWeight := exercise_10_7_6_counterexample -- 138:21-37 Square root is an injective smooth self-map of the open unit interval with positive but unbounded Jacobian.

theorem p138_l36 {ι : Type} [Fintype ι] {u : Set (X ι)} (o : IsOpen u) :
    ∃ A : ℕ → Set (X ι), Monotone A ∧ (∀ n, IsCompact (A n) ∧ Jordan (A n)) ∧
      u = ⋃ n, A n := by
  let K := fun n : ℕ => {x ∈ u | ‖x‖ ≤ (n:ℝ)+1 ∧ ∀ y ∉ u, 1/((n:ℝ)+1) ≤ dist x y}
  choose T c j v s using fun n : ℕ => exercise_10_5_6 (p115_l40 u
    (show 0 < (n:ℝ)+1 by positivity)) o (show K n ⊆ u from fun _ h => h.1)
  let A := fun n => ⋃ i ∈ Finset.range (n+1), T i
  refine ⟨A,fun m n h => ?_,
    fun n => ⟨(Finset.range (n+1)).isCompact_biUnion (fun i _ => c i),finiteJordan _ _ j⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.range_mono (Nat.succ_le_succ h) hi,k⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r,d,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
    obtain ⟨n,w⟩ := exists_nat_gt (max ‖x‖ (1/r))
    have z : x ∈ K n := by
      refine ⟨hx,by linarith [le_max_left ‖x‖ (1/r)],fun y hy => ?_⟩
      have a : r ≤ dist x y := le_of_not_gt fun h => hy (b (mem_ball.mpr (dist_comm y x ▸ h)))
      exact le_trans ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by
        nlinarith [(div_lt_iff₀ d).mp ((le_max_right _ _).trans_lt w)])) a
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),
      interior_subset (v n z)⟩⟩
  exact iUnion_subset fun n => iUnion₂_subset fun i _ => s i
abbrev JordanExhaustion := @p138_l36 -- 138:36-37 Buffer the bounded inner layers and form finite initial unions to obtain nested compact Jordan subsets.

end Lebl.BasicAnalysis2.Chapter10

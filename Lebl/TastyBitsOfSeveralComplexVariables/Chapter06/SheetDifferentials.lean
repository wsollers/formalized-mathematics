import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalParametrization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 VectorSheets
open scoped Topology

namespace VectorSheets.Frame
variable {n k m : ℕ} {X : Set (Space n)} {g : Space k → ℂ}
    (A : Frame X 0 k) {q : Space n}

/-- Approach q through regular fibers. A simultaneous limit of
the unordered sheets records the multiplicities of all the points
in this fiber. Only the sheet reaching q has to be simple. -/
lemma limitingValues (reg : A.RegularBase g)
    (sheets : A.ComponentData g (A.over (regularSet A.U g)) m)
    (member : q ∈ A.over A.U)
    {V : Set (Space n)} (near : V ∈ 𝓝 q) (inj : InjOn A.π (X ∩ V)) :
    ∃ a : Fin m → Space n, (∃! i, a i = q) ∧
      ∀ (f F : Space n → ℂ), Differentiable ℂ f → DifferentiableOn ℂ F (A.region A.U) →
        EqOn F (A.fiberProduct (A.over (regularSet A.U g)) f)
          (regularSet (A.region A.U) (g ∘ A.π)) →
        ∀ z ∈ A.region A.U, A.π z = A.π q → F z = testProduct f a z := by
  classical
  let C := A.over (regularSet A.U g)
  obtain ⟨s,inside,lim⟩ := mem_closure_iff_seq_limit.mp (A.denseRegular reg member)
  have good (l) : s l ∈ regularSet (A.region A.U) (g ∘ A.π) :=
    ⟨⟨(inside l).2.1.1,(inside l).2.2⟩,(inside l).2.1.2⟩
  choose b one eq members using fun l => A.selectLabels sheets (good l)
  obtain ⟨K,c,sub⟩ := A.compactBound
  have compact : IsCompact {u : Fin m → Space n | ∀ i, u i ∈ K} :=
    isCompact_pi_infinite fun _ => c
  obtain ⟨a,_,φ,strict,converges⟩ := compact.tendsto_subseq (x := b)
    fun l i => sub (members l i).2
  have along := lim.comp strict.tendsto_atTop
  have coord (i) : Tendsto (fun l => b (φ l) i) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp converges i
  have first : ∃ i, a i = q := by
    by_contra! miss
    have away (i) : ∀ᶠ l in atTop, b (φ l) i ≠ s (φ l) := by
      filter_upwards [((coord i).sub along).eventually_ne (sub_ne_zero.mpr (miss i))] with z t
      exact sub_ne_zero.mp t
    obtain ⟨l,t⟩ := (eventually_all.mpr away).exists
    obtain ⟨i,j⟩ := (eq (φ l)).subset
      (show s (φ l) ∈ A.fiber C (A.π (s (φ l))) from ⟨inside _,rfl⟩)
    exact t i j
  obtain ⟨i,h⟩ := first
  have unique (j) (t : a j = q) : j = i := by
    have around (l) (e : a l = q) : ∀ᶠ z in atTop, b (φ z) l ∈ V :=
      coord l (by rwa [e])
    obtain ⟨z,u,v⟩ := ((around _ t).and (around _ h)).exists
    have base (l) : b (φ z) l ∈ A.fiber C (A.π (s (φ z))) :=
      (eq _).symm.subset (mem_range_self l)
    exact one _ (inj ⟨(base j).1.1,u⟩ ⟨(base i).1.1,v⟩
      ((base j).2.trans (base i).2.symm))
  refine ⟨a,⟨i,h,unique⟩,?_⟩
  intro f F df dF agree z j base
  let y (l) := A.decode (A.π (s (φ l)),(A.encode z).2)
  have toZ : Tendsto y atTop (𝓝 z) := by
    have pair : Tendsto (fun l => (A.π (s (φ l)),(A.encode z).2)) atTop (𝓝 (A.encode z)) := by
      have t := (A.dp.continuous.tendsto q).comp along
      rw [← base] at t
      exact t.prodMk_nhds tendsto_const_nhds
    simpa [y,Function.comp_def] using (A.dg.continuous.tendsto (A.encode z)).comp pair
  have functionLimit := (dF.continuousOn.continuousAt (A.cylinder.1.mem_nhds j)).tendsto.comp toZ
  have productLimit := ((testContinuous df).tendsto (z,a)).comp (toZ.prodMk_nhds converges)
  apply tendsto_nhds_unique functionLimit
  apply productLimit.congr
  intro l
  have proj : A.π (y l) = A.π (s (φ l)) := by simp [y,π]
  have atY : y l ∈ regularSet (A.region A.U) (g ∘ A.π) := by
    refine ⟨⟨show A.π (y l) ∈ A.U by rw [proj];exact (inside _).2.1.1,?_⟩,?_⟩
    · simpa [y] using j.2
    change g (A.π (y l)) ≠ 0
    rw [proj]
    exact (inside _).2.1.2
  exact ((agree atY).trans (A.labelProduct f _ (one (φ l)) (by rw [proj];exact eq _))).symm

/-- Interpolate the value and first derivative at the simple sheet
and force value zero on every other limiting sheet. -/
lemma interpolate {a : Fin m → Space n} (simple : ∃! i, a i = q)
    (L : Space n →L[ℂ] ℂ) :
    ∃ f : Space n → ℂ, Differentiable ℂ f ∧ HasFDerivAt (testProduct f a) L q := by
  classical
  obtain ⟨i,hit,unique⟩ := simple
  let S := Finset.univ.erase i
  have different (j) (h : j ∈ S) : ∃ l : Space n →L[ℂ] ℂ, l q ≠ l (a j) := by
    have ne : q ≠ a j := fun eq => (Finset.mem_erase.mp h).1 (unique j eq.symm)
    obtain ⟨l,t⟩ := Function.ne_iff.mp ne
    exact ⟨ContinuousLinearMap.proj l,t⟩
  choose! coord off using different
  let h (x : Space n) := ∏ j ∈ S, (coord j x - coord j (a j))
  have dh : Differentiable ℂ h := by unfold h;fun_prop
  have nonzero : h q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j m => sub_ne_zero.mpr (off j m)
  let b (x) := h x / h q
  have db : Differentiable ℂ b := by unfold b;fun_prop
  have value : b q = 1 := div_self nonzero
  have zero (j) (m : j ∈ S) : b (a j) = 0 := by
    have vanish : h (a j) = 0 := Finset.prod_eq_zero m (sub_self _)
    simp [b,vanish]
  let M := L - fderiv ℂ b q
  let f (x : Space n) := b x * (1 + M (x-q))
  have df : Differentiable ℂ f := by unfold f;fun_prop
  have one : f q = 1 := by simp [f,value]
  have jet : HasFDerivAt f L q := by
    have linear := (M.hasFDerivAt.comp q ((hasFDerivAt_id (𝕜 := ℂ) q).sub_const q)).const_add 1
    simpa! [f,value,M,Function.comp_def,Pi.mul_def] using ((db q).hasFDerivAt.mul linear)
  let rest (x : Space n) := ∏ j ∈ S, (f x - f (a j))
  have dr : Differentiable ℂ rest := by unfold rest;fun_prop
  have restValue : rest q = 1 := by
    apply Finset.prod_eq_one
    intro j m
    have vanish : f (a j) = 0 := by simp [f,zero j m]
    rw [one,vanish,sub_zero]
  have eq : testProduct f a = fun x => (f x - 1) * rest x := by
    funext x
    unfold testProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hit,one]
  refine ⟨f,df,?_⟩
  rw [eq]
  have deriv := (jet.sub_const 1).mul (dr q).hasFDerivAt
  simp only [one,restValue,Pi.mul_def,sub_self,one_smul] at deriv
  convert! deriv using 1
  ext x
  simp

/-- Every linear functional on the vertical space occurs as the
vertical differential of a holomorphic equation on the whole cylinder.
No regularity assumption is made on the other points of the fiber. -/
lemma verticalEquation (a : EquationsAt 0 X) (center : 0 ∈ X)
    (irr : ¬ ReducibleGerm X 0) (member : q ∈ A.over A.U)
    {V : Set (Space n)} (near : V ∈ 𝓝 q) (inj : InjOn A.π (X ∩ V))
    (L : Space n →L[ℂ] ℂ) :
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F (A.region A.U) ∧ EqOn F 0 (A.over A.U) ∧
      ∀ v, A.π v = 0 → fderiv ℂ F q v = L v := by
  obtain ⟨g,reg,_⟩ := A.exceptionalFunction
  obtain ⟨m,sheets⟩ := A.oneComponent a center irr reg
  obtain ⟨b,simple,formula⟩ := A.limitingValues reg sheets member near inj
  obtain ⟨f,df,jet⟩ := interpolate simple L
  obtain ⟨F,dF,agree⟩ := A.extend reg sheets df
  refine ⟨F,dF,fun _ j => A.vanishes sheets dF agree ⟨j.2,A.denseRegular reg j⟩,?_⟩
  intro v vertical
  let line (t : ℂ) := q + t • v
  have direction : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add q
  have point : line 0 = q := by simp [line]
  have same : F ∘ line =ᶠ[𝓝 0] testProduct f b ∘ line := by
    filter_upwards [direction.continuousAt.eventually
      (A.cylinder.1.eventually_mem (show line 0 ∈ A.region A.U by rw [point];exact member.2))] with t j
    apply formula f F df dF agree (line t) j
    simp [line,π,encode] at vertical ⊢
    exact Or.inr vertical
  have left := (dF.differentiableAt (A.cylinder.1.mem_nhds member.2)).hasFDerivAt
  rw [← point] at left jet
  have equal := (left.comp_hasDerivAt 0 direction).unique
    ((jet.comp_hasDerivAt 0 direction).congr_of_eventuallyEq same)
  simpa [point] using equal

end VectorSheets.Frame

namespace VectorSheets.Frame

variable {n k : ℕ} {X : Set (Space n)} (A : Frame X 0 k) {q : Space n}

def baseMap : Space n →L[ℂ] Space k := (ContinuousLinearMap.fst ℂ _ _).comp A.L.symm.toContinuousLinearMap
def heightMap : Space n →L[ℂ] Space (n-k) :=
  (ContinuousLinearMap.snd ℂ _ _).comp A.L.symm.toContinuousLinearMap

lemma proj (z) : A.π z = A.baseMap z := by simp [π,encode,baseMap]

/-- At a point of local injectivity, complete the linear projection
to a map whose differential is invertible and whose last coordinates
vanish on X throughout this cylinder. -/
lemma completeProjection (a : EquationsAt 0 X) (center : 0 ∈ X)
    (irr : ¬ ReducibleGerm X 0) (member : q ∈ A.over A.U)
    {V : Set (Space n)} (near : V ∈ 𝓝 q) (inj : InjOn A.π (X ∩ V)) :
    ∃ F : Space n → Space n, DifferentiableOn ℂ F (A.region A.U) ∧
      (∀ z ∈ A.over A.U, F z = A.L (A.π z,0)) ∧ p031_l21 F q ≠ 0 := by
  let L (i : Fin (n-k)) := (ContinuousLinearMap.proj i : Space (n-k) →L[ℂ] ℂ).comp A.heightMap
  choose f hol zero deriv using fun i => A.verticalEquation a center irr member near inj (L i)
  let G (z : Space n) : Space (n-k) := fun i => f i z
  let F (z) := A.L (A.baseMap z,G z)
  have dg : DifferentiableOn ℂ G (A.region A.U) := differentiableOn_pi.mpr hol
  have dF : DifferentiableOn ℂ F (A.region A.U) :=
    A.L.differentiable.comp_differentiableOn (A.baseMap.differentiable.differentiableOn.prodMk dg)
  refine ⟨F,dF,fun z j => ?_,?_⟩
  · have vanish : G z = 0 := funext fun i => zero i j
    simp [F,A.proj,vanish]
  have jet := (dg.differentiableAt (A.cylinder.1.mem_nhds member.2)).hasFDerivAt
  have vertical (v) (h : A.baseMap v = 0) : fderiv ℂ G q v = A.heightMap v := by
    funext i
    have row : fderiv ℂ (f i) q =
        (ContinuousLinearMap.proj i : Space (n-k) →L[ℂ] ℂ).comp (fderiv ℂ G q) :=
      ((ContinuousLinearMap.proj i : Space (n-k) →L[ℂ] ℂ).hasFDerivAt.comp q jet).fderiv
    have same := deriv i v ((A.proj _).trans h)
    rw [row] at same
    exact same
  have full := (A.L.toContinuousLinearMap.hasFDerivAt.comp q
    (A.baseMap.hasFDerivAt.prodMk jet)).fderiv
  rw [p031_l21,matrix_eq A.cylinder.1 ((map_iff A.cylinder.1).mpr dF) member.2,
    LinearMap.det_toMatrix',Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  intro x y eq
  change fderiv ℂ F q x = fderiv ℂ F q y at eq
  have z : fderiv ℂ F q (x-y) = 0 := by rw [map_sub,eq,sub_self]
  change fderiv ℂ F q = _ at full
  rw [full] at z
  have pair : (A.baseMap (x-y),fderiv ℂ G q (x-y)) = 0 :=
    A.L.injective (z.trans (map_zero _).symm)
  have first := congrArg Prod.fst pair
  have second : A.heightMap (x-y) = 0 := (vertical _ first).symm.trans (congrArg Prod.snd pair)
  exact sub_eq_zero.mp (A.L.symm.injective
    ((show A.L.symm (x-y) = 0 from Prod.ext first second).trans (map_zero _).symm))

end VectorSheets.Frame
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Orientation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Function Set Module ExteriorAlgebra
open scoped ContDiff

variable {n k m : ℕ} {U : Set (R n)}
abbrev C (n : ℕ) := Fin n → ℂ
abbrev Cov (n : ℕ) := Dual ℂ (C n)
abbrev A (n : ℕ) := ExteriorAlgebra ℂ (Cov n)
abbrev Grade (n k : ℕ) := ⋀[ℂ]^k (Cov n)
abbrev Index (n k : ℕ) := powersetCard (Fin n) k

def covBasis (n : ℕ) := (Pi.basisFun ℂ (Fin n)).dualBasis
def dx (i : Fin n) := ι ℂ (covBasis n i)
def blade (I : Fin k → Fin n) : A n := ιMulti ℂ k (covBasis n ∘ I)
def ordered (S : Index n k) : Fin k ↪o Fin n := powersetCard.ofFinEmbEquiv.symm S
def basis (n : ℕ) := (covBasis n).ExteriorAlgebra

lemma dx_grade (i : Fin n) : dx i ∈ Grade n 1 := by
  rw [Grade,exteriorPower,pow_one]
  exact LinearMap.mem_range_self _ _

lemma blade_grade (I : Fin k → Fin n) : blade I ∈ Grade n k :=
  ιMulti_range ℂ k (mem_range_self _)

lemma basis_blade (S : Index n k) : basis n S.val = blade (ordered S) :=
  basis_apply_powersetCard (covBasis n) S

abbrev OneSection (n : ℕ) := R n → (R n →L[ℝ] ℂ)
def p219_l17 (U : Set (R n)) (a : OneSection n) := ContDiffOn ℝ ∞ a U
abbrev SmoothOneForm := @p219_l17

theorem p219_l19 (a b : R n →L[ℝ] ℂ) (v w : R n) (s t : ℝ) :
    (s • a + t • b) v = s • a v + t • b v ∧
    a (s • v + t • w) = s • a v + t • a w := by simp
abbrev EvaluationBilinear := @p219_l19

theorem p219_l20 (i j : Fin n) :
    covBasis n i (Pi.single j 1) = if j = i then 1 else 0 := by
  simpa [covBasis,Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).dualBasis_apply_self i j
abbrev CoordinateDuality := @p219_l20

theorem p219_l33 (a : OneSection n) (h : SmoothOneForm U a) :
    ∃ g : Fin n → R n → ℂ, (∀ i, ContDiffOn ℝ ∞ (g i) U) ∧
      ∀ x v, a x v = ∑ i, g i x * (v i : ℂ) := by
  unfold SmoothOneForm p219_l17 at h
  refine ⟨fun i x => a x (Pi.single i 1), fun _ => h.clm_apply contDiffOn_const, ?_⟩
  intro x v
  have e : (∑ i, v i • (Pi.single i 1 : R n)) = v := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = a x (∑ i, v i • (Pi.single i 1 : R n)) := congrArg (a x) e.symm
    _ = _ := by simp [map_sum,Complex.real_smul,mul_comm]
abbrev SmoothOneFormCoefficients := @p219_l33

-- Finite sums of smooth multiples of constant homogeneous covectors.
-- No topology on the full algebra is needed to differentiate a coefficient.
inductive p220_l16 (U : Set (R n)) (k : ℕ) : (R n → A n) → Prop
  | term {f : R n → ℂ} {a : A n} (hf : ContDiffOn ℝ ∞ f U) (ha : a ∈ Grade n k) :
      p220_l16 U k (fun x => f x • a)
  | add {form η} (h : p220_l16 U k form) (g : p220_l16 U k η) : p220_l16 U k (form + η)
abbrev Smooth := @p220_l16

variable {form η : R n → A n}

lemma homogeneous (h : Smooth U k form) (x : R n) : form x ∈ Grade n k := by
  induction h with
  | term _ ha => exact Submodule.smul_mem _ _ ha
  | add _ _ a b => exact Submodule.add_mem _ a b

lemma smooth_coord (h : Smooth U k form) (L : A n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun x => L (form x)) U := by
  induction h with
  | term hf _ =>
    simp only [map_smul,smul_eq_mul]
    exact hf.mul contDiffOn_const
  | add _ _ a b => simpa only [Pi.add_apply,map_add] using a.add b

def p220_l03 (form η : R n → A n) := fun x => form x * η x
abbrev Wedge := @p220_l03

lemma mul_grade {a b : A n} (ha : a ∈ Grade n k) (hb : b ∈ Grade n m) :
    a * b ∈ Grade n (k+m) := by
  unfold Grade exteriorPower
  rw [pow_add]
  exact Submodule.mul_mem_mul ha hb

theorem p220_l06 (a : Smooth U k form) (b : Smooth U m η) :
    Smooth U (k+m) (Wedge form η) := by
  induction a with
  | @term f x hf hx =>
    induction b with
    | @term g y hg hy =>
      unfold Wedge p220_l03
      simpa only [smul_mul_assoc,mul_smul_comm,smul_smul]
        using p220_l16.term (hg.mul hf) (mul_grade hx hy)
    | add _ _ i j =>
      unfold Wedge p220_l03
      simp only [Pi.add_apply,mul_add]
      exact p220_l16.add i j
  | add _ _ i j =>
    unfold Wedge p220_l03
    simp only [Pi.add_apply,add_mul]
    exact p220_l16.add i j
abbrev WedgeAddsDegrees := @p220_l06

theorem p220_l08 (a b c : A n) (f g : ℂ) :
    (f • a + g • b) * c = f • (a*c) + g • (b*c) ∧
    a * (f • b + g • c) = f • (a*b) + g • (a*c) := by
  simp [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
abbrev WedgeBilinear := @p220_l08

theorem p220_l11 (a b : Cov n) : ι ℂ a * ι ℂ b = -(ι ℂ b * ι ℂ a) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap a b)
abbrev OneFormsAnticommute := @p220_l11

private lemma slide (a : Cov n) (v : Fin m → Cov n) :
    ι ℂ a * ιMulti ℂ m v = (-1:ℂ)^m • (ιMulti ℂ m v * ι ℂ a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ιMulti_succ_apply,← mul_assoc,p220_l11,neg_mul,mul_assoc,ih,
      mul_smul_comm,← mul_assoc,pow_succ',mul_smul,neg_one_smul]

private lemma commute_blades (u : Fin k → Cov n) (v : Fin m → Cov n) :
    ιMulti ℂ k u * ιMulti ℂ m v = (-1:ℂ)^(k*m) • (ιMulti ℂ m v * ιMulti ℂ k u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ιMulti_succ_apply,mul_assoc,ih,mul_smul_comm,← mul_assoc,slide,
      smul_mul_assoc,mul_assoc,smul_smul,Nat.succ_mul,pow_add]

theorem p220_l14 {a b : A n} (ha : a ∈ Grade n k) (hb : b ∈ Grade n m) :
    a * b = (-1:ℂ)^(k*m) • (b*a) := by
  rw [Grade,← ιMulti_span_fixedDegree] at ha hb
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨u,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | mem b h => obtain ⟨v,rfl⟩ := h; exact commute_blades u v
    | zero => simp
    | add x y _ _ i j => rw [mul_add,i,j,add_mul,smul_add]
    | smul r x _ i => rw [mul_smul_comm,i,smul_mul_assoc,smul_comm]
  | zero => simp
  | add x y _ _ i j => rw [add_mul,i,j,mul_add,smul_add]
  | smul r x _ i => rw [smul_mul_assoc,i,mul_smul_comm,smul_comm]
abbrev GradedCommutation := @p220_l14

theorem p220_l32 (i j : Fin n) : dx i * dx j = -(dx j * dx i) ∧ dx i * dx i = 0 :=
  ⟨p220_l11 _ _,ι_sq_zero _⟩
abbrev CoordinateWedgeSigns := @p220_l32

theorem p220_l35 (I : Fin k → Fin n) :
    (¬ Injective I → blade I = 0) ∧
    (Injective I → StrictMono (I ∘ Tuple.sort I) ∧
      blade (I ∘ Tuple.sort I) = (Tuple.sort I).sign • blade I) := by
  refine ⟨fun h => ιMulti_eq_zero_of_not_inj (fun e => h (Injective.of_comp e)),fun h => ⟨?_,?_⟩⟩
  · exact fun i j hij => lt_of_le_of_ne (Tuple.monotone_sort I hij.le)
      ((h.comp (Tuple.sort I).injective).ne hij.ne)
  exact (ιMulti ℂ k).map_perm (covBasis n ∘ I) (Tuple.sort I)
abbrev SortWedge := @p220_l35

def coeff (form : R n → A n) (S : Index n k) (x : R n) := (basis n).coord S.val (form x)

theorem p220_l37 (h : Smooth U k form) :
    (∀ S : Index n k, ContDiffOn ℝ ∞ (coeff form S) U) ∧
    ∀ x, form x = ∑ S : Index n k, coeff form S x • blade (ordered S) := by
  refine ⟨fun S => smooth_coord h _,fun x => ?_⟩
  let a : Grade n k := ⟨form x, homogeneous h x⟩
  let b := (covBasis n).exteriorPower k
  have exp : form x = ∑ S : Index n k, b.repr a S • basis n S.val := by
    have e := congrArg (Grade n k).subtype (b.sum_repr a)
    simpa only [map_sum,map_smul,basis,ExteriorAlgebra.basis_eq_coe_basis,b,a,
      Submodule.subtype_apply] using e.symm
  have e (S : Index n k) : coeff form S x = b.repr a S := by
    unfold coeff
    conv_lhs => rw [exp]
    simp [map_sum,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
      Subtype.val_inj]
  simp only [e,← basis_blade]
  exact exp
abbrev IncreasingExpansion := @p220_l37

theorem p220_l18 (h : Smooth U k form) :
    ∃ g : (Fin k → Fin n) → R n → ℂ, (∀ I, ContDiffOn ℝ ∞ (g I) U) ∧
      ∀ x, form x = ∑ I, g I x • blade I := by
  classical
  let j : Index n k → (Fin k → Fin n) := fun S => ordered S
  have inj : Injective j := fun a b e =>
    powersetCard.ofFinEmbEquiv.symm.injective (by ext i; exact congrArg Fin.val (congrFun e i))
  let g := Function.extend j (coeff form) (fun _ _ => (0 : ℂ))
  have eg (S) : g (j S) = coeff form S := inj.extend_apply _ _ _
  have ez (I) (hi : I ∉ range j) : g I = 0 := by
    simp [g,Function.extend,show ¬ ∃ a, j a = I from hi]
    rfl
  refine ⟨g,fun I => ?_,fun x => ?_⟩
  · by_cases hi : I ∈ range j
    · obtain ⟨S,rfl⟩ := hi
      rw [eg]; exact (p220_l37 h).1 _
    rw [ez I hi]; exact contDiffOn_const
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j))
    (fun I _ hi => by
      have e : I ∉ range j := by simpa using hi
      simp [ez I e]), Finset.sum_image inj.injOn]
  simpa only [eg,j] using (p220_l37 h).2 x
abbrev AllTupleExpansion := @p220_l18

abbrev p220_l49 := @exteriorPower.ιMulti
abbrev VectorWedge := @p220_l49

def p220_l42 (a : Grade n k) : C n [⋀^Fin k]→ₗ[ℂ] ℂ :=
  (exteriorPower.pairingDual ℂ (C n) k a).compAlternatingMap (exteriorPower.ιMulti ℂ k)
abbrev Evaluate := @p220_l42

theorem p220_l51 (I : Fin k → Fin n) (v : Fin k → C n) :
    Evaluate (n := n) (k := k) ⟨blade I,blade_grade I⟩ v =
      Matrix.det (Matrix.of fun i j => v j (I i)) := by
  change exteriorPower.pairingDual ℂ (C n) k
    (exteriorPower.ιMulti ℂ k (covBasis n ∘ I)) (exteriorPower.ιMulti ℂ k v) = _
  rw [exteriorPower.pairingDual_ιMulti_ιMulti,← Matrix.det_transpose]
  congr 1
  ext i j
  simp [covBasis,Basis.dualBasis_apply,Pi.basisFun_repr]
abbrev EvaluateByMinor := @p220_l51

theorem p221_l03 (a b c d : ℂ) :
    Evaluate (n := 2) (k := 2) ⟨blade id,blade_grade id⟩ ![![a,b],![c,d]] = a*d-b*c := by
  rw [p220_l51]; simp [Matrix.det_fin_two,mul_comm]
abbrev TwoVectorEvaluation := p221_l03

theorem p221_l60 (h : Smooth U k form) (lt : n < k) : form = 0 := by
  funext x
  rw [(p220_l37 h).2 x]
  exact Finset.sum_eq_zero fun S _ => (lt.not_ge (by
    simpa using Fintype.card_le_of_injective _ (ordered S).injective)).elim
abbrev AboveDimensionVanishes := @p221_l60

theorem p221_l60_nonzero (h : k ≤ n) :
    ∃ form, Smooth U k form ∧ ∀ x, form x ≠ 0 := by
  let S : Index n k := powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb h)
  refine ⟨fun _ => (1:ℂ) • blade (ordered S),
    .term contDiffOn_const (blade_grade _),fun x => ?_⟩
  rw [one_smul,← basis_blade]
  exact (basis n).ne_zero _
abbrev NonzeroAllowedDegrees := @p221_l60_nonzero

def p221_l63 (n : ℕ) := blade (id : Fin n → Fin n)
abbrev VolumeForm := p221_l63

theorem p221_l61 (h : Smooth U n form) :
    ∃ f : R n → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ x, form x = f x • VolumeForm n := by
  let s : Index n n := ⟨Finset.univ,by simp [powersetCard.mem_iff]⟩
  have he (S : Index n n) : S = s := by
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S.val)
      (by simpa [s] using (powersetCard.mem_iff.mp S.2).ge)
  have ord : (ordered s : Fin n → Fin n) = id := by
    have eq : ordered s = (OrderIso.refl (Fin n)).toOrderEmbedding :=
      powersetCard.ofFinEmbEquiv.injective
        ((he _).trans (he _).symm)
    rw [eq]; rfl
  refine ⟨coeff form s,(p220_l37 h).1 _,fun x => ?_⟩
  rw [(p220_l37 h).2 x,Finset.sum_eq_single s,ord]
  · rfl
  · exact fun t _ ht => (ht (he t)).elim
  · simp
abbrev TopFormExpansion := @p221_l61

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

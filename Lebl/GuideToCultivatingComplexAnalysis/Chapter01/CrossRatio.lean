import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Circles

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex OnePoint Filter Set Bornology
open scoped Topology ComplexConjugate

def homogeneous (p : RiemannSphere) : Fin 2 → ℂ := p.elim ![1,0] (fun z => ![z,1])
def wedge (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0
def bracket (p q : RiemannSphere) := wedge (homogeneous p) (homogeneous q)

@[simp] theorem bracketFin (z w : ℂ) : bracket (finPt z) (finPt w) = z-w := by
  change z*1-1*w = _; ring
@[simp] theorem bracketLeft (z : ℂ) : bracket ∞ (finPt z) = 1 := by
  change (1:ℂ)*1-0*z = _; ring
@[simp] theorem bracketRight (z : ℂ) : bracket (finPt z) ∞ = -1 := by
  change z*0-1*1 = _; ring
@[simp] theorem bracketSelf (z : RiemannSphere) : bracket z z = 0 := by
  unfold bracket wedge; ring
@[simp] theorem bracketZero (z w : RiemannSphere) : bracket z w = 0 ↔ z = w := by
  cases z using OnePoint.rec <;> cases w using OnePoint.rec <;>
    simp [bracket, wedge, homogeneous, sub_eq_zero]

def p025_l11 (a b c d : RiemannSphere) : Prop :=
  ¬ (a = b ∧ b = c) ∧ ¬ (a = b ∧ b = d) ∧ ¬ (a = c ∧ c = d) ∧ ¬ (b = c ∧ c = d)
abbrev NoThree := p025_l11

def pairRatio (a b c d : RiemannSphere) :=
  ratio (bracket c a * bracket d b) (bracket c b * bracket d a)

def p025_l05 (a b c d : RiemannSphere) (_ : NoThree a b c d) : RiemannSphere :=
  pairRatio a b c d
abbrev CrossRatio := p025_l05

theorem p025_l12 (a b c d : RiemannSphere) :
    NoThree a b c d ↔
      ¬ (bracket c a * bracket d b = 0 ∧ bracket c b * bracket d a = 0) := by
  simp only [NoThree, p025_l11, mul_eq_zero, bracketZero]
  grind
abbrev ValidHomogeneousRatio := p025_l12

theorem p025_l06 (a b c d : ℂ) (h : NoThree (finPt a) (finPt b) (finPt c) (finPt d)) :
    CrossRatio _ _ _ _ h = ratio ((c-a)*(d-b)) ((c-b)*(d-a)) := by
  simp [CrossRatio,p025_l05,pairRatio]
abbrev OrderedFiniteRatio := p025_l06

theorem p025_l07 (a b c d : ℂ) (hc : c ≠ b) (hd : d ≠ b) (ha : d ≠ a) :
    ratio ((c-a)*(d-b)) ((c-b)*(d-a)) = finPt (((c-a)/(c-b))/((d-a)/(d-b))) := by
  rw [ratio, if_neg (mul_ne_zero (sub_ne_zero.mpr hc) (sub_ne_zero.mpr ha))]
  apply congrArg finPt
  field_simp [sub_ne_zero.mpr hd, sub_ne_zero.mpr hc, sub_ne_zero.mpr ha]
abbrev RatioOfRatios := p025_l07

theorem p025_l17 (c d : ℂ) : Tendsto (fun z => (c-z)/(d-z)) (cobounded ℂ) (𝓝 1) := by
  have m := (p021_l08 d).2.1
  have h : Tendsto (fun z => d-z) (cobounded ℂ) (cobounded ℂ) := by
    have e : comap finPt (𝓝 ∞) = cobounded ℂ :=
      OnePoint.comap_coe_nhds_infty.trans atInfinity
    rw [← e, tendsto_comap_iff, e]
    exact m
  have k := tendsto_inv₀_cobounded.comp h
  have i : Tendsto (fun z => (c-d)*(d-z)⁻¹ + 1) (cobounded ℂ) (𝓝 1) := by
    simpa [Function.comp_def] using (k.const_mul (c-d)).add_const 1
  refine i.congr' ?_
  filter_upwards [h.eventually finiteEventuallyNonzero] with z hz
  change d-z ≠ 0 at hz
  field_simp
  <;> ring
abbrev CancelDivergentFactors := p025_l17

theorem p025_l20 (a b c d : ℂ) :
    (∀ h, CrossRatio ∞ (finPt b) (finPt c) (finPt d) h = ratio (d-b) (c-b)) ∧
    (∀ h, CrossRatio (finPt a) ∞ (finPt c) (finPt d) h = ratio (c-a) (d-a)) ∧
    (∀ h, CrossRatio (finPt a) (finPt b) ∞ (finPt d) h = ratio (d-b) (d-a)) ∧
    (∀ h, CrossRatio (finPt a) (finPt b) (finPt c) ∞ h = ratio (c-a) (c-b)) := by
  have k (u v : ℂ) : ratio (-u) (-v) = ratio u v := by
    simpa using ratio_scale u v (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))
  simp [CrossRatio, p025_l05, pairRatio, k]
  <;> simp only [← neg_sub b d, ← neg_sub b c, ← neg_sub c a, ← neg_sub d a, k]
  <;> simp
abbrev SingleInfiniteEntry := p025_l20

private theorem plucker (a b c d : RiemannSphere) :
    bracket c a * bracket d b - bracket c b * bracket d a = bracket a b * bracket c d := by
  unfold bracket wedge; ring

theorem p025_l33 (a b c d : RiemannSphere) (h : NoThree a b c d) :
    (CrossRatio a b c d h = finPt 0 ↔ c = a ∨ d = b) ∧
    (CrossRatio a b c d h = finPt 1 ↔ a = b ∨ c = d) ∧
    (CrossRatio a b c d h = ∞ ↔ c = b ∨ d = a) := by
  have v := (p025_l12 _ _ _ _).mp h
  have k : bracket c a * bracket d b = bracket c b * bracket d a ↔ a = b ∨ c = d := by
    rw [← sub_eq_zero, plucker, mul_eq_zero, bracketZero, bracketZero]
  unfold CrossRatio p025_l05 pairRatio ratio
  by_cases hd : bracket c b * bracket d a = 0
  · have n : bracket c a * bracket d b ≠ 0 := fun e => v ⟨e,hd⟩
    have t := mt k.mpr (show bracket c a * bracket d b ≠ bracket c b * bracket d a by
      rw [hd]; exact n)
    rw [if_pos hd]
    rw [Ne, mul_eq_zero, bracketZero, bracketZero] at n
    simp only [mul_eq_zero, bracketZero] at hd
    exact ⟨iff_of_false (infty_ne_coe _) n, iff_of_false (infty_ne_coe _) t,
      iff_of_true rfl hd⟩
  · rw [if_neg hd]
    have t := hd
    simp only [mul_eq_zero, bracketZero] at t
    have inj : Function.Injective finPt := OnePoint.coe_injective
    refine ⟨?_, ?_, iff_of_false (coe_ne_infty _) t⟩
    · rw [inj.eq_iff, div_eq_zero_iff, or_iff_left hd, mul_eq_zero, bracketZero, bracketZero]
    · rw [inj.eq_iff, div_eq_iff hd, one_mul, k]
abbrev CollisionValues := p025_l33

def doubleInfinity (a b : ℂ) (p : RiemannSphere) :=
  (pairRatio p p (finPt a) (finPt b), pairRatio (finPt a) (finPt b) p p,
   pairRatio p (finPt a) p (finPt b), pairRatio (finPt a) p (finPt b) p,
   pairRatio p (finPt a) (finPt b) p, pairRatio (finPt a) p p (finPt b))

theorem p025_l32 (a b : ℂ) :
    doubleInfinity a b ∞ = (finPt 1,finPt 1,finPt 0,finPt 0,∞,∞) ∧
    Tendsto (fun z => doubleInfinity a b (finPt z)) (cobounded ℂ) (𝓝 (doubleInfinity a b ∞)) := by
  have e (p : RiemannSphere) (ha : p ≠ finPt a) (hb : p ≠ finPt b) :
      doubleInfinity a b p = (finPt 1,finPt 1,finPt 0,finPt 0,∞,∞) := by
    have i := mt (bracketZero _ _).mp ha
    have j := mt (bracketZero _ _).mp hb
    have u := mt (bracketZero _ _).mp ha.symm
    have v := mt (bracketZero _ _).mp hb.symm
    simp only [doubleInfinity, pairRatio, bracketSelf, ratio, zero_mul, mul_zero,
      if_pos, if_neg (mul_ne_zero i j), if_neg (mul_ne_zero u v),
      if_neg (mul_ne_zero i v), if_neg (mul_ne_zero u j),
      div_self (mul_ne_zero i j), div_self (mul_ne_zero u v), zero_div]
    <;> simp [mul_comm, ha, hb, ha.symm, hb.symm]
  have j := e ∞ (infty_ne_coe _) (infty_ne_coe _)
  refine ⟨j, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [finiteToInfinity.eventually (eventually_ne_nhds (infty_ne_coe a)),
    finiteToInfinity.eventually (eventually_ne_nhds (infty_ne_coe b))] with z ha hb
  exact j.trans (e _ ha hb).symm
abbrev DoubleInfiniteEntryLimits := p025_l32

private theorem canonical (p : RiemannSphere) :
    ∃ h : homogeneous p ≠ 0, Project (homogeneous p) h = Psi p := by
  cases p using OnePoint.rec with
  | infty => exact ⟨by simp [homogeneous],rfl⟩
  | coe z => exact ⟨by simp [homogeneous],rfl⟩

private theorem changeFrame (g : LFT) (p : RiemannSphere) :
    ∃ k : ℂ, k ≠ 0 ∧ homogeneous (g • p) = k • (g • homogeneous p) := by
  obtain ⟨i,hi⟩ := canonical p
  obtain ⟨j,hj⟩ := canonical (g • p)
  rw [(p023_l15 g p).2, ← hi] at hj
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ j
    ((smul_ne_zero_iff_ne g).mpr i)).mp hj
  exact ⟨k,fun h => j (by rw [← hk, h, zero_smul]),hk.symm⟩

private theorem bracketScale (g : LFT) (p q : RiemannSphere) {k l : ℂ}
    (i : homogeneous (g • p) = k • (g • homogeneous p))
    (j : homogeneous (g • q) = l • (g • homogeneous q)) :
    bracket (g • p) (g • q) = k*l*g.val.det * bracket p q := by
  unfold bracket wedge
  rw [i,j,Matrix.det_fin_two]
  simp only [Matrix.GeneralLinearGroup.fin_two_smul, Pi.smul_apply, smul_eq_mul]
  simp
  <;> ring

theorem mapNoThree (g : LFT) {a b c d : RiemannSphere} (h : NoThree a b c d) :
    NoThree (g • a) (g • b) (g • c) (g • d) := by
  have k (x y : RiemannSphere) : g • x = g • y ↔ x = y := (exercise_1_4_1 g).1.eq_iff
  simpa only [NoThree,p025_l11,k] using h

theorem exercise_1_5_1 (g : LFT) (a b c d : RiemannSphere) (h : NoThree a b c d) :
    CrossRatio a b c d h = CrossRatio (g • a) (g • b) (g • c) (g • d) (mapNoThree g h) := by
  obtain ⟨i,hi,ei⟩ := changeFrame g a
  obtain ⟨j,hj,ej⟩ := changeFrame g b
  obtain ⟨k,hk,ek⟩ := changeFrame g c
  obtain ⟨l,hl,el⟩ := changeFrame g d
  let s := i*j*k*l*g.val.det^2
  have hs : s ≠ 0 := by unfold s; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hi hj) hk) hl) (pow_ne_zero _ g.det_ne_zero)
  unfold CrossRatio p025_l05 pairRatio
  rw [bracketScale g c a ek ei, bracketScale g d b el ej,
    bracketScale g c b ek ej, bracketScale g d a el ei, ← ratio_scale _ _ hs]
  congr 1 <;> unfold s <;> ring
abbrev InvarianceByDeterminants := exercise_1_5_1

theorem proposition_1_5_1 (g : LFT) (a b c d : RiemannSphere) (h : NoThree a b c d) :
    CrossRatio a b c d h = CrossRatio (g • a) (g • b) (g • c) (g • d) (mapNoThree g h) :=
  exercise_1_5_1 g a b c d h
abbrev FractionalInvariant := proposition_1_5_1

def triple (b c d : RiemannSphere) := b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem tripleValid (a : RiemannSphere) {b c d : RiemannSphere} (h : triple b c d) :
    NoThree a b c d := by unfold triple at h; unfold NoThree p025_l11; grind

def p025_l45 (b c d : RiemannSphere) (h : triple b c d) : LFT :=
  Fractional (-homogeneous c 1 * bracket d b) (homogeneous c 0 * bracket d b)
    (-homogeneous d 1 * bracket c b) (homogeneous d 0 * bracket c b) (by
      apply sub_ne_zero.mp
      have i := mt (bracketZero c d).mp h.2.2
      have j := mt (bracketZero d b).mp h.2.1.symm
      have k := mt (bracketZero c b).mp h.1.symm
      convert mul_ne_zero (mul_ne_zero i j) k using 1
      unfold bracket wedge
      ring)
abbrev TripleFrame := p025_l45

theorem p025_l47 (a b c d : RiemannSphere) (h : triple b c d) :
    TripleFrame b c d h • a = CrossRatio a b c d (tripleValid a h) := by
  cases a using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    change ratio (-homogeneous c 1 * bracket d b) (-homogeneous d 1 * bracket c b) = _
    simp [CrossRatio,p025_l05,pairRatio,bracket,wedge,homogeneous,mul_comm]
  | coe z =>
    rw [p021_l20]
    change ratio (-homogeneous c 1 * bracket d b * z + homogeneous c 0 * bracket d b)
      (-homogeneous d 1 * bracket c b * z + homogeneous d 0 * bracket c b) = _
    unfold CrossRatio p025_l05 pairRatio
    congr 1 <;> simp [bracket,wedge,homogeneous,finPt] <;> ring
abbrev CrossRatioTransformation := p025_l47

theorem p025_l48 (b c d : RiemannSphere) (h : triple b c d) :
    TripleFrame b c d h • b = finPt 1 ∧ TripleFrame b c d h • c = finPt 0 ∧
    TripleFrame b c d h • d = ∞ := by
  simp only [p025_l47]
  exact ⟨(p025_l33 b b c d (tripleValid b h)).2.1.mpr (.inl rfl),
    (p025_l33 c b c d (tripleValid c h)).1.mpr (.inl rfl),
    (p025_l33 d b c d (tripleValid d h)).2.2.mpr (.inr rfl)⟩
abbrev NormalizeThreePoints := p025_l48

theorem p025_l49 (a b c d : RiemannSphere) (h : triple b c d) :
    pairRatio a b c d = pairRatio (TripleFrame b c d h • a) (finPt 1) (finPt 0) ∞ := by
  have t := exercise_1_5_1 (TripleFrame b c d h) a b c d (tripleValid a h)
  unfold CrossRatio p025_l05 at t
  rw [(p025_l48 b c d h).1, (p025_l48 b c d h).2.1, (p025_l48 b c d h).2.2] at t
  exact t
abbrev StandardFrameRatio := p025_l49

theorem exercise_1_5_3 (a b c u v w : RiemannSphere) (h : triple a b c) (k : triple u v w) :
    let g := (TripleFrame u v w k)⁻¹ * TripleFrame a b c h
    g • a = u ∧ g • b = v ∧ g • c = w := by
  obtain ⟨x,y,z⟩ := p025_l48 a b c h
  obtain ⟨r,s,t⟩ := p025_l48 u v w k
  dsimp only
  rw [mul_smul,mul_smul,mul_smul,x,y,z,← r,← s,← t]
  simp
abbrev MatchOrderedTriples := exercise_1_5_3

private theorem realCoord (a : RiemannSphere) (ha : a ∈ realAxis) (i : Fin 2) :
    (homogeneous a i).im = 0 := by
  cases a using OnePoint.rec with
  | infty => fin_cases i <;> simp [homogeneous]
  | coe z =>
    change z.im = 0 at ha
    fin_cases i <;> simp [homogeneous,ha]

private theorem realBracket (a b : RiemannSphere) (ha : a ∈ realAxis) (hb : b ∈ realAxis) :
    (bracket a b).im = 0 := by
  simp [bracket,wedge,mul_im,realCoord a ha,realCoord b hb]

theorem exercise_1_5_2 (a b c d : RiemannSphere) (h : triple b c d)
    (i : a ≠ b) (j : a ≠ c) (k : a ≠ d) :
    (∃ S, GeneralizedCircle S ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S) ↔
      ∃ r : ℝ, CrossRatio a b c d (tripleValid a h) = finPt r := by
  constructor
  · rintro ⟨S,hS,ha,hb,hc,hd⟩
    obtain ⟨g,_,e⟩ := exercise_1_4_4 S hS
    rw [e] at ha hb hc hd
    have t : CrossRatio a b c d (tripleValid a h) ∈ realAxis := by
      rw [proposition_1_5_1 g]
      unfold CrossRatio p025_l05 pairRatio
      rw [ratioReal]
      simp only [mul_im, conj_im, realBracket (g • c) (g • a) hc ha,
        realBracket (g • d) (g • b) hd hb, realBracket (g • c) (g • b) hc hb,
        realBracket (g • d) (g • a) hd ha, mul_zero, zero_mul, add_zero, neg_zero]
    have u := mt (p025_l33 a b c d (tripleValid a h)).2.2.mp (not_or.mpr ⟨h.1.symm,k.symm⟩)
    obtain ⟨z,hz⟩ := ne_infty_iff_exists.mp u
    rw [← hz] at t
    change z.im = 0 at t
    exact ⟨z.re,hz.symm.trans (congrArg finPt (by apply Complex.ext <;> simp [t]))⟩
  · rintro ⟨r,hr⟩
    let g := TripleFrame b c d h
    obtain ⟨x,y,z⟩ := p025_l48 b c d h
    refine ⟨preReal g, p025_l56 g, ?_, ?_, ?_, ?_⟩ <;>
      simp only [preReal, mem_setOf, g, x, y, z, p025_l47 a, hr] <;>
      simp [realAxis, finPt]
abbrev RealRatioCircleCriterion := exercise_1_5_2

theorem exercise_1_5_4 (b c d : ℂ) (h : triple (finPt b) (finPt c) (finPt d)) :
    ∃ S, GeneralizedCircle S ∧ finPt b ∈ S ∧ finPt c ∈ S ∧ finPt d ∈ S ∧
      ∀ z : ℂ, finPt z ∈ S ↔ (((c-z)*(d-b)) * conj ((c-b)*(d-z))).im = 0 := by
  let g := TripleFrame (finPt b) (finPt c) (finPt d) h
  obtain ⟨x,y,w⟩ := p025_l48 _ _ _ h
  refine ⟨preReal g,p025_l56 g,?_,?_,?_,?_⟩
  · change g • finPt b ∈ realAxis; rw [show g • finPt b = _ from x]; rfl
  · change g • finPt c ∈ realAxis; rw [show g • finPt c = _ from y]; rfl
  · change g • finPt d ∈ realAxis; rw [show g • finPt d = _ from w]; trivial
  intro z
  change g • finPt z ∈ realAxis ↔ _
  rw [show g • finPt z = _ from p025_l47 _ _ _ _ h, p025_l06, ratioReal]
abbrev EquationThroughThreePoints := exercise_1_5_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01

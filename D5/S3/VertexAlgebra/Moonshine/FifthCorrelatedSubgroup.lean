/- GID: D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup
   generality: G
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.GroupTheory.SemidirectProduct]
   utility: none
   digest: The fifth correlated coordinate subgroup and its actual central-cover witnesses. -/

module

public import D5.S3.VertexAlgebra.Moonshine.ThreeBLocalCover
import all D5.S3.VertexAlgebra.Moonshine.ThreeBLocalCover
public import D5.S3.HomologicalAlgebra.CentralInflationObstruction
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Pi.Lemmas

/-! Omega original. The fifth correlated space is constructed in actual deleted
F₄ vectors, and its semidirect subgroup is pulled back through the actual local
cover. The commutator comparison and fourth powers are coordinate calculations.
Monster realization, Moonshine descent, and unequal cocycle evaluations are not
asserted. -/

set_option autoImplicit false

public section

noncomputable section

namespace D5.S3.VertexAlgebra.Moonshine.FifthCorrelatedSubgroup

open scoped BigOperators

open ThreeBLocalCover
open QuaternionFourierWitness (a transpose12)
open HomologicalAlgebra.CentralInflationObstruction

abbrev Word := V F4
abbrev QuotientCube := Fin 3 → Base F4
abbrev CoverCube := Fin 3 → Local3B

/-- The two diagonal generators of the retained fifth representative. -/
def u : Word := ⟨![0, 1, 1, omega4, omega4], by
  simp [QuaternionFourierWitness.deleted, Fin.sum_univ_succ,
    CharTwo.add_self_eq_zero, ← add_assoc]⟩

def v : Word := ⟨![1, 0, omega4, 1, omega4], by
  simp [QuaternionFourierWitness.deleted, Fin.sum_univ_succ]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero]⟩

private theorem pair_add (r s : F4) : pair (r + s) = pair r + pair s := by
  apply Subtype.ext
  funext j
  simp [pair, add_mul, smul_eq_mul]

private theorem pair_smul (r s : F4) : pair (r * s) = r • pair s := by
  apply Subtype.ext
  funext j
  simp [pair, smul_eq_mul, mul_assoc]

private theorem pair_zero : pair (0 : F4) = 0 := by
  apply Subtype.ext
  funext j
  simp [pair]

/-- Correlation: a common vector in span(u,v), with pair coefficients summing to zero. -/
def correlatedSpace : Submodule F4 (Fin 3 → Word) where
  carrier := {w | ∃ α β : F4, ∃ m : Fin 3 → F4,
    (∑ i, m i) = 0 ∧ ∀ i, w i = α • u + β • v + pair (m i)}
  zero_mem' := by
    refine ⟨0, 0, 0, by simp, ?_⟩
    intro i
    simp [pair_zero]
  add_mem' := by
    rintro w w' ⟨α, β, m, hm, hw⟩ ⟨α', β', m', hm', hw'⟩
    refine ⟨α + α', β + β', m + m', ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hm, hm', add_zero]
    · intro i
      simp only [Pi.add_apply, hw, hw', add_smul, pair_add]
      abel
  smul_mem' := by
    rintro r w ⟨α, β, m, hm, hw⟩
    refine ⟨r * α, r * β, r • m, ?_, ?_⟩
    · change ∑ i, r * m i = 0
      rw [← Finset.mul_sum, hm, mul_zero]
    · intro i
      simp [hw, smul_add, mul_smul, pair_smul, Pi.smul_apply, smul_eq_mul]

/-- The even parity plane acting simultaneously in the three coordinates. -/
def evenPlane : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {e | ∑ i, e i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro e r he hr
    change ∑ i, (e i + r i) = 0
    rw [Finset.sum_add_distrib, he, hr, add_zero]
  smul_mem' := by
    intro r e he
    change ∑ i, r * e i = 0
    rw [← Finset.mul_sum, he, mul_zero]

private theorem common_ell (α β m : F4) :
    ell (α • u + β • v + pair m) = α + β := by
  simp [ell, u, v, pair, a, smul_eq_mul]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero]

private theorem binary_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A swap moves a word precisely by its common first-pair difference. -/
theorem moved_pair (e : ZMod 2) (w : Word) :
    act e w = w + pair (algebraMap (ZMod 2) F4 e * ell w) := by
  have : CharP F4 2 := inferInstance
  rcases binary_cases e with rfl | rfl
  · simp [act, pair_zero]
  · apply Subtype.ext
    funext j
    fin_cases j <;> simp [act, ThreeBLocalCover.trans, transpose12, pair, ell, a, smul_eq_mul] <;>
      ring_nf <;> reduce_mod_char!

/-- Even simultaneous swaps preserve the correlated space, with explicit new coefficients. -/
theorem even_action_preserves (e : Fin 3 → ZMod 2) (he : e ∈ evenPlane)
    (w : Fin 3 → Word) (hw : w ∈ correlatedSpace) :
    (fun i => act (e i) (w i)) ∈ correlatedSpace := by
  obtain ⟨α, β, m, hm, hw⟩ := hw
  refine ⟨α, β, fun i => m i + algebraMap (ZMod 2) F4 (e i) * (α + β), ?_, ?_⟩
  · change ∑ i, e i = 0 at he
    rw [Finset.sum_add_distrib, hm, zero_add, ← Finset.sum_mul, ← map_sum, he,
      map_zero, zero_mul]
  · intro i
    change act (e i) (w i) = α • u + β • v +
      pair (m i + algebraMap (ZMod 2) F4 (e i) * (α + β))
    rw [moved_pair, hw i, common_ell, pair_add]
    abel

/-- Construct a label of the genuine local vector-parity group. -/
def label (w : Word) (e : ZMod 2) : Base F4 :=
  ⟨Multiplicative.ofAdd w, Multiplicative.ofAdd e⟩

private theorem vec_mul (g h : Base F4) :
    vec (g * h) = vec g + act (parity g) (vec h) := by
  unfold vec act parity
  simp only [SemidirectProduct.mul_left, toAdd_mul]
  congr 1
  change ((if g.right.toAdd = 0 then (1 : MulAut _) else transAut) h.left).toAdd = _
  split <;> rfl

private theorem neg_word (w : Word) : -w = w := by
  apply Subtype.ext
  funext j
  exact CharTwo.neg_eq _

private theorem vec_inv (g : Base F4) : vec g⁻¹ = act (parity g) (vec g) := by
  unfold vec parity act
  simp only [SemidirectProduct.inv_left]
  change ((if -g.right.toAdd = 0 then (1 : MulAut _) else transAut)
    g.left⁻¹).toAdd = _
  rw [CharTwo.neg_eq]
  split
  · simp_all [transAut, neg_word]
  · simp_all [transAut, neg_word]
    rfl

/-- The actual correlated subgroup of the cube of vector-parity groups. -/
def D : Subgroup QuotientCube where
  carrier := {g | (fun i => vec (g i)) ∈ correlatedSpace ∧
    (fun i => parity (g i)) ∈ evenPlane}
  one_mem' := by
    constructor
    · have hz : (fun i : Fin 3 => vec ((1 : QuotientCube) i)) = 0 := by
        funext i
        simp [vec]
      rw [hz]
      exact correlatedSpace.zero_mem
    · have hz : (fun i : Fin 3 => parity ((1 : QuotientCube) i)) = 0 := by
        funext i
        simp [parity]
      rw [hz]
      exact evenPlane.zero_mem
  mul_mem' := by
    intro g h hg hh
    constructor
    · have hv : (fun i => vec ((g * h) i)) =
          (fun i => vec (g i)) + (fun i => act (parity (g i)) (vec (h i))) := by
        funext i
        simp only [Pi.mul_apply, Pi.add_apply]
        exact vec_mul _ _
      rw [hv]
      exact correlatedSpace.add_mem hg.1 (even_action_preserves _ hg.2 _ hh.1)
    · exact evenPlane.add_mem hg.2 hh.2
  inv_mem' := by
    intro g hg
    constructor
    · simpa only [Pi.inv_apply, vec_inv] using even_action_preserves _ hg.2 _ hg.1
    · change (fun i => -parity (g i)) ∈ evenPlane
      simpa only [CharTwo.neg_eq] using hg.2

/-- Product of the existing local central-cover projections. -/
def pi3 : CoverCube →* QuotientCube := MonoidHom.piMap fun _ => vectorParity omega4

/-- The full preimage, with the group structure inherited from the actual cover cube. -/
def S : Subgroup CoverCube := D.comap pi3

/-- The actual preimage projection. -/
def q : S →* D where
  toFun g := ⟨pi3 g.val, g.property⟩
  map_one' := Subtype.ext (map_one pi3)
  map_mul' g h := Subtype.ext (map_mul pi3 g.val h.val)

/-- Every correlated quotient label has its coordinatewise zero-center lift. -/
theorem q_surjective : Function.Surjective q := by
  intro d
  refine ⟨⟨fun i => ⟨0, 0, d.val i⟩, d.property⟩, ?_⟩
  rfl

/-- Centrality and exponent two hold in the actual preimage, not in an assumed extension. -/
theorem kernel_properties (k : S) (hk : q k = 1) :
    (∀ g : S, k * g = g * k) ∧ k * k = 1 := by
  have hi (i : Fin 3) : vectorParity omega4 (k.val i) = 1 :=
    congrFun (congrArg Subtype.val hk) i
  constructor
  · intro g
    apply Subtype.ext
    funext i
    exact ((vectorParity_kernel omega4 (k.val i)).2 (hi i)).1 (g.val i)
  · apply Subtype.ext
    funext i
    exact ((vectorParity_kernel omega4 (k.val i)).2 (hi i)).2

/-- The two quotient words; the second adds ωa in coordinates zero and two. -/
def witnessWord (t : Bool) : Fin 3 → Word :=
  if t then ![u + pair omega4, u, u + pair omega4] else ![u, u, u]

def witnessParity : Fin 3 → ZMod 2 := ![1, 1, 0]

private theorem witness_mem (t : Bool) :
    (fun i => label (witnessWord t i) (witnessParity i)) ∈ D := by
  constructor
  · refine ⟨1, 0, if t then ![omega4, 0, omega4] else 0, ?_, ?_⟩
    · cases t <;> simp [Fin.sum_univ_succ, CharTwo.add_self_eq_zero]
    · intro i
      cases t <;> fin_cases i <;> simp [vec, label, witnessWord, pair_zero]
  · change ∑ i, witnessParity i = 0
    simp [witnessParity, Fin.sum_univ_succ, CharTwo.add_self_eq_zero]

/-- The two elements in the constructed subgroup D. -/
def witness (t : Bool) : D :=
  ⟨fun i => label (witnessWord t i) (witnessParity i), witness_mem t⟩

abbrev d : D := witness false
abbrev d' : D := witness true

/-- The common fourth power in the ambient cube is explicitly nontrivial. -/
def commonFourth : CoverCube := ![central omega4 1 0, central omega4 1 0, 1]

/-- All central choices of lifts have the same actual fourth power. -/
theorem arbitrary_lift_fourth (t : Bool) (g : CoverCube)
    (hg : pi3 g = (witness t).val) : g ^ 4 = commonFourth := by
  have hshift (m : F4) : ell (u + pair m) = 1 := by
    simpa only [one_smul, zero_smul, add_zero] using common_ell 1 0 m
  have hu : ell u = 1 := by simpa only [pair_zero, add_zero] using hshift 0
  have hw (j : Fin 3) : ell (witnessWord t j) = 1 := by
    cases t <;> fin_cases j <;> simp [witnessWord, hu, hshift]
  funext i
  change g i ^ 4 = commonFourth i
  rw [local_fourth_power]
  have hi : (g i).base = label (witnessWord t i) (witnessParity i) := congrFun hg i
  rw [hi]
  simp only [label, parity, vec]
  fin_cases i <;> simp [witnessParity, commonFourth, hw] <;> rfl

/-- The ambient common fourth power is a nonidentity involution over the identity label. -/
theorem common_fourth_properties :
    commonFourth ≠ 1 ∧ commonFourth * commonFourth = 1 ∧ pi3 commonFourth = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun g : CoverCube => (g 0).z) h
    exact one_ne_zero hz
  · funext i
    fin_cases i
    · exact ((vectorParity_kernel omega4 (central omega4 1 0)).2 rfl).2
    · exact ((vectorParity_kernel omega4 (central omega4 1 0)).2 rfl).2
    · exact one_mul _
  · funext i
    fin_cases i <;> rfl

/-- Diagonal ωu and the even swap 101, both genuine elements of D. -/
def diagonal : D := ⟨fun _ => label (omega4 • u) 0, by
  constructor
  · refine ⟨omega4, 0, 0, by simp, ?_⟩
    intro i
    simp [label, vec, pair_zero]
  · exact evenPlane.zero_mem⟩

def swap101 : D := ⟨fun i => label 0 (![1, 0, 1] i), by
  constructor
  · exact correlatedSpace.zero_mem
  · change ∑ i, (![1, 0, 1] : Fin 3 → ZMod 2) i = 0
    simp [Fin.sum_univ_succ, CharTwo.add_self_eq_zero]⟩

private theorem label_mul (w w' : Word) (e r : ZMod 2) :
    label w e * label w' r = label (w + act e w') (e + r) := by
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd (vec_mul _ _)
  · rfl

private theorem label_inv (w : Word) (e : ZMod 2) :
    (label w e)⁻¹ = label (act e w) e := by
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd (vec_inv _)
  · exact congrArg Multiplicative.ofAdd (CharTwo.neg_eq e)

/-- Both quotient witnesses square to the same pair word. -/
theorem quotient_square (t : Bool) :
    (witness t ^ 2).val = fun i => label (![pair 1, pair 1, 0] i) 0 := by
  have : CharP F4 2 := inferInstance
  funext i
  change (label (witnessWord t i) (witnessParity i)) ^ 2 = _
  rw [pow_two, label_mul]
  cases t <;> fin_cases i <;> apply SemidirectProduct.ext
  all_goals try { rfl }
  all_goals apply congrArg Multiplicative.ofAdd
  all_goals apply Subtype.ext
  all_goals funext j
  all_goals fin_cases j <;>
    simp [witnessWord, witnessParity, act, ThreeBLocalCover.trans, transpose12, u, pair, a,
      smul_eq_mul] <;> ring_nf <;> reduce_mod_char!

/-- The ratio is the explicit commutator [diag(ωu), (0,101)] in D. -/
theorem witness_commutator :
    d' * d⁻¹ = diagonal * swap101 * diagonal⁻¹ * swap101⁻¹ := by
  have : CharP F4 2 := inferInstance
  apply Subtype.ext
  funext i
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
    d, d', witness, diagonal, swap101]
  change label (witnessWord true i) (witnessParity i) *
      (label (witnessWord false i) (witnessParity i))⁻¹ =
    label (omega4 • u) 0 * label 0 (![1, 0, 1] i) *
      (label (omega4 • u) 0)⁻¹ * (label 0 (![1, 0, 1] i))⁻¹
  simp only [label_inv, label_mul]
  fin_cases i <;> apply SemidirectProduct.ext
  all_goals try { rfl }
  all_goals apply congrArg Multiplicative.ofAdd
  all_goals apply Subtype.ext
  all_goals funext j
  all_goals fin_cases j <;>
    simp [witnessWord, witnessParity, act, ThreeBLocalCover.trans, transpose12, u, pair, a,
      smul_eq_mul] <;> ring_nf <;> reduce_mod_char!

/-- The quotient witnesses have equal values under every binary character.
The calculation in fact works for every character to a commutative group. -/
theorem same_binary {M : Type} [AddCommGroup M] : SameBinaryValue (M := M) d d' := by
  intro χ _
  have h := congrArg χ witness_commutator
  simp only [map_mul, map_inv] at h
  have hc : χ diagonal * χ swap101 * (χ diagonal)⁻¹ * (χ swap101)⁻¹ = 1 := by
    simp
  rw [hc] at h
  exact (mul_inv_eq_one.mp h).symm

/-- Every surjective partial preimage has lifts with the same ambient fourth power.
No assumption that the partial preimage contains the whole central kernel is needed. -/
theorem partial_preimage_lifts (R : Subgroup S)
    (hR : Function.Surjective (q.comp R.subtype)) :
    ∃ x y : R, q x.val = d ∧ q y.val = d' ∧
      x ^ 4 = y ^ 4 ∧ (x.val ^ 4).val = commonFourth ∧
      (q.comp R.subtype) (x ^ 4) = 1 := by
  obtain ⟨x, hx⟩ := hR d
  obtain ⟨y, hy⟩ := hR d'
  have fx := arbitrary_lift_fourth false x.val.val (congrArg Subtype.val hx)
  have fy := arbitrary_lift_fourth true y.val.val (congrArg Subtype.val hy)
  refine ⟨x, y, hx, hy, Subtype.ext (Subtype.ext (fx.trans fy.symm)), fx, ?_⟩
  apply Subtype.ext
  change pi3 (x.val ^ 4).val = 1
  rw [Subgroup.coe_pow, fx]
  exact common_fourth_properties.2.2

open CategoryTheory groupCohomology

/-- Unequal evaluations of an actual normalized cocycle obstruct inflation on
any surjective partial preimage of this concrete correlated subgroup. -/
theorem partial_preimage_nonvanishing {M : Type} [AddCommGroup M]
    (R : Subgroup S) (hR : Function.Surjective (q.comp R.subtype))
    (z : cocycles (Rep.trivial ℤ D M) 3)
    (hn : IsNormalized (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c]))
    (hne : cyclicEvaluation (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c])
        d 4 ≠
      cyclicEvaluation (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c])
        d' 4) :
    groupCohomology.map (q.comp R.subtype) (𝟙 (Rep.trivial ℤ R M)) 3
      (π (Rep.trivial ℤ D M) 3 z) ≠ 0 := by
  obtain ⟨x, y, hx, hy, hxy, _, hp⟩ := partial_preimage_lifts R hR
  have hc (k : R) (hk : (q.comp R.subtype) k = 1) (g : R) : k * g = g * k :=
    Subtype.ext ((kernel_properties k.val hk).1 g.val)
  have ht (k : R) (hk : (q.comp R.subtype) k = 1) : k * k = 1 :=
    Subtype.ext ((kernel_properties k.val hk).2)
  apply inflated_class_ne_zero (q.comp R.subtype) hR hc ht z hn x y hp hxy
  · change SameBinaryValue (M := M) (q x.val) (q y.val)
    rw [hx, hy]
    exact same_binary
  · change cyclicEvaluation _ (q x.val) 4 ≠ cyclicEvaluation _ (q y.val) 4
    rw [hx, hy]
    exact hne

#print axioms q_surjective
#print axioms quotient_square
#print axioms common_fourth_properties
#print axioms even_action_preserves
#print axioms arbitrary_lift_fourth
#print axioms witness_commutator
#print axioms partial_preimage_lifts
#print axioms partial_preimage_nonvanishing

end D5.S3.VertexAlgebra.Moonshine.FifthCorrelatedSubgroup

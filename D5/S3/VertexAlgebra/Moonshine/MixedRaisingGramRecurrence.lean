/- GID: D5/S3/VertexAlgebra/Moonshine/MixedRaisingGramRecurrence
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Mixed raising Gram recurrence from ordinary Borcherds and low Ward products. -/

import D5.S3.VertexAlgebra.Moonshine.WeightFourChargeCorrection

/-! Omega original.

For real weight-three primaries `a,b`, the full mode maps on `Q = P₄`
have Gram blocks `Fₙ(a,b) = Aₐ,ₙ† Aᵦ,ₙ`. The targets are the full weight
`6-n` spaces, rather than their primary summands. Their coordinate maps,
the signed adjoints and the low c=72 Ward products are explicit inputs.
The states `a,b` range over `P`, independently of the chosen charge lines.
The signed adjoint assumptions specify the real-field convention; they
are not asserted for arbitrary complex fields without conjugation.

The ordinary Borcherds splits at `(p,q,r) = (-1,5,0), (0,4,0), (1,3,0)`
cancel the two unknown low iterates. The negative split is truncated using
the actual vanishing states `bⱼa = 0` for `j ≥ 6`, not by pretending its
binomial coefficients have finite support. The mode-three lowering path
at `p=1` contributes the crossed operator `Cᵦ Cₐ†`. The mode-two product
retains the actual cubic primary `β = B(a,b)`, including when nonzero.

Mathematical source: quartet-frontier/beyond-endpoint-ope/proof.txt,
sections 1--3, in the conditional order-23 c=72 Moonshine programme.
proof_shape: content. The mixed Borcherds differences remove the first two
iterates and retain both the crossed contraction and the cubic primary action.
admission_basis: escape-witness. The live weight-one raising channel recovers
the crossed contraction from the actual third-mode lowering map.
This is a necessary identity under the displayed analytic inputs, not
an existence or nonexistence result for an extremal VOA. No descendant
Gram resolution at weights seven or eight is assumed or constructed.
Source-bound escape registration is unfinished; the owning target is
https://github.com/the-omega-institute/trureturing-requests/issues/1240#issuecomment-7359359575.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Moonshine.MixedRaisingGramRecurrence

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open StateField.BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open WeightFourChargeCorrection (WeightFourData)
open scoped BigOperators VertexOperator

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
variable {F : StateFieldVertexAlgebra V} {B : WeightFourData F P Q}

local notation "μ" => modesOfStateField F.stateField

/-- The full target at mode `n` has weight `6-n`. Only `n=-1,0,1` is used.
`raw_lands` preserves the entire actual state in these coordinates. In
particular it makes no projection to the weight-six or weight-seven primaries. -/
structure RaisingData (B : WeightFourData F P Q) (H : ℤ → Type*)
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, FiniteDimensional ℂ (H n)] where
  incl : ∀ n, H n →ₗ[ℂ] V
  proj : ∀ n, V →ₗ[ℂ] H n
  raw_lands : ∀ n, (n = -1 ∨ n = 0 ∨ n = 1) → ∀ b q,
    incl n (proj n (μ n (B.weightThreeIncl b) (B.primaryIncl q))) =
      μ n (B.weightThreeIncl b) (B.primaryIncl q)

/-- Actual low products in the order `(b,a)`, with `β = B(a,b)`.
The inner product normalization and cubic sign are visible in the state
equalities. The last two fields are the translation Ward law and weight-four
eigenvalue; neither is a mixed commutator or a Gram recurrence. -/
structure LowWard (B : WeightFourData F P Q) (a b β : P) (ω : V) : Prop where
  two : μ 2 (B.weightThreeIncl b) (B.weightThreeIncl a) =
    -B.weightThreeIncl β - (inner ℂ a b / 24) • F.translation ω
  three : μ 3 (B.weightThreeIncl b) (B.weightThreeIncl a) =
    -(inner ℂ a b / 12) • ω
  four : μ 4 (B.weightThreeIncl b) (B.weightThreeIncl a) = 0
  five : μ 5 (B.weightThreeIncl b) (B.weightThreeIncl a) =
    -inner ℂ a b • F.vacuum
  tail : ∀ j : ℕ, 6 ≤ j → μ (j : ℤ) (B.weightThreeIncl b) (B.weightThreeIncl a) = 0
  translation : ∀ x : V,
    μ 2 (F.translation ω) x = -(2 : ℂ) • μ 1 ω x
  weight_four : ∀ q : Q, μ 1 ω (B.primaryIncl q) = (4 : ℂ) • B.primaryIncl q

variable {H : ℤ → Type*}
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  [∀ n, FiniteDimensional ℂ (H n)]

namespace RaisingData

variable (C : RaisingData B H)

/-- The entire ordinary mode product on the entire supplied primary space. -/
def raw (n : ℤ) (a : P) : Q →ₗ[ℂ] H n :=
  ((C.proj n).comp (μ n (B.weightThreeIncl a))).comp B.primaryIncl

def gram (n : ℤ) (a b : P) : Module.End ℂ Q :=
  (C.raw n a).adjoint.comp (C.raw n b)

/-- `Cₐ` is defined from the actual mode-one product. -/
def product (B : WeightFourData F P Q) (a : P) : P →ₗ[ℂ] Q :=
  (B.primaryProj.comp (μ 1 (B.weightThreeIncl a))).comp B.weightThreeIncl

/-- The crossed contraction keeps the order `Cᵦ Cₐ†`. -/
def crossed (B : WeightFourData F P Q) (a b : P) : Module.End ℂ Q :=
  (product B b).comp (product B a).adjoint

/-- The compressed mode-two action of the actual cubic primary state. -/
def cubic (B : WeightFourData F P Q) (β : P) : Module.End ℂ Q :=
  (B.primaryProj.comp (μ 2 (B.weightThreeIncl β))).comp B.primaryIncl

/-- One-sided radial data suffice: signed adjoints for the first field,
annihilation of its modes four and five, and its full mode-three lowering
map. The lowering map is retained, rather than declared zero at `n=1`. -/
structure Radial (a : P) : Prop where
  adjoint : ∀ n, (n = -1 ∨ n = 0 ∨ n = 1) → ∀ h : H n,
    (C.raw n a).adjoint h =
      -B.primaryProj (μ (4 - n) (B.weightThreeIncl a) (C.incl n h))
  fourth_killed : ∀ q, μ 4 (B.weightThreeIncl a) (B.primaryIncl q) = 0
  fifth_killed : ∀ q, μ 5 (B.weightThreeIncl a) (B.primaryIncl q) = 0
  lowering : ∀ q, μ 3 (B.weightThreeIncl a) (B.primaryIncl q) =
    -B.weightThreeIncl ((product B a).adjoint q)

private def commutator (p : ℤ) (a b x : V) : V :=
  μ p b (μ (4 - p) a x) - μ (4 - p) a (μ p b x)

/-- Even at negative `p`, the iterate has finite support because the actual
states in its tail vanish. The product side is supported at zero since `r=0`. -/
private theorem borcherds_split (a b x : V)
    (tail : ∀ j : ℕ, 6 ≤ j → μ (j : ℤ) b a = 0) (p : ℤ) :
    commutator (F := F) p a b x =
      ∑ j ∈ Finset.range 6, integerBinomial p j • μ (4 - (j : ℤ)) (μ j b a) x := by
  classical
  have h := (F.borcherds b a x p (4 - p) 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial p j •
      μ (p + (4 - p) - j) (μ (0 + j) b a) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 0 j) •
      (μ (p + 0 - j) b (μ (4 - p + j) a x) -
        epsilon 0 • μ (4 - p + 0 - j) a (μ (p + j) b x)) at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 6),
    finsum_eq_single _ 0] at h
  · simpa [commutator, integerBinomial, epsilon,
      show p + (4 - p) = 4 by omega] using h.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge => hj ?_)
    simp [tail j hge]

private theorem commutator_difference (a b x : V)
    (tail : ∀ j : ℕ, 6 ≤ j → μ (j : ℤ) b a = 0) :
    commutator (F := F) (-1) a b x - (2 : ℂ) • commutator (F := F) 0 a b x + commutator (F := F) 1 a b x =
      μ 2 (μ 2 b a) x - μ 1 (μ 3 b a) x +
        μ 0 (μ 4 b a) x - μ (-1) (μ 5 b a) x := by
  have hm := borcherds_split a b x tail (-1)
  have hz := borcherds_split a b x tail 0
  have hp := borcherds_split a b x tail 1
  have cm2 : Ring.choose (-1 : ℤ) 2 = 1 := by decide
  have cm3 : Ring.choose (-1 : ℤ) 3 = -1 := by decide
  have cm4 : Ring.choose (-1 : ℤ) 4 = 1 := by decide
  have cm5 : Ring.choose (-1 : ℤ) 5 = -1 := by decide
  have cp (j : ℕ) : Ring.choose (1 : ℤ) j = ((1 : ℕ).choose j : ℤ) :=
    Ring.choose_natCast 1 j
  have hp_tail (j : ℕ) (hj : 1 < j) : Ring.choose (1 : ℤ) j = 0 := by
    rw [cp, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]
  norm_num [Finset.sum_range_succ, integerBinomial, cm2, cm3, cm4, cm5,
    hp_tail 2 (by decide), hp_tail 3 (by decide), hp_tail 4 (by decide),
    hp_tail 5 (by decide)] at hm hz hp
  linear_combination (norm := module) hm - (2 : ℂ) • hz + hp

set_option backward.isDefEq.respectTransparency false in
private theorem vacuum_minus_one (x : V) : μ (-1) F.vacuum x = x := by
  classical
  change (VertexOperator.ncoeff (F.stateField F.vacuum) (-1 : ℤ)) x = x
  rw [F.vacuum_field, FieldNormalProduct.identityField, VertexOperator.ncoeff_of_coeff]
  simp

private theorem projected_ward_difference {a b β : P} {ω : V}
    (W : LowWard B a b β ω) (q : Q) :
    B.primaryProj (commutator (F := F) (-1) (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) -
      (2 : ℂ) • B.primaryProj (commutator (F := F) 0 (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) +
      B.primaryProj (commutator (F := F) 1 (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) =
      -cubic B β q + ((5 / 3 : ℂ) * inner ℂ a b) • q := by
  have h := congrArg B.primaryProj
    (commutator_difference (B.weightThreeIncl a) (B.weightThreeIncl b)
      (B.primaryIncl q) W.tail)
  have retract : B.primaryProj (B.primaryIncl q) = q :=
    LinearMap.congr_fun B.primary_retract q
  rw [W.two, W.three, W.four, W.five] at h
  simp only [map_add, map_sub, map_smul, map_neg, map_zero, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    W.translation, W.weight_four, vacuum_minus_one, retract] at h
  change _ = -(cubic B β q) - (inner ℂ a b / 24) • (-(2 : ℂ) • ((4 : ℂ) • q)) -
    (-(inner ℂ a b / 12) • ((4 : ℂ) • q)) + 0 - (-inner ℂ a b • q) at h
  linear_combination (norm := module) h

private theorem gram_as_mode {a b : P} (R : C.Radial a) (n : ℤ)
    (hn : n = -1 ∨ n = 0 ∨ n = 1) (q : Q) :
    C.gram n a b q =
      -B.primaryProj (μ (4 - n) (B.weightThreeIncl a)
        (μ n (B.weightThreeIncl b) (B.primaryIncl q))) := by
  change (C.raw n a).adjoint (C.raw n b q) = _
  rw [R.adjoint n hn]
  change -B.primaryProj (μ (4 - n) (B.weightThreeIncl a)
    (C.incl n (C.proj n (μ n (B.weightThreeIncl b) (B.primaryIncl q))))) = _
  rw [C.raw_lands n hn]

/-- The true mixed `n=-1` recurrence on the entire primary space `Q`.
The hypotheses contain only actual state products, full mode coordinates,
signed adjoints and low Ward laws. In particular `β` is unrestricted and
the crossed term is not replaced by the uncrossed positive Gram kernel. -/
theorem mixed_raising_gram_neg_one (a b β : P) (ω : V)
    (W : LowWard B a b β ω) (R : C.Radial a) :
    C.gram (-1) a b =
      (2 : ℂ) • C.gram 0 a b - C.gram 1 a b + crossed B a b - cubic B β +
        ((5 / 3 : ℂ) * inner ℂ a b) • LinearMap.id := by
  have negative (q : Q) :
      B.primaryProj (commutator (F := F) (-1) (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) = C.gram (-1) a b q := by
    rw [C.gram_as_mode R (-1) (Or.inl rfl)]
    simp [commutator, R.fifth_killed]
  have zero (q : Q) :
      B.primaryProj (commutator (F := F) 0 (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) = C.gram 0 a b q := by
    rw [C.gram_as_mode R 0 (Or.inr (Or.inl rfl))]
    simp [commutator, R.fourth_killed]
  have one (q : Q) :
      B.primaryProj (commutator (F := F) 1 (B.weightThreeIncl a) (B.weightThreeIncl b)
        (B.primaryIncl q)) = C.gram 1 a b q - crossed B a b q := by
    rw [C.gram_as_mode R 1 (Or.inr (Or.inr rfl))]
    simp only [commutator, show (4 : ℤ) - 1 = 3 by norm_num,
      R.lowering, map_sub, map_neg]
    change -(crossed B a b q) - _ = -_ - crossed B a b q
    abel
  ext q
  have h := projected_ward_difference W q
  rw [negative, zero, one] at h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  linear_combination (norm := module) h

#print axioms mixed_raising_gram_neg_one

end RaisingData

end

end D5.S3.VertexAlgebra.Moonshine.MixedRaisingGramRecurrence

/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectBlockAssembly
   generality: I
   mirror-B: none(waiver:Parameterized checking and soundness consumed on the actual input by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; instance=D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticLiterals.directData
   digest: Checking and soundness on the named actual input for the same complex four-qubit moment theorem. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectResidualInt
import D5.S3.Quantum.Algebra.Pauli.DirectGram.PauliQuarticExpansion
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H4
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K4
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
Source assembly for issue 48369; a successful kernel build is still pending.

The mathematical assembly below proves the full coefficient evaluation from
finite signed-block-map and integer-residual certificates. No proposition
about arbitrary complex coefficients is used as a certificate hypothesis.
The literal instances of the finite Boolean checks remain kernel obligations.
The generic assembly and literal checks still require authorized kernel acceptance.
-/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix

namespace PauliDirectGramDraft.DirectBlockAssembly


/-- Exactly 256 XOR codes per sector, with representative rows in native order. -/
structure BlockCoordinates (α : Type*) where
  gram : ℕ → Quartic.ExactGram
  row : (k : Fin 256) → Fin (gram k.val).dimension → α
  code : α → ℕ
  location : α → Quartic.SignedLocation
  sign : (k : Fin 256) → Fin (gram k.val).dimension → ℤ

abbrev BlockCoordinates.Rows {α : Type*} (B : BlockCoordinates α) :=
  Sigma (fun k : Fin 256 => Fin (B.gram k.val).dimension)

def BlockCoordinates.rowIndex {α : Type*} (B : BlockCoordinates α)
    (i : B.Rows) : α := B.row i.1 i.2

/-- A finite partition and signed inverse lookup, rather than a positivity assumption. -/
structure SoundBlockCoordinates {α : Type*} (B : BlockCoordinates α) : Prop where
  code_row : ∀ k i, B.code (B.row k i) = k.val
  position_row : ∀ k i, (B.location (B.row k i)).localIndex = i.val
  sign_row : ∀ k i, (B.location (B.row k i)).sign = B.sign k i
  sign_unit : ∀ k i, B.sign k i = 1 ∨ B.sign k i = -1
  covers : ∀ a, ∃ k i, B.row k i = a

theorem SoundBlockCoordinates.bijective {α : Type*} {B : BlockCoordinates α}
    (h : SoundBlockCoordinates B) : Function.Bijective B.rowIndex := by
  constructor
  · rintro ⟨k,i⟩ ⟨l,j⟩ he
    have hk : k = l := by
      apply Fin.ext
      have hc := congrArg B.code he
      simpa only [BlockCoordinates.rowIndex,h.code_row] using hc
    subst l
    have hi : i = j := by
      apply Fin.ext
      have hp := congrArg (fun a => (B.location a).localIndex) he
      simpa only [BlockCoordinates.rowIndex,h.position_row] using hp
    subst j
    rfl
  · intro a
    obtain ⟨k,i,hi⟩ := h.covers a
    exact ⟨⟨k,i⟩,hi⟩

theorem sum_rows {α A : Type*} [Fintype α] [AddCommMonoid A]
    {B : BlockCoordinates α} (h : SoundBlockCoordinates B) (f : α → A) :
    (∑ a, f a) = ∑ k, ∑ i, f (B.row k i) := by
  classical
  let e : B.Rows ≃ α := Equiv.ofBijective B.rowIndex h.bijective
  rw [← e.sum_comp f, Fintype.sum_sigma]
  rfl

def BlockCoordinates.matrix {α : Type*} (B : BlockCoordinates α) (k : Fin 256) :
    Matrix (Fin (B.gram k.val).dimension) (Fin (B.gram k.val).dimension) ℚ :=
  fun i j => (B.gram k.val).entry i.val j.val

/-- This is precisely the signed entry lookup used by the raw H and K tables. -/
def BlockCoordinates.fullEntry {α : Type*} (B : BlockCoordinates α) (a b : α) : ℚ :=
  if B.code a = B.code b then
    (((B.location a).sign * (B.location b).sign : ℤ) : ℚ) *
      (B.gram (B.code a)).entry
        (B.location a).localIndex (B.location b).localIndex
  else 0

def BlockCoordinates.vector {α : Type*} (B : BlockCoordinates α)
    (v : α → ℂ) (k : Fin 256) (i : Fin (B.gram k.val).dimension) : ℂ :=
  (B.sign k i : ℂ) * v (B.row k i)

theorem fullEntry_same_block {α : Type*} {B : BlockCoordinates α}
    (h : SoundBlockCoordinates B) (k : Fin 256)
    (i j : Fin (B.gram k.val).dimension) :
    B.fullEntry (B.row k i) (B.row k j) =
      ((B.sign k i * B.sign k j : ℤ) : ℚ) * B.matrix k i j := by
  simp only [BlockCoordinates.fullEntry,h.code_row,h.position_row,h.sign_row,
    ite_true,BlockCoordinates.matrix]

theorem fullEntry_different_blocks {α : Type*} {B : BlockCoordinates α}
    (h : SoundBlockCoordinates B) (k l : Fin 256) (hkl : k ≠ l)
    (i : Fin (B.gram k.val).dimension) (j : Fin (B.gram l.val).dimension) :
    B.fullEntry (B.row k i) (B.row l j) = 0 := by
  have hv : k.val ≠ l.val := fun he => hkl (Fin.ext he)
  simp only [BlockCoordinates.fullEntry,h.code_row,ite_eq_right hv]

private theorem signed_term {α : Type*} {B : BlockCoordinates α}
    (h : SoundBlockCoordinates B) (v : α → ℂ) (k : Fin 256)
    (i j : Fin (B.gram k.val).dimension) :
    conj (v (B.row k i)) *
        (B.fullEntry (B.row k i) (B.row k j) : ℂ) * v (B.row k j) =
      conj (B.vector v k i) * (B.matrix k i j : ℂ) * B.vector v k j := by
  rw [fullEntry_same_block h]
  simp only [BlockCoordinates.vector,Rat.cast_mul,Rat.cast_intCast,
    Int.cast_mul,map_mul,map_intCast]
  ring

/-- All cross-code terms vanish, so the full quadratic form is the sum of its
256 signed representative forms. Repeated representative numbers are allowed. -/
theorem complexQuadratic_blocks {α : Type*} [Fintype α]
    {B : BlockCoordinates α} (h : SoundBlockCoordinates B) (v : α → ℂ) :
    complexQuadratic B.fullEntry v =
      ∑ k : Fin 256, complexQuadratic (B.matrix k) (B.vector v k) := by
  classical
  have hinner (k : Fin 256) (i : Fin (B.gram k.val).dimension) :
      (∑ a, conj (v (B.row k i)) * (B.fullEntry (B.row k i) a : ℂ) * v a) =
        ∑ j, conj (B.vector v k i) * (B.matrix k i j : ℂ) * B.vector v k j := by
    rw [sum_rows h]
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_congr rfl
      intro j _
      exact signed_term h v k i j
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro j _
      rw [fullEntry_different_blocks h k l (Ne.symm hl)]
      simp
    · simp
  unfold complexQuadratic
  rw [sum_rows h]
  simp_rw [hinner]
  simp only [Complex.re_sum]

theorem block_vector_normSq {α : Type*} {B : BlockCoordinates α}
    (h : SoundBlockCoordinates B) (v : α → ℂ) (k : Fin 256)
    (i : Fin (B.gram k.val).dimension) :
    Complex.normSq (B.vector v k i) = Complex.normSq (v (B.row k i)) := by
  rcases h.sign_unit k i with hs | hs <;>
    simp [BlockCoordinates.vector,hs]

/-- Every original coordinate occurs exactly once; signs do not change its norm. -/
theorem block_normSq_sum {α : Type*} [Fintype α]
    {B : BlockCoordinates α} (h : SoundBlockCoordinates B) (v : α → ℂ) :
    (∑ k, ∑ i, Complex.normSq (B.vector v k i)) = ∑ a, Complex.normSq (v a) := by
  rw [sum_rows h (fun a => Complex.normSq (v a))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  exact block_vector_normSq h v k i

def holoCoordinates (D : Quartic.DirectQuarticRaw) : BlockCoordinates Quartic.Pair where
  gram k := D.holoGrams[D.holoMaps[k]!.representative]!
  row k i := (D.decodePair D.holoMaps[k.val]!.pairNumbers[i.val]!).getD (Quartic.sortPair 0 0)
  code := D.pairXor
  location p := D.holoLocations[Quartic.pairNumber p]!
  sign k i := D.holoMaps[k.val]!.signs[i.val]!

def mixedCoordinates (D : Quartic.DirectQuarticRaw) :
    BlockCoordinates (Quartic.CoeffIndex × Quartic.CoeffIndex) where
  gram k := D.mixedGrams[D.mixedMaps[k]!.representative]!
  row k i :=
    let p := D.mixedMaps[k.val]!.pairNumbers[i.val]!
    (Fin.ofNat 67 (p / 67),Fin.ofNat 67 (p % 67))
  code p := D.orderedXor p.1 p.2
  location p := D.mixedLocations[Quartic.orderedPairNumber p.1 p.2]!
  sign k i := D.mixedMaps[k.val]!.signs[i.val]!

@[simp] theorem holo_fullEntry (D : Quartic.DirectQuarticRaw) (p q : Quartic.Pair) :
    (holoCoordinates D).fullEntry p q = D.H p q := rfl

@[simp] theorem mixed_fullEntry (D : Quartic.DirectQuarticRaw)
    (p q : Quartic.CoeffIndex × Quartic.CoeffIndex) :
    (mixedCoordinates D).fullEntry p q = D.K p.1 p.2 q.1 q.2 := rfl

/-- Explicit extent checks prevent default out-of-array values from standing
in for any of the 512 maps, ten representatives or inverse locations. -/
def RawShape (D : Quartic.DirectQuarticRaw) : Prop :=
  D.holoGrams.size = 5 ∧ D.mixedGrams.size = 5 ∧
  D.holoMaps.size = 256 ∧ D.mixedMaps.size = 256 ∧
  D.holoLocations.size = 2278 ∧ D.mixedLocations.size = 4489 ∧
  D.sortedPairs.size = 2278 ∧
  (∀ r : Fin 5,
    0 < D.holoGrams[r.val]!.denominator ∧
    D.holoGrams[r.val]!.numerators.size = D.holoGrams[r.val]!.dimension ^ 2 ∧
    0 < D.mixedGrams[r.val]!.denominator ∧
    D.mixedGrams[r.val]!.numerators.size = D.mixedGrams[r.val]!.dimension ^ 2) ∧
  (∀ k : Fin 256,
    D.holoMaps[k.val]!.representative < 5 ∧
    D.holoMaps[k.val]!.signs.size = D.holoMaps[k.val]!.pairNumbers.size ∧
    D.holoMaps[k.val]!.pairNumbers.size = ((holoCoordinates D).gram k.val).dimension) ∧
  (∀ k : Fin 256,
    D.mixedMaps[k.val]!.representative < 5 ∧
    D.mixedMaps[k.val]!.signs.size = D.mixedMaps[k.val]!.pairNumbers.size ∧
    D.mixedMaps[k.val]!.pairNumbers.size = ((mixedCoordinates D).gram k.val).dimension)

instance (D : Quartic.DirectQuarticRaw) : Decidable (RawShape D) := by
  unfold RawShape
  infer_instance

def HoloRowSound (D : Quartic.DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((holoCoordinates D).gram k.val).dimension) : Prop :=
  let B := holoCoordinates D
  let p := B.row k i
  D.decodePair D.holoMaps[k.val]!.pairNumbers[i.val]! = some p ∧
  Quartic.pairNumber p = D.holoMaps[k.val]!.pairNumbers[i.val]! ∧
  Quartic.pairNumber p < 2278 ∧
  B.code p = k.val ∧ (B.location p).localIndex = i.val ∧
  (B.location p).sign = B.sign k i ∧ (B.sign k i = 1 ∨ B.sign k i = -1)

def MixedRowSound (D : Quartic.DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((mixedCoordinates D).gram k.val).dimension) : Prop :=
  let B := mixedCoordinates D
  let p := B.row k i
  Quartic.orderedPairNumber p.1 p.2 = D.mixedMaps[k.val]!.pairNumbers[i.val]! ∧
  Quartic.orderedPairNumber p.1 p.2 < 4489 ∧
  B.code p = k.val ∧ (B.location p).localIndex = i.val ∧
  (B.location p).sign = B.sign k i ∧ (B.sign k i = 1 ∨ B.sign k i = -1)

instance (D : Quartic.DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((holoCoordinates D).gram k.val).dimension) :
    Decidable (HoloRowSound D k i) := by unfold HoloRowSound; infer_instance

instance (D : Quartic.DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((mixedCoordinates D).gram k.val).dimension) :
    Decidable (MixedRowSound D k i) := by unfold MixedRowSound; infer_instance

/-- Coverage uses the supplied inverse location, so no search or chosen
permutation is installed by the semantic proof. -/
def checkHoloCover (D : Quartic.DirectQuarticRaw) (p : Quartic.Pair) : Bool :=
  let B := holoCoordinates D
  if hk : B.code p < 256 then
    let k : Fin 256 := ⟨B.code p,hk⟩
    if hi : (B.location p).localIndex < (B.gram k.val).dimension then
      decide (Quartic.pairNumber p < 2278 ∧ D.decodePair (Quartic.pairNumber p) = some p ∧
        B.row k ⟨(B.location p).localIndex,hi⟩ = p)
    else false
  else false

def checkMixedCover (D : Quartic.DirectQuarticRaw) (p : Quartic.CoeffIndex × Quartic.CoeffIndex) : Bool :=
  let B := mixedCoordinates D
  if hk : B.code p < 256 then
    let k : Fin 256 := ⟨B.code p,hk⟩
    if hi : (B.location p).localIndex < (B.gram k.val).dimension then
      decide (Quartic.orderedPairNumber p.1 p.2 < 4489 ∧
        B.row k ⟨(B.location p).localIndex,hi⟩ = p)
    else false
  else false

theorem checkHoloCover_sound (D : Quartic.DirectQuarticRaw) (p : Quartic.Pair)
    (h : checkHoloCover D p = true) :
    ∃ k i, (holoCoordinates D).row k i = p := by
  unfold checkHoloCover at h
  dsimp only at h
  split_ifs at h with hk hi
  exact ⟨⟨_,hk⟩,⟨_,hi⟩,(of_decide_eq_true h).2.2⟩

theorem checkMixedCover_sound (D : Quartic.DirectQuarticRaw)
    (p : Quartic.CoeffIndex × Quartic.CoeffIndex) (h : checkMixedCover D p = true) :
    ∃ k i, (mixedCoordinates D).row k i = p := by
  unfold checkMixedCover at h
  dsimp only at h
  split_ifs at h with hk hi
  exact ⟨⟨_,hk⟩,⟨_,hi⟩,(of_decide_eq_true h).2⟩

structure SoundBlockMaps (D : Quartic.DirectQuarticRaw) : Prop where
  shape : RawShape D
  holo : SoundBlockCoordinates (holoCoordinates D)
  mixed : SoundBlockCoordinates (mixedCoordinates D)

/-- Five independent finite check classes, each shardable by XOR code or row. -/
def checkBlockMaps (D : Quartic.DirectQuarticRaw) : Bool :=
  decide (RawShape D) &&
  Quartic.allFin 256 (fun k => Quartic.allFin ((holoCoordinates D).gram k.val).dimension
    (fun i => decide (HoloRowSound D k i))) &&
  Quartic.allFin 256 (fun k => Quartic.allFin ((mixedCoordinates D).gram k.val).dimension
    (fun i => decide (MixedRowSound D k i))) &&
  Quartic.allSortedPairs (checkHoloCover D) &&
  Quartic.allFin 67 (fun a => Quartic.allFin 67 (fun b => checkMixedCover D (a,b)))

theorem checkBlockMaps_sound (D : Quartic.DirectQuarticRaw)
    (h : checkBlockMaps D = true) : SoundBlockMaps D := by
  have hc : decide (RawShape D) = true ∧
      Quartic.allFin 256 (fun k => Quartic.allFin ((holoCoordinates D).gram k.val).dimension
        (fun i => decide (HoloRowSound D k i))) = true ∧
      Quartic.allFin 256 (fun k => Quartic.allFin ((mixedCoordinates D).gram k.val).dimension
        (fun i => decide (MixedRowSound D k i))) = true ∧
      Quartic.allSortedPairs (checkHoloCover D) = true ∧
      Quartic.allFin 67 (fun a => Quartic.allFin 67 (fun b => checkMixedCover D (a,b))) = true := by
    simpa only [checkBlockMaps,
      Bool.and_eq_true_eq_eq_true_and_eq_true,and_assoc] using h
  have hh (k : Fin 256) (i : Fin ((holoCoordinates D).gram k.val).dimension) :
      HoloRowSound D k i :=
    Quartic.allFin_decide_sound _ (Quartic.allFin_sound 256 _ hc.2.1 k) i
  have hm (k : Fin 256) (i : Fin ((mixedCoordinates D).gram k.val).dimension) :
      MixedRowSound D k i :=
    Quartic.allFin_decide_sound _ (Quartic.allFin_sound 256 _ hc.2.2.1 k) i
  refine ⟨of_decide_eq_true hc.1,?_,?_⟩
  · exact {
      code_row := fun k i => (hh k i).2.2.2.1
      position_row := fun k i => (hh k i).2.2.2.2.1
      sign_row := fun k i => (hh k i).2.2.2.2.2.1
      sign_unit := fun k i => (hh k i).2.2.2.2.2.2
      covers := fun p => checkHoloCover_sound D p
        (Quartic.allSortedPairs_sound _ hc.2.2.2.1 p) }
  · exact {
      code_row := fun k i => (hm k i).2.2.1
      position_row := fun k i => (hm k i).2.2.2.1
      sign_row := fun k i => (hm k i).2.2.2.2.1
      sign_unit := fun k i => (hm k i).2.2.2.2.2
      covers := fun p => checkMixedCover_sound D p
        (Quartic.allFin_sound 67 _ (Quartic.allFin_sound 67 _ hc.2.2.2.2 p.1) p.2) }

/-- Shards can prove one map row or inverse location at a time and use this
assembly theorem, without a monolithic kernel reduction of checkBlockMaps. -/
theorem checkBlockMaps_of_shards (D : Quartic.DirectQuarticRaw) (hs : RawShape D)
    (hh : ∀ k i, HoloRowSound D k i) (hm : ∀ k i, MixedRowSound D k i)
    (hc : ∀ p, checkHoloCover D p = true)
    (mc : ∀ p, checkMixedCover D p = true) : checkBlockMaps D = true := by
  have hhol := Quartic.allFin_complete 256
    (fun k => Quartic.allFin ((holoCoordinates D).gram k.val).dimension
      (fun i => decide (HoloRowSound D k i)))
    (fun k => Quartic.allFin_complete _ _ (fun i => decide_eq_true (hh k i)))
  have hmix := Quartic.allFin_complete 256
    (fun k => Quartic.allFin ((mixedCoordinates D).gram k.val).dimension
      (fun i => decide (MixedRowSound D k i)))
    (fun k => Quartic.allFin_complete _ _ (fun i => decide_eq_true (hm k i)))
  have hcov : Quartic.allSortedPairs (checkHoloCover D) = true := by
    apply Quartic.allFin_complete
    intro a
    apply Quartic.allFin_complete
    intro b
    split_ifs with hab
    · exact hc ⟨(a,b),hab⟩
    · rfl
  have mcov : Quartic.allFin 67 (fun a => Quartic.allFin 67
      (fun b => checkMixedCover D (a,b))) = true :=
    Quartic.allFin_complete _ _ (fun a => Quartic.allFin_complete _ _ (fun b => mc (a,b)))
  simp only [checkBlockMaps,decide_eq_true hs,hhol,hmix,hcov,mcov,Bool.and_self]

/-- Exact compatibility with the actual raw representative, including dimensions. -/
def ResidualCompatible (g : Quartic.ExactGram) (b : IntegerResidualBlock) : Prop :=
  g.dimension = b.dimension ∧ g.denominator = b.gramDenominator ∧
    g.numerators = b.gramNumerators

def residualExactGram (b : IntegerResidualBlock) : Quartic.ExactGram where
  dimension := b.dimension
  denominator := b.gramDenominator
  numerators := b.gramNumerators

theorem ResidualCompatible.eq {g : Quartic.ExactGram} {b : IntegerResidualBlock}
    (h : ResidualCompatible g b) : g = residualExactGram b := by
  rcases g with ⟨d,n,a⟩
  rcases h with ⟨hd,hn,ha⟩
  dsimp only at hd hn ha
  cases hd
  cases hn
  cases ha
  rfl

structure RepresentativeSound (g : Quartic.ExactGram) (b : IntegerResidualBlock) : Prop where
  compatible : ResidualCompatible g b
  arrays : b.gramNumerators.size = b.dimension ^ 2 ∧
    b.factorNumerators.size = b.dimension ^ 2 ∧
    b.residualNumerators.size = b.dimension ^ 2
  scales : b.ScaleValid
  entries : ∀ i j, b.EntryIdentity i j
  symmetric : b.Symmetric
  rows : ∀ i, b.RowDominates i

instance (g : Quartic.ExactGram) (b : IntegerResidualBlock) :
    Decidable (ResidualCompatible g b) := by unfold ResidualCompatible; infer_instance

/-- Integer checks only; the rational lower bound follows from their proved
soundness in DirectResidualInt and the existing residual-dominance theorem. -/
def checkRepresentative (g : Quartic.ExactGram) (b : IntegerResidualBlock) : Bool :=
  decide (ResidualCompatible g b ∧ b.ScaleValid ∧
    b.gramNumerators.size = b.dimension ^ 2 ∧
    b.factorNumerators.size = b.dimension ^ 2 ∧
    b.residualNumerators.size = b.dimension ^ 2 ∧
    (∀ i j, b.EntryIdentity i j) ∧ b.Symmetric ∧ (∀ i, b.RowDominates i))

theorem checkRepresentative_sound (g : Quartic.ExactGram) (b : IntegerResidualBlock)
    (h : checkRepresentative g b = true) : RepresentativeSound g b := by
  rcases of_decide_eq_true h with ⟨hc,hs,hg,hf,hd,he,hy,hr⟩
  exact ⟨hc,⟨hg,hf,hd⟩,hs,he,hy,hr⟩

theorem RepresentativeSound.lower {g : Quartic.ExactGram} {b : IntegerResidualBlock}
    (h : RepresentativeSound g b) (v : Fin g.dimension → ℂ) :
    (1/200 : ℝ) * (∑ i, Complex.normSq (v i)) ≤
      complexQuadratic (fun i j => g.entry i.val j.val) v := by
  have hg := h.compatible.eq
  subst g
  exact b.complexQuadratic_lower_bound h.scales h.entries h.symmetric h.rows v

structure SoundRepresentatives (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock) : Prop where
  holo : ∀ r, RepresentativeSound D.holoGrams[r.val]! (H r)
  mixed : ∀ r, RepresentativeSound D.mixedGrams[r.val]! (K r)

def checkRepresentatives (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock) : Bool :=
  Quartic.allFin 5 fun r => checkRepresentative D.holoGrams[r.val]! (H r) &&
    checkRepresentative D.mixedGrams[r.val]! (K r)

theorem checkRepresentatives_sound (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock)
    (h : checkRepresentatives D H K = true) : SoundRepresentatives D H K := by
  have hr (r : Fin 5) :
      checkRepresentative D.holoGrams[r.val]! (H r) = true ∧
        checkRepresentative D.mixedGrams[r.val]! (K r) = true := by
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      (Quartic.allFin_sound 5 _ h r)
  exact ⟨fun r => checkRepresentative_sound _ _ (hr r).1,
    fun r => checkRepresentative_sound _ _ (hr r).2⟩

theorem SoundRepresentatives.holo_lower {D : Quartic.DirectQuarticRaw}
    {H K : Fin 5 → IntegerResidualBlock} (h : SoundRepresentatives D H K)
    (hm : SoundBlockMaps D) (k : Fin 256)
    (v : Fin ((holoCoordinates D).gram k.val).dimension → ℂ) :
    (1/200 : ℝ) * (∑ i, Complex.normSq (v i)) ≤
      complexQuadratic ((holoCoordinates D).matrix k) v := by
  have hmap := hm.shape.2.2.2.2.2.2.2.2.1 k
  let r : Fin 5 := ⟨D.holoMaps[k.val]!.representative,hmap.1⟩
  exact (h.holo r).lower v

theorem SoundRepresentatives.mixed_lower {D : Quartic.DirectQuarticRaw}
    {H K : Fin 5 → IntegerResidualBlock} (h : SoundRepresentatives D H K)
    (hm : SoundBlockMaps D) (k : Fin 256)
    (v : Fin ((mixedCoordinates D).gram k.val).dimension → ℂ) :
    (1/200 : ℝ) * (∑ i, Complex.normSq (v i)) ≤
      complexQuadratic ((mixedCoordinates D).matrix k) v := by
  have hmap := hm.shape.2.2.2.2.2.2.2.2.2 k
  let r : Fin 5 := ⟨D.mixedMaps[k.val]!.representative,hmap.1⟩
  exact (h.mixed r).lower v

def holoVector (c : Quartic.CoeffIndex → ℂ) (p : Quartic.Pair) : ℂ := c p.val.1 * c p.val.2

def mixedVector (c : Quartic.CoeffIndex → ℂ) (p : Quartic.CoeffIndex × Quartic.CoeffIndex) : ℂ :=
  c p.1 * conj (c p.2)

theorem holo_coefficientEval (D : Quartic.DirectQuarticRaw) (c : Quartic.CoeffIndex → ℂ) :
    (PauliQuarticExpansion.coefficientEval (fun p q => (D.H p q : ℂ)) (fun a => conj (c a)) c).re =
      complexQuadratic (holoCoordinates D).fullEntry (holoVector c) := by
  unfold PauliQuarticExpansion.coefficientEval PauliQuarticExpansion.pairProduct
    complexQuadratic holoVector
  simp only [holo_fullEntry,map_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg Complex.re
  ring

/-- The mixed form uses ordered pairs (a,b),(d,e), exactly matching K a b d e.
The swap below is only of the last two independent summation variables. -/
theorem mixed_coefficientEval (D : Quartic.DirectQuarticRaw) (c : Quartic.CoeffIndex → ℂ) :
    (∑ a, ∑ b, ∑ e, ∑ d,
      (D.K a b d e : ℂ) * (conj (c a) * conj (c e)) * (c b * c d)).re =
      complexQuadratic (mixedCoordinates D).fullEntry (mixedVector c) := by
  unfold complexQuadratic
  simp only [Fintype.sum_prod_type,mixed_fullEntry,mixedVector,map_mul,
    Complex.conj_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem gramCoefficient_full_forms (D : Quartic.DirectQuarticRaw) (c : Quartic.CoeffIndex → ℂ) :
    (PauliQuarticExpansion.coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
      (fun a => conj (c a)) c).re =
      complexQuadratic (holoCoordinates D).fullEntry (holoVector c) +
        complexQuadratic (mixedCoordinates D).fullEntry (mixedVector c) := by
  rw [PauliQuarticExpansion.gramCoefficient_eval,Complex.add_re,holo_coefficientEval,mixed_coefficientEval]

/-- The requested full 512-block identity. It precedes all positivity use. -/
theorem gramCoefficient_signed_blocks (D : Quartic.DirectQuarticRaw)
    (hm : SoundBlockMaps D) (c : Quartic.CoeffIndex → ℂ) :
    (PauliQuarticExpansion.coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
      (fun a => conj (c a)) c).re =
      (∑ k : Fin 256, complexQuadratic ((holoCoordinates D).matrix k)
        ((holoCoordinates D).vector (holoVector c) k)) +
      (∑ k : Fin 256, complexQuadratic ((mixedCoordinates D).matrix k)
        ((mixedCoordinates D).vector (mixedVector c) k)) := by
  rw [gramCoefficient_full_forms,complexQuadratic_blocks hm.holo,
    complexQuadratic_blocks hm.mixed]

/-- Actual hlower: no universal positivity premise remains. H contributes
nonnegativity only; the complete ordered mixed norm sum supplies the margin. -/
theorem gramCoefficient_lower_bound (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock) (hm : SoundBlockMaps D)
    (hr : SoundRepresentatives D H K) (c : Quartic.CoeffIndex → ℂ) :
    (1/200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
      (PauliQuarticExpansion.coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
        (fun a => conj (c a)) c).re := by
  classical
  have hh (k : Fin 256) : 0 ≤ complexQuadratic ((holoCoordinates D).matrix k)
      ((holoCoordinates D).vector (holoVector c) k) := by
    have hb := hr.holo_lower hm k ((holoCoordinates D).vector (holoVector c) k)
    have hn : 0 ≤ (1/200 : ℝ) *
        ∑ i, Complex.normSq ((holoCoordinates D).vector (holoVector c) k i) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    exact hn.trans hb
  have hk := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 256))) =>
    hr.mixed_lower hm k ((mixedCoordinates D).vector (mixedVector c) k)
  rw [← Finset.mul_sum,block_normSq_sum hm.mixed] at hk
  have hnorm : (∑ p : Quartic.CoeffIndex × Quartic.CoeffIndex, Complex.normSq (mixedVector c p)) =
      (∑ a, Complex.normSq (c a)) ^ 2 := by
    simpa only [Fintype.sum_prod_type,mixedVector] using sum_mixed_normSq c
  rw [hnorm] at hk
  rw [gramCoefficient_signed_blocks D hm c]
  have hH : 0 ≤ ∑ k : Fin 256, complexQuadratic ((holoCoordinates D).matrix k)
      ((holoCoordinates D).vector (holoVector c) k) :=
    Finset.sum_nonneg fun k _ => hh k
  linarith

/-- The finite Boolean obligations are explicit: 512 maps/locations and ten
residual representatives. Their concrete proof terms have not been supplied. -/
theorem gramCoefficient_lower_bound_of_checks (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock)
    (hm : checkBlockMaps D = true) (hr : checkRepresentatives D H K = true)
    (c : Quartic.CoeffIndex → ℂ) :
    (1/200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
      (PauliQuarticExpansion.coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
        (fun a => conj (c a)) c).re :=
  gramCoefficient_lower_bound D H K (checkBlockMaps_sound D hm)
    (checkRepresentatives_sound D H K hr) c

/-- Consumer on the actual 16x16 Pauli matrix; the remaining hypotheses are
the other owners' explicit finite word/coefficient checks and this file's checks. -/
theorem literalPauliSum_quantitative_of_checks (D : Quartic.DirectQuarticRaw)
    (H K : Fin 5 → IntegerResidualBlock)
    (hm : checkBlockMaps D = true) (hr : checkRepresentatives D H K = true)
    (hwords : ∀ a, (D.word a).Valid)
    (hinj : Function.Injective (PauliQuarticExpansion.literalWord D))
    (hcoeff : ∀ p q, D.CoefficientIdentity p q) (c : Quartic.CoeffIndex → ℂ) :
    3200 * (Matrix.trace (((PauliQuarticExpansion.literalPauliSum D c)ᴴ * PauliQuarticExpansion.literalPauliSum D c) ^ 2)).re ≤
      1599 * ((Matrix.trace ((PauliQuarticExpansion.literalPauliSum D c)ᴴ * PauliQuarticExpansion.literalPauliSum D c)).re) ^ 2 := by
  exact PauliQuarticExpansion.literalPauliSum_quantitative D hwords hinj hcoeff c
    (gramCoefficient_lower_bound_of_checks D H K hm hr c)

def literalH : Fin 5 → IntegerResidualBlock :=
  ![IntegerResidualGenerated.H0,IntegerResidualGenerated.H1,IntegerResidualGenerated.H2,
    IntegerResidualGenerated.H3,IntegerResidualGenerated.H4]

def literalK : Fin 5 → IntegerResidualBlock :=
  ![IntegerResidualGenerated.K0,IntegerResidualGenerated.K1,IntegerResidualGenerated.K2,
    IntegerResidualGenerated.K3,IntegerResidualGenerated.K4]

/-- The exact remaining finite targets on the supplied literal data. No
universal inequality or complex-vector claim occurs in this proposition. -/
def LiteralKernelObligations : Prop :=
  checkBlockMaps Quartic.Generated.directData = true ∧
  checkRepresentatives Quartic.Generated.directData literalH literalK = true

/-- The actual supplied Gram tables, specialized only after all assembly
algebra. The two finite kernel targets above remain unproved in this draft. -/
theorem literal_gramCoefficient_lower_bound (h : LiteralKernelObligations)
    (c : Quartic.CoeffIndex → ℂ) :
    (1/200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
      (PauliQuarticExpansion.coefficientEval
        (fun p q => (Quartic.Generated.directData.gramCoefficient p q : ℂ))
        (fun a => conj (c a)) c).re :=
  gramCoefficient_lower_bound_of_checks Quartic.Generated.directData literalH literalK
    h.1 h.2 c

/- Remaining concrete kernel obligations, deliberately not filled by assumptions:
1. literalH, literalK and literal_gramCoefficient_lower_bound instantiate the
   ten existing IntegerResidualGenerated.H0..H4/K0..K4 literals and directData;
   LiteralKernelObligations itself has deliberately not been asserted.
2. Kernel-prove RawShape, each of the 256 HoloRowSound/MixedRowSound families,
   all 2278 checkHoloCover and 4489 checkMixedCover instances; allFin_complete
   assembles row shards into checkBlockMaps. The actual array dimension, sign,
   inverse-location, sorted-pair decoding and once-only coverage clauses are
   all used by the bijection or the raw representative selection.
3. For each of ten representatives, kernel-prove ResidualCompatible, ScaleValid,
   three row-major array extents,
   EntryIdentity, Symmetric and RowDominates, using integer entry/row shards;
   these assemble checkRepresentatives, never a claimed numerical PSD oracle.
4. Elaborate this entire assembly and its imported drafts through the authorized
   scoped make lean entry. A successful kernel build of this assembly is still pending.
5. Quality's word-validity, native degree-two enumeration and off-XOR coefficient
   obligations remain outside this writer's ownership and are not altered here.
-/

end PauliDirectGramDraft.DirectBlockAssembly

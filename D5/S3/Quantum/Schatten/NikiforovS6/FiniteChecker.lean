/- GID: D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/FiniteChecker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compatibility coverage and integer tests exclude distributions on a checked core. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Encoding
import D5.S3.Quantum.Schatten.NikiforovS6.ExtensionCoverage
import D5.S3.Quantum.Schatten.NikiforovS6.Separator

/-! A finite verifier for the normalized rank-six compression. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix
open scoped BigOperators

/-- Integer numerator matrix and its positive common denominator. -/
structure InverseData where
  denominator : ℤ
  numerator : Matrix (Fin 6) (Fin 6) ℤ

def InverseData.check (B : Matrix (Fin 6) (Fin 6) ℤ) (D : InverseData) : Bool :=
  decide (0 < D.denominator) &&
    (List.finRange 6).all (fun i =>
      (List.finRange 6).all (fun j =>
        (B * D.numerator) i j == if i = j then D.denominator else 0))

def InverseData.pairing (D : InverseData) (a b : Fin 32) : ℤ :=
  typeVector a ⬝ᵥ (D.numerator *ᵥ typeVector b)

def InverseData.compatible (D : InverseData) (a b : Fin 32) : Bool :=
  D.pairing a b == D.denominator || D.pairing a b == -D.denominator

def InverseData.positive (D : InverseData) (a : Fin 32) : Bool :=
  D.pairing a a == D.denominator

def coreTypes (B : Matrix (Fin 6) (Fin 6) ℤ) : List (Fin 32) :=
  (List.finRange 6).map (fun i => ⟨packBits 5 (fun j => B i j.succ == -1),
    pack_bits_lt 5 _⟩)

def available (D : InverseData) (mandatory : List (Fin 32)) : List (Fin 32) :=
  (List.finRange 32).filter (fun t => !mandatory.contains t && D.compatible t t &&
    mandatory.all (fun u => D.compatible t u))

/-- An extension either has a deficient sign class or carries weighted quadratic tests. -/
structure ExtensionData where
  types : List (Fin 32)
  tests : List (Separator.Test (Fin 6))
  positiveThreshold : ℤ
  negativeThreshold : ℤ

def positiveTypes (D : InverseData) (s : Finset (Fin 32)) : Finset (Fin 32) :=
  s.filter (fun i => D.positive i = true)

def negativeTypes (D : InverseData) (s : Finset (Fin 32)) : Finset (Fin 32) :=
  s.filter (fun i => D.positive i = false)

def ExtensionData.check (B : Matrix (Fin 6) (Fin 6) ℤ) (D : InverseData)
    (E : ExtensionData) : Bool :=
  let p := positiveTypes D E.types.toFinset
  let q := negativeTypes D E.types.toFinset
  decide (p.card < 3) || decide (q.card < 3) ||
    Separator.rejects B typeVector p q E.tests E.positiveThreshold E.negativeThreshold

/-- Check the inverse witness, the extension coverage and the rejection of each extension. -/
def checkCore (code : ℕ) (D : InverseData) (es : List ExtensionData) : Bool :=
  let B := coreMatrix code
  let mandatory := coreTypes B
  let pending := available D mandatory
  D.check B &&
    coversExtensions D.compatible (es.map ExtensionData.types) 32 mandatory pending &&
    es.all (ExtensionData.check B D)

/-- All real constraints needed by the finite checker for a given integral core
and a collection of normalized row types. -/
structure WeightModel (B : Matrix (Fin 6) (Fin 6) ℤ) (D : InverseData) where
  weight : Fin 32 → ℝ
  bounds : ∀ t, 0 ≤ weight t ∧ weight t ≤ 1 / 6
  mandatory : ∀ t ∈ coreTypes B, weight t ≠ 0
  compatible : ∀ t u, weight t ≠ 0 → weight u ≠ 0 → D.compatible t u = true
  positiveMass : (∑ t ∈ positiveTypes D Finset.univ, weight t) = 1 / 2
  negativeMass : (∑ t ∈ negativeTypes D Finset.univ, weight t) = 1 / 2
  quadratic : ∀ x : Fin 6 → ℤ, ∀ σ : Bool,
    -(if σ then (-1 : ℝ) else 1) * 408 * (↑(x ⬝ᵥ (B *ᵥ x)) : ℝ) ≤
      1000 * ((∑ t ∈ positiveTypes D Finset.univ, (↑(x ⬝ᵥ typeVector t) : ℝ)^2 * weight t) +
        ∑ t ∈ negativeTypes D Finset.univ, (↑(x ⬝ᵥ typeVector t) : ℝ)^2 * weight t)

/-- The checked integer inverse gives exactly the input core's real inverse. -/
theorem inverse_check_sound (B : Matrix (Fin 6) (Fin 6) ℤ) (D : InverseData)
    (h : D.check B = true) :
    (B.map (Int.castRingHom ℝ))⁻¹ =
      (D.denominator : ℝ)⁻¹ • D.numerator.map (Int.castRingHom ℝ) := by
  obtain ⟨hd, he⟩ := Bool.and_eq_true_iff.mp h
  have hmatrix : B * D.numerator = D.denominator • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    have hij := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp he i (List.mem_finRange i)) j (List.mem_finRange j))
    simpa [Matrix.smul_apply, Matrix.one_apply, mul_ite] using hij
  have hreal : B.map (Int.castRingHom ℝ) * D.numerator.map (Int.castRingHom ℝ) =
      (D.denominator : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [← Matrix.map_mul, hmatrix]
    ext i j
    change ((D.denominator • (1 : Matrix (Fin 6) (Fin 6) ℤ)) i j : ℝ) =
      ((D.denominator : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, hij]
  have hd' : (D.denominator : ℝ) ≠ 0 := by exact_mod_cast (of_decide_eq_true hd).ne'
  have hinv : B.map (Int.castRingHom ℝ) *
      ((D.denominator : ℝ)⁻¹ • D.numerator.map (Int.castRingHom ℝ)) = 1 := by
    rw [Matrix.mul_smul, hreal, smul_smul, inv_mul_cancel₀ hd', one_smul]
  exact (Matrix.inv_eq_right_inv hinv)

private theorem available_length (D : InverseData) (mandatory : List (Fin 32)) :
    (available D mandatory).length ≤ 32 := by
  simpa [available] using List.length_filter_le
    (fun t => !mandatory.contains t && D.compatible t t &&
      mandatory.all (fun u => D.compatible t u)) (List.finRange 32)

/-- A checked core cannot carry a compatible weighted support. -/
theorem check_core_sound (code : ℕ) (D : InverseData) (es : List ExtensionData)
    (h : checkCore code D es = true) (M : WeightModel (coreMatrix code) D) : False := by
  classical
  let B := coreMatrix code
  let mandatory := coreTypes B
  let actual := (List.finRange 32).filter (fun t => decide (M.weight t ≠ 0))
  have hm t : t ∈ actual ↔ M.weight t ≠ 0 := by simp [actual]
  have hsub : actual ⊆ mandatory ++ available D mandatory := by
    intro t ht
    by_cases hmand : t ∈ mandatory
    · exact List.mem_append_left _ hmand
    · apply List.mem_append_right _
      have hwt := (hm t).mp ht
      simp only [available, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true]
      have hcm : mandatory.contains t = false := Bool.eq_false_iff.mpr
        (fun h => hmand (List.contains_iff_mem.mp h))
      exact ⟨⟨hcm, M.compatible t t hwt hwt⟩,
        fun u hu => M.compatible t u hwt (M.mandatory u hu)⟩
  have hh := Bool.and_eq_true_iff.mp h
  have hcov := (Bool.and_eq_true_iff.mp hh.1).2
  have hall := hh.2
  obtain ⟨_, he, hext⟩ := covers_extensions_sound D.compatible (es.map ExtensionData.types) 32
    mandatory (available D mandatory) actual (available_length D mandatory) hcov
    (fun _ ht => (hm _).mpr (M.mandatory _ ht)) hsub
    (fun t ht u hu => M.compatible t u ((hm t).mp ht) ((hm u).mp hu))
  obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp he
  let S := e.types.toFinset
  have hz t (ht : t ∉ S) : M.weight t = 0 := by
    by_contra hn
    exact ht (List.mem_toFinset.mpr (hext ((hm t).mpr hn)))
  have hsum (b : Bool) (f : Fin 32 → ℝ) :
      (∑ t ∈ S.filter (fun t => D.positive t = b), f t * M.weight t) =
      ∑ t ∈ Finset.univ.filter (fun t => D.positive t = b), f t * M.weight t := by
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp ht).2
    · intro t ht hnot
      have hnotS : t ∉ S := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp ht).2⟩)
      rw [hz t hnotS, mul_zero]
  have hp : (∑ t ∈ positiveTypes D S, M.weight t) = 1 / 2 := by
    exact (by simpa only [positiveTypes, one_mul] using hsum true (fun _ => 1) :
      (∑ t ∈ positiveTypes D S, M.weight t) = ∑ t ∈ positiveTypes D Finset.univ, M.weight t).trans
      M.positiveMass
  have hq : (∑ t ∈ negativeTypes D S, M.weight t) = 1 / 2 := by
    exact (by simpa only [negativeTypes, one_mul] using hsum false (fun _ => 1) :
      (∑ t ∈ negativeTypes D S, M.weight t) = ∑ t ∈ negativeTypes D Finset.univ, M.weight t).trans
      M.negativeMass
  have hpc := Separator.three_le_card_of_capped_mass _ M.weight (fun t _ => (M.bounds t).2) hp
  have hqc := Separator.three_le_card_of_capped_mass _ M.weight (fun t _ => (M.bounds t).2) hq
  have hE : e.check B D = true := List.all_eq_true.mp hall e hemem
  have hreject : Separator.rejects B typeVector (positiveTypes D S) (negativeTypes D S)
      e.tests e.positiveThreshold e.negativeThreshold = true := by
    simpa [ExtensionData.check, B, S, Nat.not_lt.mpr hpc, Nat.not_lt.mpr hqc] using hE
  apply Separator.rejects_sound _ _ _ _ _ _ _ hreject M.weight M.bounds hp hq
  intro x σ
  rw [positiveTypes, negativeTypes, hsum true, hsum false]
  exact M.quadratic x σ

end D5.S3.Quantum.Schatten.NikiforovS6

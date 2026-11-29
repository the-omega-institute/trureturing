/- GID: D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bit coverage verifies relabeling of every normalized core to a listed representative. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Encoding

/-! Exact coverage of all normalized core codes by permutations fixing the first index. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix

private def insertEverywhere {α : Type*} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: rest => (a :: b :: rest) :: (insertEverywhere a rest).map (List.cons b)

private def permutations {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: rest => (permutations rest).flatMap (insertEverywhere a)

def corePermutations : List (Fin 6 → Fin 6) :=
  (permutations (List.finRange 5)).map (fun l =>
    Fin.cases 0 (fun i => (l[i.val]?.getD 0).succ))

private theorem core_permutations_valid :
    corePermutations.all (fun p => decide (p 0 = 0 ∧ Function.Injective p)) = true := by
  decide

def relabelCode (code : ℕ) (p : Fin 6 → Fin 6) : ℕ :=
  packBits 15 (fun k => code.testBit (corePosition (p (coreEntry k).1) (p (coreEntry k).2)))

private theorem relabel_code_spec (code : ℕ) (p : Fin 6 → Fin 6)
    (h0 : p 0 = 0) (hp : Function.Injective p) :
    coreMatrix (relabelCode code p) = (coreMatrix code).submatrix p p := by
  ext i j
  have hz (i : Fin 6) : p i = 0 ↔ i = 0 :=
    ⟨fun hi => hp (hi.trans h0.symm), fun hi => hi.symm ▸ h0⟩
  simp only [coreMatrix, Matrix.submatrix_apply, hz]
  split
  · rfl
  · rename_i hc
    have hi : i ≠ 0 := fun h => hc (Or.inl h)
    have hj : j ≠ 0 := fun h => hc (Or.inr h)
    unfold relabelCode
    rw [testBit_pack_bits]
    rcases positions_complete i j hi hj with h | h
    · simp [h]
    · have he : ∀ a b : Fin 6, corePosition a b = corePosition b a := by decide
      simp only [h]
      rw [he (p j) (p i)]

def codeMask : List ℕ → ℕ
  | [] => 0
  | code :: rest => (1 <<< code) ||| codeMask rest

theorem test_bit_code_mask (codes : List ℕ) (c : ℕ) :
    (codeMask codes).testBit c = true ↔ c ∈ codes := by
  induction codes with
  | nil => simp [codeMask]
  | cons code rest ih =>
    rw [codeMask, Nat.testBit_or, Bool.or_eq_true_iff, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    simp [eq_comm]

def orbitCodes (representatives : List ℕ) : List ℕ :=
  representatives.flatMap (fun c => corePermutations.map (relabelCode c))

/-- A code in the computed orbit mask is the relabeling of a listed core. -/
theorem orbit_mask_sound (representatives : List ℕ) (c : ℕ)
    (h : (codeMask (orbitCodes representatives)).testBit c = true) :
    ∃ r ∈ representatives, ∃ p : Equiv.Perm (Fin 6), p 0 = 0 ∧
      coreMatrix c = (coreMatrix r).submatrix p p := by
  have hc := (test_bit_code_mask _ _).mp h
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨p, hpmem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h0, hinj⟩ := of_decide_eq_true (List.all_eq_true.mp core_permutations_valid p hpmem)
  exact ⟨r, hr, Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩, h0, relabel_code_spec r p h0 hinj⟩

theorem orbit_codes_append (a b : List ℕ) : orbitCodes (a ++ b) = orbitCodes a ++ orbitCodes b :=
  List.flatMap_append

theorem code_mask_append (a b : List ℕ) : codeMask (a ++ b) = codeMask a ||| codeMask b := by
  induction a with
  | nil => simp [codeMask]
  | cons c cs ih => simp [codeMask, ih, Nat.lor_assoc]

end D5.S3.Quantum.Schatten.NikiforovS6

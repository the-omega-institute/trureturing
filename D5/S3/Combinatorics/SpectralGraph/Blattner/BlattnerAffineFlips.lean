/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerAffineFlips
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerAffineFlips
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Mirror-pair flips act affinely on low-degree coefficient residues. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerMirrorDecoding

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

/-- Zero-based reflection for the path with `2 * h + 1` vertices. -/
def mirror (h e : ℕ) : ℕ := 2 * h - 1 - e

/-- The two-edge deletion is symmetric, with zero on intersecting edges. -/
noncomputable def doubleDeletion {R : Type*} [CommRing R] (n i j : ℕ) : R[X] :=
  if i + 1 < j then pairDeletion n i j
  else if j + 1 < i then pairDeletion n j i else 0

/-- The left negative bit is `z`. The right negative bit is its xor with the
ordinary mismatch `k`, including at the central pair. -/
def fiberBit (h : ℕ) (k z : ℕ → Bool) (e : ℕ) : Bool :=
  if e < h then z e else z (mirror h e) ^^ k (mirror h e)

def fiberWord (h : ℕ) (k z : ℕ → Bool) (e : ℕ) : ℤ :=
  if fiberBit h k z e then -1 else 1

/-- A column of (A), with coefficients interpreted in the target ring.
Its use in (A) is in characteristic two. -/
noncomputable def flipColumn {R : Type*} [CommRing R] (h : ℕ) (k : ℕ → Bool)
    (i : ℕ) : R[X] :=
  C (1 + (bit (k i) : R)) *
    (singleDeletion (2 * h + 1) i + doubleDeletion (2 * h + 1) i (mirror h i)) +
  ∑ j ∈ (Finset.range h).erase i, C (bit (k j) : R) *
    (doubleDeletion (2 * h + 1) i j + doubleDeletion (2 * h + 1) i (mirror h j))

/-- The relative flip vector is the sum of the two left bit vectors over
`ZMod 2`. The central pair stays fixed in normalized words. -/
noncomputable def flipCorrection {R : Type*} [CommRing R] (h : ℕ)
    (k z w : ℕ → Bool) : R[X] :=
  ∑ i ∈ Finset.range (h - 1), C ((bit (z i) : R) + (bit (w i) : R)) * flipColumn h k i

private theorem sum_mirror {A : Type*} [AddCommMonoid A] (F : ℕ → A) (h : ℕ) :
    ∑ e ∈ Finset.range (2 * h), F e =
      ∑ i ∈ Finset.range h, (F i + F (mirror h i)) := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib, ← Finset.sum_range_reflect (fun i => F (h + i)) h]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    congr 1
    unfold mirror
    omega)

private theorem sum_square {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (h : ℕ) :
    ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range h, F i j =
      (∑ j ∈ Finset.range h, F j j) +
        ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range j, (F i j + F j i) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ (n := h), Finset.sum_add_distrib]
      rw [ih]
      simp only [Finset.sum_add_distrib]
      ac_rfl

private theorem sum_guarded {A : Type*} [AddCommMonoid A] (f : ℕ → A) {j h : ℕ}
    (hj : j ≤ h) :
    ∑ i ∈ Finset.range h, (if i < j then f i else 0) = ∑ i ∈ Finset.range j, f i := by
  rw [show h = j + (h - j) by omega, Finset.sum_range_add]
  simp only [Nat.not_lt.mpr (Nat.le_add_right j _), ite_false,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)

private theorem sum_pairs {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (h : ℕ)
    (hs : ∀ i j, F i j = F j i) :
    ∑ j ∈ Finset.range (2 * h), ∑ i ∈ Finset.range j, F i j =
      (∑ i ∈ Finset.range h, F i (mirror h i)) +
        ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range j,
          (F i j + F (mirror h i) (mirror h j) +
            F i (mirror h j) + F (mirror h i) j) := by
  let G := fun i j => if i < j then F i j else 0
  calc
    _ = ∑ j ∈ Finset.range (2 * h), ∑ i ∈ Finset.range (2 * h), G i j := by
      exact Finset.sum_congr rfl fun j hj => (sum_guarded (F · j) (Finset.mem_range.mp hj).le).symm
    _ = ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range h,
        (G i j + G (mirror h i) j + G i (mirror h j) + G (mirror h i) (mirror h j)) := by
      rw [sum_mirror]
      simp only [sum_mirror (fun i => G i _), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ac_rfl
    _ = _ := by
      rw [sum_square]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have hm : i < mirror h i := by unfold mirror; omega
          simp [G, hm, not_lt_of_ge hm.le]
      · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
        have hj' := Finset.mem_range.mp hj
        have hi' := Finset.mem_range.mp hi
        have hij : i < mirror h j := by unfold mirror; omega
        have hji : j < mirror h i := by unfold mirror; omega
        have hm : mirror h j < mirror h i := by unfold mirror; omega
        simp only [G, ite_eq_left hi', ite_eq_left hij, ite_eq_left hji, ite_eq_left hm,
          ite_eq_right (Nat.not_lt_of_ge hi'.le), ite_eq_right (Nat.not_lt_of_ge hij.le),
          ite_eq_right (Nat.not_lt_of_ge hji.le), ite_eq_right (Nat.not_lt_of_ge hm.le), add_zero, zero_add]
        rw [hs (mirror h j) (mirror h i), hs j (mirror h i)]
        ac_rfl

private theorem single_mirror {R : Type*} [CommRing R] (h i : ℕ) (hi : i < h) :
    (singleDeletion (2 * h + 1) (mirror h i) : R[X]) = singleDeletion (2 * h + 1) i := by
  unfold singleDeletion mirror
  rw [show 2 * h + 1 - (2 * h - 1 - i) - 2 = i by omega,
    show 2 * h + 1 - i - 2 = 2 * h - 1 - i by omega]
  ac_rfl

private theorem double_comm {R : Type*} [CommRing R] (n i j : ℕ) :
    (doubleDeletion n i j : R[X]) = doubleDeletion n j i := by
  unfold doubleDeletion
  split_ifs <;> first | rfl | omega

private theorem double_mirror {R : Type*} [CommRing R] (h i j : ℕ)
    (hi : i < 2 * h) (hj : j < 2 * h) :
    (doubleDeletion (2 * h + 1) (mirror h i) (mirror h j) : R[X]) =
      doubleDeletion (2 * h + 1) i j := by
  by_cases hij : i + 1 < j
  · have hji : mirror h j + 1 < mirror h i := by unfold mirror; omega
    simp only [doubleDeletion, ite_eq_left hij, ite_eq_left hji, ite_eq_right (by omega : ¬ mirror h i + 1 < mirror h j)]
    unfold pairDeletion mirror
    rw [show 2 * h - 1 - i - (2 * h - 1 - j) - 2 = j - i - 2 by omega,
      show 2 * h + 1 - (2 * h - 1 - i) - 2 = i by omega,
      show 2 * h + 1 - j - 2 = 2 * h - 1 - j by omega]
    ac_rfl
  · by_cases hji : j + 1 < i
    · have hm : mirror h i + 1 < mirror h j := by unfold mirror; omega
      simp only [doubleDeletion, ite_eq_left hm, ite_eq_left hji, ite_eq_right hij]
      unfold pairDeletion mirror
      rw [show 2 * h - 1 - j - (2 * h - 1 - i) - 2 = i - j - 2 by omega,
        show 2 * h + 1 - (2 * h - 1 - j) - 2 = j by omega,
        show 2 * h + 1 - i - 2 = 2 * h - 1 - i by omega]
      ac_rfl
    · have hm₁ : ¬ mirror h i + 1 < mirror h j := by unfold mirror; omega
      have hm₂ : ¬ mirror h j + 1 < mirror h i := by unfold mirror; omega
      simp [doubleDeletion, hij, hji, hm₁, hm₂]

private theorem double_cross {R : Type*} [CommRing R] (h i j : ℕ) (hi : i < h) (hj : j < h) :
    (doubleDeletion (2 * h + 1) (mirror h i) j : R[X]) =
      doubleDeletion (2 * h + 1) i (mirror h j) := by
  have hm : mirror h (mirror h j) = j := by unfold mirror; omega
  rw [← double_mirror h i (mirror h j) (by omega) (by unfold mirror; omega), hm]

private def leftBit {R : Type*} [CommRing R] (z : ℕ → Bool) (i : ℕ) : R := bit (z i)

private theorem fiberBit_left (h : ℕ) (k z : ℕ → Bool) {i : ℕ} (hi : i < h) :
    fiberBit h k z i = z i := by simp [fiberBit, hi]

private theorem fiberBit_right (h : ℕ) (k z : ℕ → Bool) {i : ℕ} (hi : i < h) :
    fiberBit h k z (mirror h i) = (z i ^^ k i) := by
  have hm : ¬ mirror h i < h := by unfold mirror; omega
  have hmi : mirror h (mirror h i) = i := by unfold mirror; omega
  simp [fiberBit, hm, hmi]

private theorem negative_fiberWord (h : ℕ) (k z : ℕ → Bool) (e : ℕ) :
    negativeEdge (fiberWord h k z) e = (bit (fiberBit h k z e) : ℤ) := by
  cases hb : fiberBit h k z e <;> simp [negativeEdge, fiberWord, hb, bit]

private noncomputable def linearPart {R : Type*} [CommRing R]
    (h : ℕ) (k z : ℕ → Bool) : R[X] :=
  ∑ e ∈ Finset.range (2 * h),
    C (leftBit (fiberBit h k z) e) * singleDeletion (2 * h + 1) e

private noncomputable def quadraticPart {R : Type*} [CommRing R]
    (h : ℕ) (k z : ℕ → Bool) : R[X] :=
  ∑ j ∈ Finset.range (2 * h), ∑ i ∈ Finset.range (j - 1),
    C (leftBit (fiberBit h k z) i * leftBit (fiberBit h k z) j) *
      pairDeletion (2 * h + 1) i j

private theorem unsigned_map' {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) : (unsigned n).map f = unsigned n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [unsigned, signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp [unsigned]
  | more n ih₀ ih₁ =>
      unfold unsigned at *
      rw [signed_step, signed_step]
      simp [ih₀, ih₁]

private theorem quadratic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h : ℕ) (k z : ℕ → Bool) :
    (quadraticPart h k z).map f = quadraticPart h k z := by
  change Polynomial.mapRingHom f (quadraticPart h k z) = _
  simp [quadraticPart, leftBit, pairDeletion, unsigned_map']

private theorem correction_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h : ℕ) (k z w : ℕ → Bool) :
    (flipCorrection h k z w).map f = flipCorrection h k z w := by
  change Polynomial.mapRingHom f (flipCorrection h k z w) = _
  have aux (n i j : ℕ) : (doubleDeletion n i j).map f =
      doubleDeletion n i j := by
    unfold doubleDeletion
    split_ifs <;> simp [pairDeletion, unsigned_map']
  have hsum (s : Finset ℕ) (g : ℕ → R[X]) :
      (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := map_sum (Polynomial.mapRingHom f) _ _
  change (flipCorrection h k z w).map f = _
  simp [flipCorrection, flipColumn, singleDeletion, unsigned_map', hsum, aux]

private theorem fiber_expansion (h : ℕ) (k z : ℕ → Bool) :
    (signed (fiberWord h k z) 0 (2 * h + 1)).map (Int.castRingHom (ZMod 8)) =
      unsigned (2 * h + 1) - 2 * linearPart h k z + 4 * quadraticPart h k z := by
  rw [signed_map_mod8_deletion_expansion _ _ (fun e _ => by
    unfold fiberWord
    split <;> simp)]
  simp only [linearPart, quadraticPart, leftBit, negative_fiberWord, Int.cast_natCast,
    Nat.add_sub_cancel, map_mul]

private theorem linear_grouped {R : Type*} [CommRing R] (h : ℕ) (k z : ℕ → Bool) :
    (linearPart h k z : R[X]) = ∑ i ∈ Finset.range h,
      C ((bit (z i) : R) + (bit (z i ^^ k i) : R)) * singleDeletion (2 * h + 1) i := by
  rw [linearPart, sum_mirror]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [single_mirror h i hi', ← add_mul, ← map_add]
  simp only [leftBit, fiberBit_left h k z hi', fiberBit_right h k z hi']

private theorem linear_bit (z w k : Bool) :
    (-2 : ZMod 8) * (((bit z : ZMod 8) + (bit (z ^^ k) : ZMod 8)) -
      ((bit w : ZMod 8) + (bit (w ^^ k) : ZMod 8))) =
    4 * ((bit z : ZMod 8) + (bit w : ZMod 8)) * (1 + (bit k : ZMod 8)) := by
  cases z <;> cases w <;> cases k <;> decide

private theorem linear_delta (h : ℕ) (k z w : ℕ → Bool)
    (hz : z (h - 1) = false) (hw : w (h - 1) = false) :
    (-2 : (ZMod 8)[X]) * (linearPart h k z - linearPart h k w) =
      4 * ∑ i ∈ Finset.range (h - 1), C ((bit (z i) : ZMod 8) + (bit (w i) : ZMod 8)) *
        (C (1 + (bit (k i) : ZMod 8)) * singleDeletion (2 * h + 1) i) := by
  rw [linear_grouped, linear_grouped, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have ht (i : ℕ) :
      (-2 : (ZMod 8)[X]) *
        (C ((bit (z i) : ZMod 8) + (bit (z i ^^ k i) : ZMod 8)) * singleDeletion (2 * h + 1) i -
         C ((bit (w i) : ZMod 8) + (bit (w i ^^ k i) : ZMod 8)) * singleDeletion (2 * h + 1) i) =
      4 * (C ((bit (z i) : ZMod 8) + (bit (w i) : ZMod 8)) *
        (C (1 + (bit (k i) : ZMod 8)) * singleDeletion (2 * h + 1) i)) := by
    rw [show (-2 : (ZMod 8)[X]) = C (-2 : ZMod 8) by rw [map_neg, map_ofNat],
      show (4 : (ZMod 8)[X]) = C (4 : ZMod 8) by rw [map_ofNat],
      ← sub_mul, ← map_sub, ← mul_assoc, ← map_mul, linear_bit, map_mul, map_mul]
    ac_rfl
  simp_rw [ht]
  rw [Finset.mul_sum]
  cases h with
  | zero => simp
  | succ h =>
      rw [Finset.sum_range_succ]
      have hz' : z h = false := hz
      have hw' : w h = false := hw
      simp [bit, hz', hw']

private theorem quadratic_symmetric {R : Type*} [CommRing R] (h : ℕ) (k z : ℕ → Bool) :
    (quadraticPart h k z : R[X]) =
      ∑ j ∈ Finset.range (2 * h), ∑ i ∈ Finset.range j,
        C (leftBit (fiberBit h k z) i * leftBit (fiberBit h k z) j) *
          doubleDeletion (2 * h + 1) i j := by
  unfold quadraticPart
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp
  | succ j =>
      rw [Finset.sum_range_succ]
      have hd : (doubleDeletion (2 * h + 1) j (j + 1) : R[X]) = 0 := by
        simp [doubleDeletion, show ¬ j + 1 + 1 < j by omega]
      rw [Nat.add_sub_cancel, hd, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.mp hi
        simp [doubleDeletion, show i + 1 < j + 1 by omega]

private abbrev F₂ := ZMod 2

private theorem xor_bit (z k : Bool) :
    (bit (z ^^ k) : F₂) = (bit z : F₂) + (bit k : F₂) := by
  cases z <;> cases k <;> decide

private theorem within_bit (z w k : Bool) :
    ((bit z : F₂) * (bit (z ^^ k) : F₂)) - ((bit w : F₂) * (bit (w ^^ k) : F₂)) =
      ((bit z : F₂) + (bit w : F₂)) * (1 + (bit k : F₂)) := by
  cases z <;> cases w <;> cases k <;> decide

private theorem same_side_bit (zi zj wi wj ki kj : Bool) :
    ((bit zi : F₂) * (bit zj : F₂) + (bit (zi ^^ ki) : F₂) * (bit (zj ^^ kj) : F₂)) -
      ((bit wi : F₂) * (bit wj : F₂) + (bit (wi ^^ ki) : F₂) * (bit (wj ^^ kj) : F₂)) =
      ((bit zi : F₂) + (bit wi : F₂)) * (bit kj : F₂) +
        ((bit zj : F₂) + (bit wj : F₂)) * (bit ki : F₂) := by
  simp only [xor_bit]
  have h (a : F₂) : a + a = 0 := by rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]
  linear_combination h ((bit zi : F₂) * (bit zj : F₂)) -
    h ((bit wi : F₂) * (bit wj : F₂)) - h ((bit wi : F₂) * (bit kj : F₂)) -
    h ((bit wj : F₂) * (bit ki : F₂))

private theorem cross_side_bit (zi zj wi wj ki kj : Bool) :
    ((bit zi : F₂) * (bit (zj ^^ kj) : F₂) + (bit (zi ^^ ki) : F₂) * (bit zj : F₂)) -
      ((bit wi : F₂) * (bit (wj ^^ kj) : F₂) + (bit (wi ^^ ki) : F₂) * (bit wj : F₂)) =
      ((bit zi : F₂) + (bit wi : F₂)) * (bit kj : F₂) +
        ((bit zj : F₂) + (bit wj : F₂)) * (bit ki : F₂) := by
  simp only [xor_bit]
  have h (a : F₂) : a + a = 0 := by rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]
  linear_combination h ((bit zi : F₂) * (bit zj : F₂)) -
    h ((bit wi : F₂) * (bit wj : F₂)) - h ((bit wi : F₂) * (bit kj : F₂)) -
    h ((bit wj : F₂) * (bit ki : F₂))

private theorem quadratic_grouped {R : Type*} [CommRing R] (h : ℕ) (k z : ℕ → Bool) :
    (quadraticPart h k z : R[X]) =
      (∑ i ∈ Finset.range h, C (leftBit z i * leftBit (fun i => z i ^^ k i) i) *
        doubleDeletion (2 * h + 1) i (mirror h i)) +
      ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range j,
        (C (leftBit z i * leftBit z j +
            leftBit (fun i => z i ^^ k i) i * leftBit (fun i => z i ^^ k i) j) *
            doubleDeletion (2 * h + 1) i j +
         C (leftBit z i * leftBit (fun i => z i ^^ k i) j +
            leftBit (fun i => z i ^^ k i) i * leftBit z j) *
            doubleDeletion (2 * h + 1) i (mirror h j)) := by
  rw [quadratic_symmetric]
  rw [sum_pairs _ h (fun i j => by rw [double_comm (2 * h + 1) i j, mul_comm
    (leftBit (fiberBit h k z) i : R) (leftBit (fiberBit h k z) j)])]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simp only [leftBit, fiberBit_left h k z hi', fiberBit_right h k z hi']
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hj' := Finset.mem_range.mp hj
    have hi' : i < h := (Finset.mem_range.mp hi).trans hj'
    rw [double_mirror h i j (by omega) (by omega), double_cross h i j hi' hj']
    simp only [leftBit, fiberBit_left h k z hi', fiberBit_left h k z hj',
      fiberBit_right h k z hi', fiberBit_right h k z hj', map_add]
    ring

private noncomputable def crossTerm (h : ℕ) (k z w : ℕ → Bool) (i j : ℕ) : F₂[X] :=
  C (((bit (z i) : F₂) + (bit (w i) : F₂)) * (bit (k j) : F₂)) *
    (doubleDeletion (2 * h + 1) i j + doubleDeletion (2 * h + 1) i (mirror h j))

private theorem sum_erase_triangle {A : Type*} [AddCommMonoid A] (G : ℕ → ℕ → A) (h : ℕ) :
    (∑ i ∈ Finset.range h, ∑ j ∈ (Finset.range h).erase i, G i j) =
      ∑ j ∈ Finset.range h, ∑ i ∈ Finset.range j, (G i j + G j i) := by
  let F := fun i j => if i = j then 0 else G i j
  have he (i : ℕ) :
      ∑ j ∈ (Finset.range h).erase i, G i j = ∑ j ∈ Finset.range h, F i j := by
    rw [show (Finset.range h).erase i = (Finset.range h).filter (fun j => i ≠ j) by
      ext j; simp [ne_comm, and_comm]]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : i = j <;> simp [F, hj]
  simp_rw [he]
  rw [Finset.sum_comm, sum_square]
  simp only [F, ite_true, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  have hij := (Finset.mem_range.mp hi).ne
  simp [hij, Ne.symm hij]

private noncomputable def withinTerm (h : ℕ) (k z w : ℕ → Bool) (i : ℕ) : F₂[X] :=
  C (((bit (z i) : F₂) + (bit (w i) : F₂)) * (1 + (bit (k i) : F₂))) *
    doubleDeletion (2 * h + 1) i (mirror h i)

private theorem quadratic_delta (h : ℕ) (k z w : ℕ → Bool) :
    (quadraticPart h k z - quadraticPart h k w : F₂[X]) =
      ∑ i ∈ Finset.range h, (withinTerm h k z w i +
        ∑ j ∈ (Finset.range h).erase i, crossTerm h k z w i j) := by
  rw [quadratic_grouped, quadratic_grouped, Finset.sum_add_distrib, sum_erase_triangle]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold withinTerm leftBit
    rw [← sub_mul, ← map_sub, within_bit]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hj' := Finset.mem_range.mp hj
    have hi' : i < h := (Finset.mem_range.mp hi).trans hj'
    unfold crossTerm leftBit
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul, ← map_sub, ← map_sub,
      same_side_bit, cross_side_bit, map_add,
      double_comm (2 * h + 1) j i, double_comm (2 * h + 1) j (mirror h i),
      double_cross h i j hi' hj']
    ring

private noncomputable def singleFlipPart {R : Type*} [CommRing R]
    (h : ℕ) (k z w : ℕ → Bool) : R[X] :=
  ∑ i ∈ Finset.range (h - 1), C ((bit (z i) : R) + (bit (w i) : R)) *
    (C (1 + (bit (k i) : R)) * singleDeletion (2 * h + 1) i)

private theorem delta_mod2 (h : ℕ) (k z w : ℕ → Bool)
    (hz : z (h - 1) = false) (hw : w (h - 1) = false) :
    (singleFlipPart h k z w + (quadraticPart h k z - quadraticPart h k w) : F₂[X]) =
      flipCorrection h k z w := by
  rw [quadratic_delta]
  have ht : (∑ i ∈ Finset.range h, (withinTerm h k z w i +
      ∑ j ∈ (Finset.range h).erase i, crossTerm h k z w i j)) =
    ∑ i ∈ Finset.range (h - 1), (withinTerm h k z w i +
      ∑ j ∈ (Finset.range h).erase i, crossTerm h k z w i j) := by
    cases h with
    | zero => simp
    | succ h =>
        rw [Finset.sum_range_succ]
        have hz' : z h = false := hz
        have hw' : w h = false := hw
        simp [withinTerm, crossTerm, bit, hz', hw']
  rw [ht, singleFlipPart, flipCorrection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold withinTerm flipColumn
  rw [(C (R := F₂)).map_mul, mul_add, mul_add, Finset.mul_sum]
  unfold crossTerm
  simp only [map_mul, mul_add]
  ring

private def reduce82 : ZMod 8 →+* F₂ := ZMod.castHom (by decide) F₂

private theorem four_congr (P Q : (ZMod 8)[X]) (h : P.map reduce82 = Q.map reduce82) :
    4 * P = 4 * Q := by
  have hscalar : ∀ p q : ZMod 8, reduce82 p = reduce82 q → 4 * p = 4 * q := by decide
  ext d
  change (C (4 : ZMod 8) * P).coeff d = (C (4 : ZMod 8) * Q).coeff d
  rw [coeff_C_mul, coeff_C_mul]
  apply hscalar
  simpa only [coeff_map] using congrArg (fun p : F₂[X] => p.coeff d) h

/-- Formula (A) modulo eight on any normalized fiber and for any reference
in that fiber. The modulo-eight lift on the right is scaled by four. -/
theorem normalized_flip_mod8 (h : ℕ) (k z w : ℕ → Bool)
    (hz : z (h - 1) = false) (hw : w (h - 1) = false) :
    (signed (fiberWord h k z) 0 (2 * h + 1) -
      signed (fiberWord h k w) 0 (2 * h + 1)).map (Int.castRingHom (ZMod 8)) =
      4 * flipCorrection h k z w := by
  rw [Polynomial.map_sub, fiber_expansion, fiber_expansion]
  calc
    _ = (-2) * (linearPart h k z - linearPart h k w) +
        4 * (quadraticPart h k z - quadraticPart h k w) := by ring
    _ = 4 * (singleFlipPart h k z w + (quadraticPart h k z - quadraticPart h k w)) := by
      rw [linear_delta h k z w hz hw]
      exact (mul_add _ _ _).symm
    _ = _ := by
      apply four_congr
      rw [Polynomial.map_add, Polynomial.map_sub, quadratic_map, quadratic_map, correction_map]
      have hsingle : (singleFlipPart h k z w).map reduce82 = singleFlipPart h k z w := by
        change Polynomial.mapRingHom reduce82 (singleFlipPart h k z w) = _
        simp [singleFlipPart, singleDeletion, unsigned_map']
      rw [hsingle]
      exact delta_mod2 h k z w hz hw

/-- Formula (A) coefficientwise. The signed integer difference is divisible
by four, and its integer quotient reduces to the indicated binary coefficient. -/
theorem normalized_flip_formula_A (h : ℕ) (k z w : ℕ → Bool)
    (hz : z (h - 1) = false) (hw : w (h - 1) = false) (d : ℕ) :
    let δ := ((signed (fiberWord h k z) 0 (2 * h + 1) : ℤ[X]) -
      signed (fiberWord h k w) 0 (2 * h + 1)).coeff d
    (4 : ℤ) ∣ δ ∧ ((δ / 4 : ℤ) : F₂) = (flipCorrection h k z w : F₂[X]).coeff d := by
  dsimp only
  let δ : ℤ := ((signed (fiberWord h k z) 0 (2 * h + 1) : ℤ[X]) -
    signed (fiberWord h k w) 0 (2 * h + 1)).coeff d
  let q : ℤ := (flipCorrection h k z w : ℤ[X]).coeff d
  have h₈ := congrArg (fun p : (ZMod 8)[X] => p.coeff d) (normalized_flip_mod8 h k z w hz hw)
  rw [coeff_map, show (4 : (ZMod 8)[X]) = C (4 : ZMod 8) by rw [map_ofNat],
    coeff_C_mul, ← correction_map (Int.castRingHom (ZMod 8)), coeff_map] at h₈
  change (δ : ZMod 8) = 4 * (q : ZMod 8) at h₈
  have hdiv : (8 : ℤ) ∣ δ - 4 * q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    rw [h₈, sub_self]
  obtain ⟨t, ht⟩ := hdiv
  have hquot : δ / 4 = q + 2 * t := by omega
  change (4 : ℤ) ∣ δ ∧ ((δ / 4 : ℤ) : F₂) = _
  refine ⟨⟨q + 2 * t, by omega⟩, ?_⟩
  rw [hquot, ← correction_map (Int.castRingHom F₂), coeff_map]
  change ((q + 2 * t : ℤ) : F₂) = (q : F₂)
  push_cast
  rw [show (2 : F₂) = 0 by decide, zero_mul, add_zero]

end BlattnerAffine

end

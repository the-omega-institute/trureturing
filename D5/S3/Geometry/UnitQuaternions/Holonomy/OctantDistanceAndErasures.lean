/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed octant readouts have sharp Hamming budgets and one marked erasure costs one extra adaptive reading. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.InformationTheory.Hamming

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.OctantDistanceAndErasures

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout
open scoped BigOperators

def axialHalfTurn : DiagonalRotation := compose x x

private def partner (g : DiagonalRotation) : DiagonalRotation := compose g axialHalfTurn

private def pairRepresentatives : List DiagonalRotation :=
  rotations.filter fun g => rotations.idxOf g < rotations.idxOf (partner g)

/-- Both reference alphabets use the same notion of disagreement. -/
private def separates {T : Type} [DecidableEq T] (read : RotationClass → T)
    (r g h : DiagonalRotation) : Nat :=
  if read (rotationClass (compose r g)) = read (rotationClass (compose r h)) then 0 else 1

def distance {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (g h : DiagonalRotation) : Nat :=
  (refs.map (fun r => separates read r g h)).sum

private theorem pair_data :
    pairRepresentatives.length = 12 ∧
    ∀ g ∈ pairRepresentatives, g ∈ rotations ∧ partner g ∈ rotations ∧ partner g ≠ g := by
  decide +kernel

private theorem distinguishes_five :
    ∀ r ∈ rotations,
      (pairRepresentatives.map (fun g => separates trace r g (partner g))).sum = 5 ∧
      (pairRepresentatives.map (fun g => separates id r g (partner g))).sum = 5 := by
  decide +kernel

private theorem sum_add {T : Type} (xs : List T) (f g : T → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem total_distance {T : Type} [DecidableEq T] (read : RotationClass → T)
    (count : ∀ r ∈ rotations, (pairRepresentatives.map (fun g => separates read r g (partner g))).sum = 5)
    (refs : List DiagonalRotation) (hr : ∀ r ∈ refs, r ∈ rotations) :
    (pairRepresentatives.map (fun g => distance read refs g (partner g))).sum = 5 * refs.length := by
  induction refs with
  | nil =>
      simp only [List.length_nil, Nat.mul_zero]
      calc
        _ = (pairRepresentatives.map (fun _ => 0)).sum := rfl
        _ = _ := by
          generalize pairRepresentatives = xs
          induction xs with
          | nil => rfl
          | cons x xs ih => simp
  | cons r rs ih =>
      have rh := hr r List.mem_cons_self
      have hr' : ∀ s ∈ rs, s ∈ rotations := fun s hs => hr s (List.mem_cons_of_mem r hs)
      simp only [distance, List.map_cons, List.sum_cons, sum_add, count r rh]
      exact Nat.add_comm _ _ |>.trans (congrArg (· + 5) (ih hr')) |>.trans
        ((Nat.mul_succ 5 rs.length).symm)

private theorem weak_count {T : Type} (xs : List T) (d : Nat) (f : T → Nat)
    (h : ∀ x ∈ xs, d ≤ f x) : d * xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hhead := h x List.mem_cons_self
      omega

private theorem fixed_bound {T : Type} [DecidableEq T] (read : RotationClass → T)
    (count : ∀ r ∈ rotations, (pairRepresentatives.map (fun g => separates read r g (partner g))).sum = 5)
    (refs : List DiagonalRotation) (hr : ∀ r ∈ refs, r ∈ rotations) :
    ∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧
      distance read refs g h ≤ 5 * refs.length / 12 := by
  classical
  let bound := 5 * refs.length / 12
  by_cases good : ∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧
      distance read refs g h ≤ bound
  · exact good
  · exfalso
    have large : ∀ g ∈ pairRepresentatives, bound + 1 ≤ distance read refs g (partner g) := by
      intro g hg
      obtain ⟨hg', hp, hne⟩ := pair_data.2 g hg
      by_cases small : distance read refs g (partner g) ≤ bound
      · exact False.elim (good ⟨g, hg', partner g, hp, hne.symm, small⟩)
      · omega
    have total := weak_count pairRepresentatives (bound+1)
      (fun g => distance read refs g (partner g)) large
    rw [pair_data.1, total_distance read count refs hr] at total
    have above := (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr total
    change bound + 1 ≤ bound at above
    omega

theorem fixed_relative_bound (refs : List DiagonalRotation) (hr : ∀ r ∈ refs, r ∈ rotations) :
    (∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧ distance trace refs g h ≤ 5 * refs.length / 12) ∧
    (∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧ distance id refs g h ≤ 5 * refs.length / 12) :=
  ⟨fixed_bound trace (fun r hr' => (distinguishes_five r hr').1) refs hr,
    fixed_bound id (fun r hr' => (distinguishes_five r hr').2) refs hr⟩


def minimumDistanceAtLeast {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (k : Nat) : Prop :=
  ∀ g ∈ rotations, ∀ h ∈ rotations, g ≠ h → k ≤ distance read refs g h

private theorem fixed_witnesses :
    minimumDistanceAtLeast trace (rotations.take 6) 2 ∧
    minimumDistanceAtLeast trace (rotations.take 10) 3 ∧
    minimumDistanceAtLeast trace rotations 10 ∧ minimumDistanceAtLeast id rotations 10 := by
  unfold minimumDistanceAtLeast
  decide +kernel

private def blocks : Fin 6 → Fin 4 → Nat :=
  ![![0,7,16,23], ![3,12,20,11], ![4,19,8,15],
    ![1,6,22,17], ![2,13,10,21], ![5,18,14,9]]

private def rot (block : Fin 6) (position : Fin 4) : DiagonalRotation :=
  rotations[blocks block position]?.getD identity

private def ref (block : Fin 6) (position : Fin 4) : DiagonalRotation := inverse (rot block position)

private def even (b : Fin 6) : Bool := b.val < 3

private abbrev sep := separates id

private abbrev classDistance := distance id

private theorem rot_mem : ∀ b k, rot b k ∈ rotations := by decide +kernel

private theorem rot_ne : ∀ b i j, i ≠ j → rot b i ≠ rot b j := by decide +kernel

private theorem ref_inj : ∀ a b c d, ref a b = ref c d → a = c ∧ b = d := by decide +kernel

private theorem ref_exists : ∀ r ∈ rotations, ∃ b k, r = ref b k := by decide +kernel

private def oppositeFailure (b : Fin 6) (i j : Fin 4) : Fin 6 :=
  ((List.finRange 6).find? fun a => even a != even b && sep (ref a 0) (rot b i) (rot b j) == 0)
    |>.getD 0

private theorem oppositeFailure_parity : ∀ b i j, i ≠ j → even (oppositeFailure b i j) ≠ even b := by
  decide +kernel

private theorem sep_formula : ∀ b i j a k, i ≠ j →
    sep (ref a k) (rot b i) (rot b j) =
      (if a = b ∧ (k = i ∨ k = j) then 1 else 0) +
      (if even a ≠ even b ∧ a ≠ oppositeFailure b i j then 1 else 0) := by
  decide +kernel

private theorem matching : ∀ b a, even a ≠ even b →
    ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ oppositeFailure b i j = a ∧
      oppositeFailure b k l = a ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = l := by
  decide +kernel

private def allPairs (parity : Bool) : List (Fin 6 × Fin 4 × Fin 4) :=
  ((List.finRange 6).filter fun b => even b == parity).flatMap fun b =>
    (List.finRange 4).flatMap fun i =>
      ((List.finRange 4).filter fun j => i < j).map fun j => (b,i,j)

private theorem pair_count : ∀ parity, (allPairs parity).length = 18 := by decide +kernel

private theorem pair_distinct : ∀ parity, ∀ p ∈ allPairs parity, p.2.1 ≠ p.2.2 := by
  decide +kernel

private theorem per_reference_count : ∀ parity a k,
    ((allPairs parity).map (fun (b,i,j) => sep (ref a k) (rot b i) (rot b j))).sum =
      if even a = parity then 3 else 12 := by
  decide +kernel

private def weight (refs : List DiagonalRotation) (a : Fin 6) (k : Fin 4) : Nat :=
  refs.count (ref a k)

private def blockSize (refs : List DiagonalRotation) (a : Fin 6) : Nat :=
  ∑ k : Fin 4, weight refs a k

private def paritySize (refs : List DiagonalRotation) (p : Bool) : Nat :=
  ∑ a : Fin 6, if even a = p then blockSize refs a else 0

private theorem weighted_sum (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (f : DiagonalRotation → Nat) :
    (refs.map f).sum = ∑ a : Fin 6, ∑ k : Fin 4, weight refs a k * f (ref a k) := by
  induction refs with
  | nil => simp [weight]
  | cons r refs ih =>
    obtain ⟨a,k,rfl⟩ := ref_exists r (hr r List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))]
    have entry (b : Fin 6) (j : Fin 4) :
        weight (ref a k :: refs) b j * f (ref b j) =
        weight refs b j * f (ref b j) + if b = a ∧ j = k then f (ref a k) else 0 := by
      by_cases h : b = a ∧ j = k
      · rcases h with ⟨rfl,rfl⟩
        simp [weight, Nat.add_mul]
      · have ne : ref b j ≠ ref a k := fun e => h (ref_inj b j a k e)
        simp [weight, Ne.symm ne, h]
    have correction :
        (∑ b : Fin 6, ∑ j : Fin 4, if b = a ∧ j = k then f (ref a k) else 0)
          = f (ref a k) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp only [entry, Finset.sum_add_distrib, correction, Nat.add_comm]

private theorem sum_bound {T : Type} (xs : List T) (d : Nat) (f : T → Nat)
    (h : ∀ x ∈ xs, d ≤ f x) : d * xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have u := h x List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

private theorem transpose_sum {T U : Type} (xs : List T) (ys : List U) (f : T → U → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons (f := fun x => (ys.map (f x)).sum), List.sum_cons]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, sum_add]

private theorem paritySplit (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations) :
    paritySize refs true + paritySize refs false = refs.length := by
  have sums := weighted_sum refs hr (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, Nat.mul_one, nsmul_eq_mul] at sums
  calc
    _ = ∑ a : Fin 6, blockSize refs a := by
      simp only [paritySize, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      cases even a <;> simp
    _ = refs.length := sums.symm

private theorem totalDistance (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (p : Bool) :
    ((allPairs p).map (fun (b,i,j) => classDistance refs (rot b i) (rot b j))).sum =
      3 * paritySize refs p + 12 * paritySize refs (!p) := by
  change ((allPairs p).map (fun q => (refs.map (fun r =>
    sep r (rot q.1 q.2.1) (rot q.1 q.2.2))).sum)).sum = _
  rw [transpose_sum, weighted_sum refs hr]
  simp only [per_reference_count]
  simp only [paritySize, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases hp : p <;> cases ha : even a <;>
    simp [blockSize, Finset.mul_sum, Nat.mul_comm]

private def good (refs : List DiagonalRotation) (d : Nat) : Prop :=
  ∀ g ∈ rotations, ∀ h ∈ rotations, g ≠ h → d ≤ classDistance refs g h

private theorem parityBounds (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (d : Nat) (h : good refs d) (p : Bool) :
    18 * d ≤ 3 * paritySize refs p + 12 * paritySize refs (!p) := by
  have bound := sum_bound (allPairs p) d
    (fun (b,i,j) => classDistance refs (rot b i) (rot b j))
    (fun q hq => h _ (rot_mem _ _) _ (rot_mem _ _) (rot_ne _ _ _ (pair_distinct p q hq)))
  rw [pair_count, totalDistance refs hr, Nat.mul_comm d 18] at bound
  exact bound

private theorem impossible_five (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (n : refs.length = 5) : ¬ good refs 2 := by
  intro h
  have evenBound := parityBounds refs hr 2 h true
  have oddBound := parityBounds refs hr 2 h false
  have total := paritySplit refs hr
  simp only [Bool.not_true, Bool.not_false] at evenBound oddBound
  omega


private theorem distance_formula (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (b : Fin 6) (i j : Fin 4) (hij : i ≠ j) :
    classDistance refs (rot b i) (rot b j) + blockSize refs (oppositeFailure b i j) =
      weight refs b i + weight refs b j + paritySize refs (!even b) := by
  rw [classDistance, distance, weighted_sum refs hr]
  simp only [sep_formula b i j _ _ hij, Nat.mul_add, Finset.sum_add_distrib]
  have same :
      (∑ a : Fin 6, ∑ k : Fin 4, weight refs a k *
        (if a = b ∧ (k = i ∨ k = j) then 1 else 0)) =
      weight refs b i + weight refs b j := by
    rw [Finset.sum_eq_single b]
    · simp only [true_and, mul_ite, Nat.mul_one, Nat.mul_zero]
      have entry (k : Fin 4) :
          (if k = i ∨ k = j then weight refs b k else 0) =
            (if k = i then weight refs b i else 0) + (if k = j then weight refs b j else 0) := by
        by_cases hi : k = i
        · subst k; simp [hij]
        · by_cases hj : k = j
          · subst k; simp [hi]
          · simp [hi, hj]
      simp [entry, Finset.sum_add_distrib]
    · intro a _ ha; simp [ha]
    · simp
  rw [same]
  let bad := oppositeFailure b i j
  have opposite : even bad ≠ even b := oppositeFailure_parity b i j hij
  have oneBlock : (∑ a : Fin 6, if a = bad then blockSize refs bad else 0) =
      blockSize refs bad := by simp
  have count :
      (∑ a : Fin 6, ∑ k : Fin 4, weight refs a k *
        (if even a ≠ even b ∧ a ≠ bad then 1 else 0)) +
        blockSize refs bad = paritySize refs (!even b) := by
    rw [← oneBlock, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = bad
    · subst a
      cases hb : even b <;> cases hd : even bad <;> simp_all
    · by_cases hp : even a = even b
      · cases hb : even b <;> simp [ha, hp, hb]
      · cases hb : even b <;> cases he : even a <;> simp_all [blockSize]
  change (weight refs b i + weight refs b j + _) + blockSize refs bad = _
  rw [Nat.add_assoc, count]

private theorem matching_bound (refs : List DiagonalRotation)
    (hr : ∀ x ∈ refs, x ∈ rotations) (h : good refs 3)
    (b a : Fin 6) (ha : even a ≠ even b) :
    6 + 2 * blockSize refs a ≤ blockSize refs b + 2 * paritySize refs (!even b) := by
  obtain ⟨i,j,k,l,hij,hkl,hi,hk,hik,hil,hjk,hjl,cover⟩ := matching b a ha
  have d₁ := distance_formula refs hr b i j hij
  have d₂ := distance_formula refs hr b k l hkl
  rw [hi] at d₁
  rw [hk] at d₂
  have lower₁ := h (rot b i) (rot_mem b i) (rot b j) (rot_mem b j) (rot_ne b i j hij)
  have lower₂ := h (rot b k) (rot_mem b k) (rot b l) (rot_mem b l) (rot_ne b k l hkl)
  have univ : ({i,j,k,l} : Finset (Fin 4)) = Finset.univ := by
    ext x
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true] using cover x
  have all : blockSize refs b =
      weight refs b i + weight refs b j + weight refs b k + weight refs b l := by
    simp only [blockSize, ← univ, Finset.sum_insert (by simp [hij, hik, hil] : i ∉ ({j,k,l} : Finset (Fin 4))),
      Finset.sum_insert (by simp [hjk, hjl] : j ∉ ({k,l} : Finset (Fin 4))),
      Finset.sum_insert (by simpa using hkl : k ∉ ({l} : Finset (Fin 4))), Finset.sum_singleton]
    omega
  omega

private theorem sides (refs : List DiagonalRotation) :
    (paritySize refs true = blockSize refs 0 + blockSize refs 1 + blockSize refs 2) ∧
    (paritySize refs false = blockSize refs 3 + blockSize refs 4 + blockSize refs 5) := by
  constructor <;> simp [paritySize, even, Fin.sum_univ_succ, Nat.add_assoc]

private theorem side_lower (refs : List DiagonalRotation) (p : Bool) (n : Nat)
    (hn : ∀ a, even a = p → n ≤ blockSize refs a) : 3 * n ≤ paritySize refs p := by
  cases p
  · rw [(sides refs).2]
    have h₁ := hn 3 rfl
    have h₂ := hn 4 rfl
    have h₃ := hn 5 rfl
    omega
  · rw [(sides refs).1]
    have h₁ := hn 0 rfl
    have h₂ := hn 1 rfl
    have h₃ := hn 2 rfl
    omega

private theorem side_upper (refs : List DiagonalRotation) (p : Bool) (n : Nat)
    (hn : ∀ a, even a = p → blockSize refs a ≤ n) : paritySize refs p ≤ 3 * n := by
  cases p
  · rw [(sides refs).2]
    have h₁ := hn 3 rfl
    have h₂ := hn 4 rfl
    have h₃ := hn 5 rfl
    omega
  · rw [(sides refs).1]
    have h₁ := hn 0 rfl
    have h₂ := hn 1 rfl
    have h₃ := hn 2 rfl
    omega

private theorem side_coordinates (p : Bool) :
    ∀ a : Fin 6, even a = p →
      if p then a = 0 ∨ a = 1 ∨ a = 2 else a = 3 ∨ a = 4 ∨ a = 5 := by
  cases p <;> decide +kernel

private theorem side_exact (refs : List DiagonalRotation) (p : Bool) (n : Nat)
    (h₁ : ∀ a, even a = p → blockSize refs a ≤ n) (h₂ : paritySize refs p = 3 * n) :
    ∀ a, even a = p → blockSize refs a = n := by
  intro a ha
  have choice := side_coordinates p a ha
  cases p
  · have h₃ := h₁ 3 rfl
    have h₄ := h₁ 4 rfl
    have h₅ := h₁ 5 rfl
    rw [(sides refs).2] at h₂
    change a = 3 ∨ a = 4 ∨ a = 5 at choice
    rcases choice with rfl | rfl | rfl <;> omega
  · have h₀ := h₁ 0 rfl
    have h₁' := h₁ 1 rfl
    have h₂' := h₁ 2 rfl
    rw [(sides refs).1] at h₂
    change a = 0 ∨ a = 1 ∨ a = 2 at choice
    rcases choice with rfl | rfl | rfl <;> omega

private theorem side_exact_two (refs : List DiagonalRotation) (p : Bool)
    (h₁ : ∀ a, even a = p → 2 ≤ blockSize refs a) (h₂ : paritySize refs p = 6) :
    ∀ a, even a = p → blockSize refs a = 2 := by
  intro a ha
  have choice := side_coordinates p a ha
  cases p
  · have h₃ := h₁ 3 rfl
    have h₄ := h₁ 4 rfl
    have h₅ := h₁ 5 rfl
    rw [(sides refs).2] at h₂
    change a = 3 ∨ a = 4 ∨ a = 5 at choice
    rcases choice with rfl | rfl | rfl <;> omega
  · have h₀ := h₁ 0 rfl
    have h₁' := h₁ 1 rfl
    have h₂' := h₁ 2 rfl
    rw [(sides refs).1] at h₂
    change a = 0 ∨ a = 1 ∨ a = 2 at choice
    rcases choice with rfl | rfl | rfl <;> omega

private theorem smaller_side (refs : List DiagonalRotation)
    (hr : ∀ x ∈ refs, x ∈ rotations) (h : good refs 3) (p : Bool)
    (small : paritySize refs p = 3 ∨ paritySize refs p = 4)
    (total : paritySize refs p + paritySize refs (!p) = 9) : False := by
  have lower (a : Fin 6) (ha : even a = p) (b : Fin 6) (hb : even b = !p) :
      6 + 2 * blockSize refs a ≤ blockSize refs b + 2 * paritySize refs p := by
    have hp : p ≠ !p := by cases p <;> decide
    have bound := matching_bound refs hr h b a (by rw [ha,hb]; exact hp)
    simpa [hb] using bound
  rcases small with three | four
  · have small_le (a : Fin 6) (ha : even a = p) : blockSize refs a ≤ 1 := by
      by_contra! large
      have hfour (b : Fin 6) (hb : even b = !p) : 4 ≤ blockSize refs b := by
        have estimate := lower a ha b hb
        omega
      have contradiction := side_lower refs (!p) 4 hfour
      omega
    have ones := side_exact refs p 1 small_le three
    obtain ⟨a, ha⟩ : ∃ a : Fin 6, even a = p := by cases p <;> decide +kernel
    have htwo (b : Fin 6) (hb : even b = !p) : 2 ≤ blockSize refs b := by
      have hbound := lower a ha b hb
      have hsize := ones a ha
      omega
    obtain ⟨b, hb⟩ : ∃ b : Fin 6, even b = !p := by cases p <;> decide +kernel
    have block_two := side_exact_two refs (!p) htwo (by omega) b hb
    have every_pair (i j : Fin 4) (hij : i ≠ j) : 1 ≤ weight refs b i + weight refs b j := by
      have hbad := oppositeFailure_parity b i j hij
      have hbad' : even (oppositeFailure b i j) = p := by
        cases p <;> cases hd : even (oppositeFailure b i j) <;> simp_all
      have hsize := ones (oppositeFailure b i j) hbad'
      have formula := distance_formula refs hr b i j hij
      rw [hsize, hb, Bool.not_not, three] at formula
      have minimum := h (rot b i) (rot_mem b i) (rot b j) (rot_mem b j) (rot_ne b i j hij)
      omega
    have h01 := every_pair 0 1 (by decide)
    have h02 := every_pair 0 2 (by decide)
    have h03 := every_pair 0 3 (by decide)
    have h12 := every_pair 1 2 (by decide)
    have h13 := every_pair 1 3 (by decide)
    have h23 := every_pair 2 3 (by decide)
    simp [blockSize, Fin.sum_univ_succ] at block_two
    omega
  · obtain ⟨a, ha, hlarge⟩ : ∃ a : Fin 6, even a = p ∧ 2 ≤ blockSize refs a := by
      by_contra! missing
      have smallside := side_upper refs p 1 (fun a ha => by have bound := missing a ha; omega)
      omega
    have htwo (b : Fin 6) (hb : even b = !p) : 2 ≤ blockSize refs b := by
      have hbound := lower a ha b hb
      omega
    have contradiction := side_lower refs (!p) 2 htwo
    omega

private theorem impossible_nine (refs : List DiagonalRotation) (hr : ∀ x ∈ refs, x ∈ rotations)
    (n : refs.length = 9) : ¬ good refs 3 := by
  intro h
  have evenBound := parityBounds refs hr 3 h true
  have oddBound := parityBounds refs hr 3 h false
  have total := paritySplit refs hr
  simp only [Bool.not_true, Bool.not_false] at evenBound oddBound
  rcases (show (paritySize refs true = 3 ∨ paritySize refs true = 4) ∨
      (paritySize refs false = 3 ∨ paritySize refs false = 4) by omega) with small | small
  · exact smaller_side refs hr h true small (by simpa [n] using total)
  · exact smaller_side refs hr h false small (by simpa [n, Nat.add_comm] using total)

def uniqueHistory {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) : Prop :=
  ∀ g ∈ rotations, ∀ h ∈ rotations, transcript read refs g = transcript read refs h → g = h

private theorem four_traces : uniqueHistory trace fourReferences := by unfold uniqueHistory; decide +kernel

def filterMatch {T : Type} [DecidableEq T] (read : RotationClass → T)
    (r : DiagonalRotation) (symbol : T) (possible : List DiagonalRotation) : List DiagonalRotation :=
  possible.filter (fun g => read (rotationClass (compose r g)) == symbol)

def markedWins {T : Type} [DecidableEq T] (read : RotationClass → T) (alphabet : List T) :
    Nat → Nat → List DiagonalRotation → Prop
  | 0, _, possible => possible.length ≤ 1
  | d+1, erasures, possible => possible.length ≤ 1 ∨
    ∃ r ∈ rotations,
      (∀ c ∈ alphabet, markedWins read alphabet d erasures (filterMatch read r c possible)) ∧
      (erasures ≠ 0 → markedWins read alphabet d (erasures-1) possible)

private def filterTranscript {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (symbols : List T) : List DiagonalRotation :=
  rotations.filter (fun g => transcript read refs g == symbols)

private theorem filterTranscript_nodup {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (symbols : List T) :
    (filterTranscript read refs symbols).Nodup := by
  have distinct : rotations.Nodup := by decide +kernel
  exact distinct.filter _

private theorem filterTranscript_length {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (symbols : List T) (unique : uniqueHistory read refs) :
    (filterTranscript read refs symbols).length ≤ 1 := by
  let compatible := filterTranscript read refs symbols
  have distinct := filterTranscript_nodup read refs symbols
  have single (g h : DiagonalRotation) (hg : g ∈ compatible) (hh : h ∈ compatible) : g = h := by
    simp only [compatible, filterTranscript, List.mem_filter, beq_iff_eq] at hg hh
    exact unique g hg.1 h hh.1 (hg.2.trans hh.2.symm)
  have short : compatible.length ≤ 1 := by
    change compatible.Nodup at distinct
    cases mem : compatible with
    | nil => decide
    | cons g tail =>
      cases tail with
      | nil => simp
      | cons h rest =>
        have eq := single g h (mem ▸ List.mem_cons_self) (mem ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have nd : (g :: h :: rest).Nodup := mem ▸ distinct
        subst h
        exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)
  exact short

private theorem filterTranscript_append {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (symbols : List T) (hlen : refs.length = symbols.length)
    (r : DiagonalRotation) (c : T) :
    filterMatch read r c (filterTranscript read refs symbols) =
      filterTranscript read (refs ++ [r]) (symbols ++ [c]) := by
  unfold filterMatch filterTranscript
  rw [List.filter_filter]
  apply List.filter_congr
  intro g _
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [beq_iff_eq, transcript, List.map_append, List.map_cons, List.map_nil]
  rw [List.append_eq_append_iff_of_size_eq_left (by simpa using hlen)]
  simp [and_comm]

private theorem play_schedule {T : Type} [DecidableEq T] (read : RotationClass → T) (alphabet : List T)
    (schedule processed : List DiagonalRotation) (history : List T) (e : Nat)
    (len : processed.length = history.length)
    (known : ∀ r ∈ schedule, r ∈ rotations) (unique : uniqueHistory read (processed ++ schedule)) :
    markedWins read alphabet (schedule.length + e) e (filterTranscript read processed history) := by
  induction depth : schedule.length + e generalizing schedule processed history e with
  | zero =>
    have ss : schedule = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst schedule
    exact filterTranscript_length read processed history (by simpa using unique)
  | succ d ih =>
    cases schedule with
    | nil =>
      have ready := filterTranscript_length read processed history (by simpa using unique)
      exact Or.inl ready
    | cons r rs =>
      apply Or.inr
      refine ⟨r, known r List.mem_cons_self, ?_, ?_⟩
      · intro symbol _
        rw [filterTranscript_append read processed history len r symbol]
        exact ih rs (processed ++ [r]) (history ++ [symbol]) e
          (by simp [len]) (fun q hq => known q (List.mem_cons_of_mem _ hq))
          (by simpa [List.append_assoc] using unique) (by simp at depth; omega)
      · intro positive
        have current := depth
        simp only [List.length_cons] at current
        exact ih (r :: rs) processed history (e-1) len known unique (by simp; omega)

private theorem marked_erasure_upper (e : Nat) :
    markedWins trace [3, -1, 0, 1] (4 + e) e rotations := by
  have known : ∀ r ∈ fourReferences, r ∈ rotations := by decide +kernel
  have init : filterTranscript trace [] [] = rotations := by
    simp [filterTranscript, transcript]
  have run := play_schedule trace [3, -1, 0, 1] fourReferences [] [] e rfl known
    (by simpa using four_traces)
  rw [init] at run
  exact run


private theorem split_length (r : DiagonalRotation) (gs : List DiagonalRotation) :
    (rotationClasses.map (fun c => (bucket c r gs).length)).sum = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [rotationClasses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    simp only [bucket] at ih ⊢
    simp only [List.filter_cons, List.length_cons]
    cases rotationClass (compose r g) <;> simp <;> omega

private def fullyResolved {d : Nat} : Strategy d → List DiagonalRotation → Prop
  | .stop, p => p.length ≤ 1
  | .query r follow, p => ∀ c ∈ rotationClasses, fullyResolved (follow c) (bucket c r.val p)

private theorem resolvedOccupancy {d : Nat} (s : Strategy d) (p : List DiagonalRotation)
    (h : fullyResolved s p) : occupied p s = p.length := by
  induction s generalizing p with
  | stop =>
    cases p with
    | nil => rfl
    | cons g gs =>
      change gs.length + 1 ≤ 1 at h
      obtain rfl : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rfl
  | query r follow ih =>
    simp only [occupied]
    rw [← split_length r.val p]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    exact ih c _ (h c hc)

private theorem padResolved (d : Nat) (p : List DiagonalRotation) (short : p.length ≤ 1) :
    ∃ s : Strategy d, fullyResolved s p := by
  induction d generalizing p with
  | zero => exact ⟨.stop, short⟩
  | succ d ih =>
    have id_mem : identity ∈ rotations := by decide +kernel
    have step (c : RotationClass) := ih (bucket c identity p) (Nat.le_trans (List.length_filter_le ..) short)
    exact ⟨.query ⟨identity, id_mem⟩ (fun c => Classical.choose (step c)),
      fun c _ => Classical.choose_spec (step c)⟩

private theorem resolve_no_fault (d : Nat) (p : List DiagonalRotation)
    (ready : markedWins id rotationClasses d 0 p) :
    ∃ s : Strategy d, fullyResolved s p := by
  induction d generalizing p with
  | zero => exact ⟨.stop, ready⟩
  | succ d ih =>
    rcases ready with finished | ⟨r, hr, outcomes, _⟩
    · exact padResolved (d+1) p finished
    · have branch (c : RotationClass) (hc : c ∈ rotationClasses) :=
        ih (bucket c r p) (outcomes c hc)
      let follow (c : RotationClass) := if hc : c ∈ rotationClasses then
        Classical.choose (branch c hc) else Classical.choose (padResolved d [] (by simp))
      refine ⟨.query ⟨r,hr⟩ follow, fun c hc => ?_⟩
      simpa only [follow, dite_eq_left hc] using Classical.choose_spec (branch c hc)

private theorem full_no_three : ¬ markedWins id rotationClasses 3 0 rotations := by
  intro possible
  obtain ⟨s, certified⟩ := resolve_no_fault 3 rotations possible
  have capacity := three_query_optimum.1 s
  rw [resolvedOccupancy s _ certified] at capacity
  have length : rotations.length = 24 := by decide +kernel
  omega

private theorem marked_erasure_lower (e : Nat) :
    ¬ markedWins id rotationClasses (3 + e) e rotations := by
  induction e with
  | zero => exact full_no_three
  | succ e ih =>
    intro possible
    rcases possible with short | ⟨_, _, _, erase⟩
    · exact (by decide : ¬ rotations.length ≤ 1) short
    · exact ih (erase (Nat.succ_ne_zero e))


private theorem distance_append {T : Type} [DecidableEq T] (read : RotationClass → T)
    (before after : List DiagonalRotation) (g h : DiagonalRotation) :
    distance read (before ++ after) g h =
      distance read before g h + distance read after g h := by
  simp [distance]

private theorem trace_refines_class (refs : List DiagonalRotation) (g h : DiagonalRotation) :
    distance trace refs g h ≤ distance id refs g h := by
  induction refs with
  | nil => rfl
  | cons r rs ih =>
    simp only [distance, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    simp only [separates, id_eq]
    by_cases hClass : rotationClass (compose r g) = rotationClass (compose r h)
    · simp [hClass]
    · by_cases hTrace : trace (rotationClass (compose r g)) = trace (rotationClass (compose r h)) <;>
        simp [hClass, hTrace]

private theorem pad_to (n k : Nat) (refs : List DiagonalRotation)
    (hr : ∀ x ∈ refs, x ∈ rotations) (size : refs.length ≤ n)
    (legal : minimumDistanceAtLeast id refs k) :
    ∃ padded : List DiagonalRotation, padded.length = n ∧
      (∀ x ∈ padded, x ∈ rotations) ∧ minimumDistanceAtLeast id padded k := by
  have named : identity ∈ rotations := by decide +kernel
  refine ⟨refs ++ List.replicate (n - refs.length) identity, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]; omega
  · intro r h
    rcases List.mem_append.mp h with h | h
    · exact hr r h
    · exact (List.eq_of_mem_replicate h).symm ▸ named
  · intro g hg h hh ne
    rw [distance_append]
    exact Nat.le_trans (legal g hg h hh ne) (Nat.le_add_right ..)

/-- With Hamming separation two for a marked erasure and three for an
unmarked substitution, the exact fixed-list lengths are six and ten.
The lower bound allows arbitrary repeated references and full classes.
The attaining lists need only traces. -/
theorem fixed_budgets :
    (∀ refs : List DiagonalRotation, (∀ r ∈ refs, r ∈ rotations) →
      refs.length ≤ 5 → ¬ minimumDistanceAtLeast id refs 2) ∧
    (∀ refs : List DiagonalRotation, (∀ r ∈ refs, r ∈ rotations) →
      refs.length ≤ 9 → ¬ minimumDistanceAtLeast id refs 3) ∧
    (∃ refs : List DiagonalRotation, refs.length = 6 ∧
      (∀ r ∈ refs, r ∈ rotations) ∧ minimumDistanceAtLeast trace refs 2 ∧
        minimumDistanceAtLeast id refs 2) ∧
    (∃ refs : List DiagonalRotation, refs.length = 10 ∧
      (∀ r ∈ refs, r ∈ rotations) ∧ minimumDistanceAtLeast trace refs 3 ∧
        minimumDistanceAtLeast id refs 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro refs hr size legal
    obtain ⟨long, len, mems, lower⟩ := pad_to 5 2 refs hr size legal
    exact impossible_five long mems len lower
  · intro refs hr size legal
    obtain ⟨long, len, mems, lower⟩ := pad_to 9 3 refs hr size legal
    exact impossible_nine long mems len lower
  · refine ⟨rotations.take 6, by decide +kernel, ?_, fixed_witnesses.1, ?_⟩
    · exact fun _ h => List.mem_of_mem_take h
    · intro g hg h hh ne
      exact Nat.le_trans (fixed_witnesses.1 g hg h hh ne) (trace_refines_class _ g h)
  · refine ⟨rotations.take 10, by decide +kernel, ?_, fixed_witnesses.2.1, ?_⟩
    · exact fun _ h => List.mem_of_mem_take h
    · intro g hg h hh ne
      exact Nat.le_trans (fixed_witnesses.2.1 g hg h hh ne) (trace_refines_class _ g h)

def fullScans : Nat → List DiagonalRotation
  | 0 => []
  | k+1 => rotations ++ fullScans k

private theorem repeated_witness {T : Type} [DecidableEq T] (read : RotationClass → T)
    (each : minimumDistanceAtLeast read rotations 10) (k : Nat) :
    minimumDistanceAtLeast read (fullScans k) (10*k) := by
  induction k with
  | zero => intro g hg h hh ne; simp [fullScans, distance]
  | succ k ih =>
    intro g hg h hh ne
    rw [fullScans, distance_append, Nat.mul_succ, Nat.add_comm (10*k)]
    exact Nat.add_le_add (each g hg h hh ne) (ih g hg h hh ne)

private theorem fullScans_mem (k : Nat) : ∀ r ∈ fullScans k, r ∈ rotations := by
  induction k with
  | zero => simp [fullScans]
  | succ k ih =>
    intro r h
    rcases List.mem_append.mp h with h | h
    · exact h
    · exact ih r h

private theorem fullScans_length (k : Nat) : (fullScans k).length = 24*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have len : rotations.length = 24 := by decide +kernel
    simp [fullScans, len, ih, Nat.mul_succ, Nat.add_comm]

/-- Repeating every reference the same number of times attains the sharp
relative bound for either readout. -/
theorem repeated_scan_optimum (k : Nat) :
    (fullScans k).length = 24*k ∧
    minimumDistanceAtLeast trace (fullScans k) (10*k) ∧
    minimumDistanceAtLeast id (fullScans k) (10*k) ∧
    (∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧ distance trace (fullScans k) g h = 10*k) ∧
    (∃ g ∈ rotations, ∃ h ∈ rotations, g ≠ h ∧ distance id (fullScans k) g h = 10*k) := by
  have ht := repeated_witness trace fixed_witnesses.2.2.1 k
  have hc := repeated_witness id fixed_witnesses.2.2.2 k
  have len := fullScans_length k
  have bound := fixed_relative_bound _ (fullScans_mem k)
  rw [len] at bound
  have number : 5*(24*k)/12 = 10*k := by omega
  rw [number] at bound
  obtain ⟨⟨g,hg,h,hh,ne,u⟩, ⟨g',hg',h',hh',ne',u'⟩⟩ := bound
  exact ⟨len, ht, hc, ⟨g,hg,h,hh,ne,Nat.le_antisymm u (ht g hg h hh ne)⟩,
    ⟨g',hg',h',hh',ne',Nat.le_antisymm u' (hc g' hg' h' hh' ne')⟩⟩


private theorem marked_refinement (d e : Nat) (fine coarse : List DiagonalRotation)
    (sub : fine.Sublist coarse)
    (run : markedWins trace [3, -1, 0, 1] d e coarse) :
    markedWins id rotationClasses d e fine := by
  induction d generalizing e fine coarse with
  | zero => exact Nat.le_trans sub.length_le run
  | succ d ih =>
    rcases run with stopped | ⟨r, hr, read, erased⟩
    · exact Or.inl (Nat.le_trans sub.length_le stopped)
    · refine Or.inr ⟨r, hr, ?_, fun epositive => ih (e-1) fine coarse sub (erased epositive)⟩
      intro c legal
      have stable : trace c ∈ ([3, -1, 0, 1] : List Int) := by cases c <;> decide
      apply ih e _ _ _ (read (trace c) stable)
      refine List.Sublist.trans (sub.filter _) ?_
      let first : DiagonalRotation → Bool := fun g => rotationClass (compose r g) == c
      let second : DiagonalRotation → Bool := fun g => trace (rotationClass (compose r g)) == trace c
      have imply (g : DiagonalRotation) : first g = true → second g = true :=
        fun h => beq_iff_eq.mpr (congrArg trace (beq_iff_eq.mp h))
      change (coarse.filter first).Sublist (coarse.filter second)
      have filtered : ∀ xs : List DiagonalRotation, (xs.filter first).Sublist (xs.filter second) := by
        intro xs
        induction xs with
        | nil => exact List.Sublist.slnil
        | cons g gs tail =>
          simp only [List.filter_cons]
          cases f : first g with
          | false =>
            cases s : second g with
            | false => simpa only [f, s, Bool.false_eq_true, ↓reduceIte] using tail
            | true => simpa only [f, s, Bool.false_eq_true, ↓reduceIte] using tail.cons g
          | true =>
            have h := imply g f
            simpa only [f, h, ↓reduceIte] using tail.cons_cons g
      exact filtered coarse

private theorem marked_trace_lower (d e : Nat) (read : markedWins trace [3, -1, 0, 1] d e rotations) :
    markedWins id rotationClasses d e rotations :=
  marked_refinement d e _ _ (List.Sublist.refl rotations) read

/-- A marked erasure can be retried, and a first erased reading gives
no state information. Four clean readings plus the erasure allowance are
necessary and sufficient for both alphabets. -/
theorem marked_erasure_optimum (e : Nat) :
    (¬ markedWins trace [3, -1, 0, 1] (3 + e) e rotations ∧
      markedWins trace [3, -1, 0, 1] (4 + e) e rotations) ∧
    (¬ markedWins id rotationClasses (3 + e) e rotations ∧
      markedWins id rotationClasses (4 + e) e rotations) := by
  have lower := marked_erasure_lower e
  have upper := marked_erasure_upper e
  exact ⟨⟨fun found => lower (marked_trace_lower _ _ found), upper⟩,
    ⟨lower, marked_trace_lower _ _ upper⟩⟩

private abbrev differences {T : Type} [DecidableEq T] {n : Nat} (a b : Fin n → T) :
    Finset (Fin n) := Finset.univ.filter fun i => a i ≠ b i

private theorem mem_differences {T : Type} [DecidableEq T] {n : Nat} {a b : Fin n → T}
    {i : Fin n} : i ∈ differences a b ↔ a i ≠ b i := by simp

private theorem marked_confusion {T : Type} [DecidableEq T] {n : Nat} (a b : Fin n → T) :
    hammingDist a b ≤ 1 ↔
      ∃ erased : Finset (Fin n), erased.card ≤ 1 ∧ ∀ i, i ∉ erased → a i = b i := by
  constructor
  · intro close
    refine ⟨differences a b, close, ?_⟩
    intro i intact
    exact Decidable.not_not.mp (fun ne => intact (mem_differences.mpr ne))
  · rintro ⟨erased, budget, intact⟩
    exact (Finset.card_le_card (by
      intro i hi
      exact Classical.byContradiction (fun outside => mem_differences.mp hi (intact i outside)) :
        differences a b ⊆ erased)).trans budget

private theorem substitution_confusion {T : Type} [DecidableEq T] {n : Nat} (a b : Fin n → T) :
    hammingDist a b ≤ 2 ↔
      ∃ received : Fin n → T, hammingDist a received ≤ 1 ∧ hammingDist b received ≤ 1 := by
  constructor
  · intro close
    by_cases hasDifference : (differences a b).Nonempty
    · obtain ⟨i, hi⟩ := hasDifference
      let received (j : Fin n) := if j = i then b j else a j
      refine ⟨received, ?_, ?_⟩
      · have inside : differences a received ⊆ {i} := by
          intro j hj
          rw [Finset.mem_singleton]
          by_contra ne
          exact mem_differences.mp hj (by simp [received, ne])
        exact (Finset.card_le_card inside).trans (by simp)
      · have inside : differences b received ⊆ (differences a b).erase i := by
          intro j hj
          have ne : j ≠ i := fun eq => mem_differences.mp hj (by simp [received, eq])
          exact Finset.mem_erase.mpr ⟨ne, mem_differences.mpr (by
            have different := mem_differences.mp hj
            simpa [received, ne] using Ne.symm different)⟩
        have count : (differences a b).card = hammingDist a b := rfl
        have remaining := Finset.card_erase_of_mem hi
        have bound := Finset.card_le_card inside
        change (differences b received).card ≤ 1
        omega
    · have heq : a = b := by
        apply eq_of_hammingDist_eq_zero
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hasDifference)
      exact ⟨a, by simp, by simp [heq]⟩
  · rintro ⟨received, ha, hb⟩
    have bound := hammingDist_triangle a received b
    rw [hammingDist_comm received b] at bound
    omega


/-- The report at each coordinate of a fixed schedule. -/
def word {T : Type} (read : RotationClass → T)
    (refs : List DiagonalRotation) (g : DiagonalRotation) (i : Fin refs.length) : T :=
  read (rotationClass (compose refs[i.val] g))

private theorem word_distance {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (g h : DiagonalRotation) :
    hammingDist (word read refs g) (word read refs h) = distance read refs g h := by
  induction refs with
  | nil => simp [hammingDist, distance]
  | cons r refs ih =>
    unfold hammingDist at ih ⊢
    let differs (i : Fin (refs.length + 1)) :=
      word read (r :: refs) g i ≠ word read (r :: refs) h i
    change (Finset.univ.filter differs).card = distance read (r :: refs) g h
    have split := Fin.card_filter_univ_succ' differs
    rw [split]
    change (if read (rotationClass (compose r g)) ≠ read (rotationClass (compose r h))
      then 1 else 0) + (Finset.univ.filter fun i : Fin refs.length =>
        word read refs g i ≠ word read refs h i).card = distance read (r :: refs) g h
    rw [ih]
    simp only [distance, List.map_cons, List.sum_cons, separates]
    by_cases eq : read (rotationClass (compose r g)) = read (rotationClass (compose r h)) <;> simp [eq]

/-- Two hidden rotations can give an identical report with one marked
erasure exactly at distance at most one. They can give an identical
report with one unmarked substitution exactly at distance at most two. -/
theorem fixed_fault_criteria {T : Type} [DecidableEq T] (read : RotationClass → T)
    (refs : List DiagonalRotation) (g h : DiagonalRotation) :
    (distance read refs g h ≤ 1 ↔
      ∃ erased : Finset (Fin refs.length), erased.card ≤ 1 ∧
        ∀ i, i ∉ erased → word read refs g i = word read refs h i) ∧
    (distance read refs g h ≤ 2 ↔
      ∃ received : Fin refs.length → T,
        hammingDist (word read refs g) received ≤ 1 ∧
        hammingDist (word read refs h) received ≤ 1) := by
  rw [← word_distance]
  exact ⟨marked_confusion _ _, substitution_confusion _ _⟩

end D5.S3.Geometry.UnitQuaternions.Holonomy.OctantDistanceAndErasures

/- GID: D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.claim; result=D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.result; claim=D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.claim
   digest: Refutes the eventual k = 5 equality of CayleyPy-4 Conjecture 16 for both central eccentricity and graph diameter using the unequal formula values for swapped counts at N = 8t + 3. -/

/-
proof_shape: rotate_window: bind-only, window normalization for step_reverse.
proof_shape: step_complement: bind-only, mapping over list operations for diam_swap and ecc_swap.
proof_shape: reverse_window: bind-only, rotation and length normalization for step_reverse.
proof_shape: step_reverse: bind-only, normalization at the reflected window for ecc_swap.
proof_shape: reach_transport: content, induction transporting every reachability budget for
  diam_swap and ecc_swap.
proof_shape: complement_involution: bind-only, map normalization for diam_swap and
  reverseComplement_involution.
proof_shape: reverseComplement_involution: bind-only, map and reversal normalization for ecc_swap.
proof_shape: complement_vertex: bind-only, the count of a mapped letter and its complementary
  count for diam_swap and reverseComplement_vertex.
proof_shape: reverseComplement_vertex: bind-only, invariance under reversal and
  complement_vertex for ecc_swap.
proof_shape: reverseComplement_normalWord: bind-only, normalization of the two constant
  blocks for ecc_swap.
proof_shape: diam_swap, ecc_swap: content, budget-set equality via reach_transport for result.
proof_shape: formula_values: bind-only, floor and polynomial normalization for result.
proof_shape: result: content, the transported budget sets identify the two graph statistics
  at complementary counts for which the formula values differ.
The definitions reverseComplement and eventual are used in the transport and cutoff arguments,
respectively. The public definition claim is used by result.
escape_witness: reach_transport, proved by induction on the budget in the frozen Reach relation.
admission_basis: escape-witness (issue #37866, five-cycle clause of #10252).
The public result is the designated refutation result (basis=refutes) and is exempt from
four-slot escape registration (CLAUDE.md §3.9).
-/

import D5.S3.Combinatorics.ShrunkenGrassmannianConjectureSixteenRefutation
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.ShrunkenGrassmannian.FiveCycleRefutation

open D5.S3.Combinatorics.ShrunkenGrassmannianThreeCycleDiameter
  (rotL rotR Step Reach IsVertex ecc diam)
open D5.S3.Combinatorics.ShrunkenGrassmannianConjectureSixteenRefutation (formulaFive)
open D5.S3.ConceptDynamics.Completion.CommutingCompletionExchange (normalWord)

private theorem rotate_window (u w v : List Bool) (k : ℕ) (hw : w.length = k) :
    rotL k u.length (u ++ w ++ v) = u ++ w.rotate 1 ++ v ∧
    rotR k u.length (u ++ w ++ v) = u ++ w.rotate (k - 1) ++ v := by
  subst k
  simp [rotL, rotR, List.append_assoc]

private theorem step_complement {k : ℕ} {x y : List Bool} (h : Step k x y) :
    Step k (x.map Bool.not) (y.map Bool.not) := by
  obtain ⟨i, hi, hy⟩ := h
  refine ⟨i, by simpa using hi, ?_⟩
  rcases hy with rfl | rfl
  · left
    simp [rotL, List.map_take, List.map_drop]
  · right
    simp [rotR, List.map_take, List.map_drop]

private theorem reverse_window (w : List Bool) :
    (w.rotate 1).reverse = w.reverse.rotate (w.length - 1) ∧
    (w.rotate (w.length - 1)).reverse = w.reverse.rotate 1 := by
  by_cases hw : 1 < w.length
  · rw [List.reverse_rotate, List.reverse_rotate, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (show w.length - 1 < w.length by omega)]
    rw [show w.length - (w.length - 1) = 1 by omega]
    exact ⟨rfl, rfl⟩
  · cases w with
    | nil => simp
    | cons a w =>
      have ht : w.length = 0 := by
        simp only [List.length_cons] at hw
        omega
      simp [List.length_eq_zero_iff.mp ht]

private theorem step_reverse {k : ℕ} {x y : List Bool} (h : Step k x y) :
    Step k x.reverse y.reverse := by
  obtain ⟨i, hi, hy⟩ := h
  let u := x.take i
  let w := (x.drop i).take k
  let v := x.drop (i + k)
  have hu : u.length = i := by
    simp [u, Nat.min_eq_left (show i ≤ x.length by omega)]
  have hw : w.length = k := by
    simp [w, Nat.min_eq_left (show k ≤ x.length - i by omega)]
  have hx : u ++ w ++ v = x := by
    simp [u, w, v, List.append_assoc]
  have hrot := rotate_window u w v k hw
  rw [hx, hu] at hrot
  refine ⟨v.length, ?_, ?_⟩
  · rw [← hx]
    simp only [List.length_reverse, List.length_append, hw]
    omega
  · rw [← hx, List.reverse_append, List.reverse_append, ← List.append_assoc,
      ← List.length_reverse (as := v)]
    have hreflect := rotate_window v.reverse w.reverse u.reverse k (by simpa using hw)
    obtain ⟨hleft, hright⟩ := reverse_window w
    rw [hw] at hleft hright
    rcases hy with rfl | rfl
    · right
      rw [hrot.1, hreflect.2]
      simp [List.reverse_append, List.append_assoc, hleft]
    · left
      rw [hrot.2, hreflect.1]
      simp [List.reverse_append, List.append_assoc, hright]

private def reverseComplement (x : List Bool) : List Bool :=
  x.reverse.map Bool.not

private theorem reach_transport {k : ℕ} {f : List Bool → List Bool}
    (hf : ∀ {x y}, Step k x y → Step k (f x) (f y))
    (hinv : ∀ x, f (f x) = x) (m : ℕ) (x y : List Bool) :
    Reach k m (f x) (f y) ↔ Reach k m x y := by
  have forward : ∀ (n : ℕ) {a b}, Reach k n a b → Reach k n (f a) (f b) := by
    intro n
    induction n with
    | zero => intro a b h; exact congrArg f h
    | succ n ih =>
      intro a b h
      rcases h with h | ⟨z, hz, hzb⟩
      · exact Or.inl (ih h)
      · exact Or.inr ⟨f z, ih hz, hf hzb⟩
  exact ⟨fun h => by simpa only [hinv] using forward m h, forward m⟩

private theorem complement_involution (x : List Bool) :
    (x.map Bool.not).map Bool.not = x := by
  simp [List.map_map, Function.comp_def]

private theorem reverseComplement_involution (x : List Bool) :
    reverseComplement (reverseComplement x) = x := by
  simpa [reverseComplement, List.map_reverse] using complement_involution x

private theorem complement_vertex {L N : ℕ} {x : List Bool} (hx : IsVertex L N x) :
    IsVertex (N - L) N (x.map Bool.not) := by
  obtain ⟨hlen, hcount⟩ := hx
  have hflip : (x.map Bool.not).count false = x.count true := by
    clear hlen hcount
    induction x with
    | nil => rfl
    | cons a x ih => cases a <;> simp [ih]
  have hsum := List.count_false_add_count_true x
  exact ⟨by simpa using hlen, by omega⟩

private theorem reverseComplement_vertex {L N : ℕ} {x : List Bool} (hx : IsVertex L N x) :
    IsVertex (N - L) N (reverseComplement x) :=
  complement_vertex (x := x.reverse) ⟨by simpa using hx.1, by simpa using hx.2⟩

private theorem reverseComplement_normalWord (L M : ℕ) :
    reverseComplement (normalWord L M) = normalWord M L := by
  simp [reverseComplement, normalWord]

private theorem diam_swap (k L N : ℕ) (hL : L ≤ N) :
    diam k L N = diam k (N - L) N := by
  have hswap : N - (N - L) = L := by omega
  unfold diam
  congr 1
  ext m
  change (∀ x y, IsVertex L N x → IsVertex L N y → Reach k m x y) ↔
    (∀ x y, IsVertex (N - L) N x → IsVertex (N - L) N y → Reach k m x y)
  constructor
  · intro h x y hx hy
    apply (reach_transport step_complement complement_involution m x y).1
    exact h _ _ (hswap ▸ complement_vertex hx) (hswap ▸ complement_vertex hy)
  · intro h x y hx hy
    apply (reach_transport step_complement complement_involution m x y).1
    exact h _ _ (complement_vertex hx) (complement_vertex hy)

private theorem ecc_swap (k L N : ℕ) (hL : L ≤ N) :
    ecc k L N = ecc k (N - L) N := by
  have hswap : N - (N - L) = L := by omega
  have transport := reach_transport (k := k) (f := reverseComplement)
    (fun h => step_complement (step_reverse h)) reverseComplement_involution
  unfold ecc
  congr 1
  ext m
  change (∀ y, IsVertex L N y → Reach k m (normalWord L (N - L)) y) ↔
    (∀ y, IsVertex (N - L) N y → Reach k m (normalWord (N - L) (N - (N - L))) y)
  rw [hswap]
  constructor
  · intro h y hy
    apply (transport m (normalWord (N - L) L) y).1
    rw [reverseComplement_normalWord]
    exact h _ (hswap ▸ reverseComplement_vertex hy)
  · intro h y hy
    apply (transport m (normalWord L (N - L)) y).1
    rw [reverseComplement_normalWord]
    exact h _ (reverseComplement_vertex hy)

private theorem formula_values (t : ℕ) :
    formulaFive (4 * t + 1) (8 * t + 3) = 4 * t ^ 2 + 3 * t + 1 ∧
    formulaFive (4 * t + 2) (8 * t + 3) = 4 * t ^ 2 + 3 * t + 2 := by
  have hn : (8 * t + 3) % 4 ≠ 2 := by omega
  have hna : (4 * t + 1) * (8 * t + 3) + 2 = 4 * (8 * t ^ 2 + 5 * t + 1) + 1 := by ring
  have hnb : (4 * t + 2) * (8 * t + 3) + 2 = 4 * (8 * t ^ 2 + 7 * t + 2) := by ring
  have ha : (4 * t + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by ring
  have hb : (4 * t + 2) ^ 2 = 8 * (2 * t ^ 2 + 2 * t) + 4 := by ring
  simp only [formulaFive, hn, and_false, ite_false, Nat.sub_zero, hna, hnb, ha, hb]
  constructor <;> omega

private def eventual (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ L N : ℕ, C ≤ L → C ≤ N - L → L ≤ N → 5 < N →
    D 5 L N = formulaFive L N

/-- The five-cycle formula holds eventually under at least one reading of the diameter. -/
def claim : Prop := eventual ecc ∨ eventual diam

/-- Neither reading satisfies the eventual five-cycle formula of CayleyPy-4 Conjecture 16. -/
theorem result : ¬ claim := by
  have refute (D : ℕ → ℕ → ℕ → ℕ)
      (swap : ∀ L N, L ≤ N → D 5 L N = D 5 (N - L) N) : ¬ eventual D := by
    rintro ⟨C, h⟩
    let t := C + 1
    have hab : 8 * t + 3 - (4 * t + 1) = 4 * t + 2 := by omega
    have hsym := swap (4 * t + 1) (8 * t + 3) (by omega)
    rw [hab] at hsym
    have ha := h (4 * t + 1) (8 * t + 3) (by dsimp [t]; omega) (by dsimp [t]; omega)
      (by omega) (by dsimp [t]; omega)
    have hb := h (4 * t + 2) (8 * t + 3) (by dsimp [t]; omega) (by dsimp [t]; omega)
      (by omega) (by dsimp [t]; omega)
    rw [ha, hb, (formula_values t).1, (formula_values t).2] at hsym
    omega
  rintro (h | h)
  · exact refute ecc (ecc_swap 5) h
  · exact refute diam (diam_swap 5) h

end D5.S3.Combinatorics.ShrunkenGrassmannian.FiveCycleRefutation

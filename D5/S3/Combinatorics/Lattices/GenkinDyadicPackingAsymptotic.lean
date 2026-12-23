/- GID: D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Uniform upper bounds for Genkin dyadic-difference packings. -/

import D5.S3.Combinatorics.Lattices.GenkinDyadicPackingCounts
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card

/-! Uniform upper bounds for packings in Genkin’s zero-sum lattice. -/

open scoped BigOperators Topology
open Filter

namespace GenkinPacking

open Counts

private theorem opposite_gaps {n : ℕ} {x y : Coord n} (hx : InA x) (hy : InA y)
    (hxy : x ≠ y) (hp : parity x = parity y) :
    ∃ i j, 2 ≤ x i - y i ∧ x j - y j ≤ -2 := by
  have hsum : ∑ i, (x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, hx, hy, sub_zero]
  have hnz : ∃ i ∈ (Finset.univ : Finset (Fin n)), x i - y i ≠ 0 := by
    by_contra! hnz
    exact hxy (funext fun i => sub_eq_zero.mp (hnz i (Finset.mem_univ i)))
  obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum hnz
  obtain ⟨j, _, hj⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero _ hsum hnz
  have hpi := (parity_eq_iff x y).mp hp i
  have hpj := (parity_eq_iff x y).mp hp j
  exact ⟨i, j, by omega, by omega⟩

/-- A dyadic difference with an odd coordinate is already in the undilated difference set. -/
private theorem inD_of_parity_ne {n : ℕ} {x y : Coord n}
    (h : InDyadicD (x - y)) (hp : parity x ≠ parity y) : InD (x - y) := by
  obtain ⟨k, z, hz, heq⟩ := h
  cases k with
  | zero =>
    rw [heq]
    simpa using hz
  | succ k =>
    exfalso
    apply hp
    apply (parity_eq_iff x y).mpr
    intro i
    have hcoord := congrFun heq i
    change x i - y i = (2 : ℤ)^(k + 1) * z i at hcoord
    rw [pow_succ, mul_right_comm] at hcoord
    omega

private theorem inD_bounds {d : ℕ} {z : Coord (d + 1)} (hz : InD z) (i : Fin (d + 1)) :
    -(d : ℤ) ≤ z i ∧ z i ≤ d := by
  classical
  let other := (Finset.univ : Finset (Fin (d + 1))).erase i
  have hcard : other.card = d := by simp [other]
  have hsum : (∑ j ∈ other, z j) + z i = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hz.1
  rcases hz.2 with h | h
  · have hrest : -(d : ℤ) ≤ ∑ j ∈ other, z j := by
      simpa [hcard] using Finset.sum_le_sum (s := other) (fun j _ => h j)
    have hi := h i
    cases d with
    | zero =>
      have hzero : z i = 0 := by simpa [InA, Fin.eq_zero i] using hz.1
      simp [hzero]
    | succ d => constructor <;> omega
  · have hrest : (∑ j ∈ other, z j) ≤ d := by
      simpa [hcard] using Finset.sum_le_sum (s := other) (fun j _ => h j)
    have hi := h i
    cases d with
    | zero =>
      have hzero : z i = 0 := by simpa [InA, Fin.eq_zero i] using hz.1
      simp [hzero]
    | succ d => constructor <;> omega

/-- A subset of the zero-sum lattice with all differences in the dyadic union. -/
def Feasible {n : ℕ} (P : Set (Coord n)) : Prop :=
  (∀ x ∈ P, InA x) ∧ ∀ x ∈ P, ∀ y ∈ P, InDyadicD (x - y)

private theorem diameter_bound {d : ℕ} {P : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P))
    {a b : Coord (d + 1)} (ha : a ∈ P) (hb : b ∈ P) (hab : parity a ≠ parity b)
    {x y : Coord (d + 1)} (hx : x ∈ P) (hy : y ∈ P) (i : Fin (d + 1)) :
    x i - y i ≤ 2 * (d : ℤ) := by
  by_cases hxy : parity x = parity y
  · obtain ⟨z, hz, h⟩ : ∃ z ∈ P, parity x ≠ parity z := by
      by_cases hxa : parity x = parity a
      · exact ⟨b, hb, hxa ▸ hab⟩
      · exact ⟨a, ha, hxa⟩
    have hh : parity y ≠ parity z := hxy ▸ h
    have hxz := inD_bounds (inD_of_parity_ne (hP.2 x hx z hz) h) i
    have hyz := inD_bounds (inD_of_parity_ne (hP.2 y hy z hz) hh) i
    change -(d : ℤ) ≤ x i - z i ∧ x i - z i ≤ d at hxz
    change -(d : ℤ) ≤ y i - z i ∧ y i - z i ≤ d at hyz
    omega
  · have h := (inD_bounds (inD_of_parity_ne (hP.2 x hx y hy) hxy) i).2
    change x i - y i ≤ d at h
    omega

/-- At most `(d+1)²(2d+1)²` parity classes have two or more points in any
feasible packing on `d+1` coordinates, including a packing in a single class. -/
private theorem card_repeated_parity_le {d : ℕ} (P : Finset (Coord (d + 1))) (hP : Feasible (SetLike.coe P)) :
    (repeatedLabels P parity).card ≤ (d+1)^2 * (2*d+1)^2 := by
  classical
  by_cases hclasses : ∃ a ∈ P, ∃ b ∈ P, parity a ≠ parity b
  · obtain ⟨a, ha, b, hb, hab⟩ := hclasses
    have hnonempty (i : Fin (d + 1)) : (P.image fun x => x i).Nonempty :=
      ⟨a i, Finset.mem_image_of_mem _ ha⟩
    let lower (i : Fin (d + 1)) := (P.image fun x => x i).min' (hnonempty i)
    have hbox : ∀ x ∈ P, ∀ i, lower i ≤ x i ∧ x i ≤ lower i + (↑(2*d) : ℤ) := by
      intro x hx i
      refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx), ?_⟩
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hnonempty i))
      change y i = lower i at heq
      have h := diameter_bound hP ha hb hab hx hy i
      omega
    have hcross (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hxy : parity x ≠ parity y) :=
      (inD_of_parity_ne (hP.2 x hx y hy) hxy).2
    have hgap : ∀ c ∈ repeatedLabels P parity, ∃ x ∈ P, ∃ y ∈ P,
        parity x = c ∧ parity y = c ∧ ∃ i j, 2 ≤ x i - y i ∧ x j - y j ≤ -2 := by
      intro c hc
      have hf := (Finset.mem_filter.mp hc).2
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hf
      obtain ⟨hx, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hyc⟩ := Finset.mem_filter.mp hy
      exact ⟨x, hx, y, hy, hxc, hyc, opposite_gaps (hP.1 x hx) (hP.1 y hy) hxy (hxc.trans hyc.symm)⟩
    simpa using card_repeatedLabels_le P parity id lower (2*d) hbox hcross hgap
  · have hsmall : (repeatedLabels P parity).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro c e hc he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      by_contra hxy
      exact hclasses ⟨x, hx, y, hy, hxy⟩
    exact hsmall.trans (Nat.mul_pos (by positivity) (by positivity))

/-- A zero-sum vector's full parity word is determined by its tail. -/
private theorem card_parity_le {d : ℕ} (P : Finset (Coord (d + 1)))
    (hP : ∀ x ∈ P, InA x) : (P.image parity).card ≤ 2^d := by
  classical
  let tail (b : Fin (d + 1) → Fin 2) (i : Fin d) := b i.succ
  calc
    (P.image parity).card ≤ Fintype.card (Fin d → Fin 2) := by
      refine Finset.card_le_card_of_injOn tail (t := Finset.univ) (by simp [Set.MapsTo]) ?_
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hsx : x 0 + ∑ i : Fin d, x i.succ = 0 :=
        (Fin.sum_univ_succ _).symm.trans (hP x hx)
      have hsy : y 0 + ∑ i : Fin d, y i.succ = 0 :=
        (Fin.sum_univ_succ _).symm.trans (hP y hy)
      have hsum : ∑ i : Fin d, (x i.succ - y i.succ) =
          2 * ∑ i : Fin d, ((x i.succ - y i.succ) / 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have h := congrArg (fun t : Fin d → Fin 2 => (t i).val) hab
        change (x i.succ % 2).toNat = (y i.succ % 2).toNat at h
        omega
      rw [Finset.sum_sub_distrib] at hsum
      apply (parity_eq_iff x y).mpr
      refine Fin.cases (by omega) (fun i => ?_)
      have h := congrArg (fun t : Fin d → Fin 2 => (t i).val) hab
      change (x i.succ % 2).toNat = (y i.succ % 2).toNat at h
      omega
    _ = 2^d := by simp

private theorem sum_zero_of_two_smul {n : ℕ} {z : Coord n} (hz : InA ((2 : ℤ) • z)) :
    InA z := by
  change ∑ i, 2 * z i = 0 at hz
  rw [← Finset.mul_sum] at hz
  change ∑ i, z i = 0
  omega

/-- Dividing a feasible difference by two preserves feasibility whenever the
coordinates are divisible by two. -/
private theorem inDyadicD_of_two_smul {n : ℕ} {z : Coord n} (h : InDyadicD ((2 : ℤ) • z)) :
    InDyadicD z := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, 0, ⟨by simp [InA], Or.inl fun _ => by simp⟩, by simp⟩
  obtain ⟨k, w, hw, heq⟩ := h
  cases k with
  | zero =>
    have hw' : InD ((2 : ℤ) • z) := by
      rw [heq]
      simpa using hw
    have hp : parity ((2 : ℤ) • z) = parity (0 : Coord n) := by
      apply (parity_eq_iff _ _).mpr
      intro i
      change (2 * z i) % 2 = 0 % 2
      omega
    have hn : (2 : ℤ) • z ≠ 0 := by
      intro hh
      apply hz
      funext i
      have hi := congrFun hh i
      change 2 * z i = 0 at hi
      change z i = 0
      omega
    have hzero : InA (0 : Coord n) := by simp [InA]
    obtain ⟨i, j, hi, hj⟩ := opposite_gaps hw'.1 hzero hn hp
    rcases hw'.2 with h | h
    · have h' := h j
      simp only [Pi.zero_apply, sub_zero] at hj
      omega
    · have h' := h i
      simp only [Pi.zero_apply, sub_zero] at hi
      omega
  | succ k =>
    refine ⟨k, w, hw, ?_⟩
    funext i
    have hi := congrFun heq i
    change 2 * z i = (2 : ℤ)^(k+1) * w i at hi
    rw [pow_succ', mul_assoc] at hi
    change z i = (2 : ℤ)^k * w i
    omega

/-- Translate by an anchor and take the coordinatewise quotient by two. -/
private def halfShift {n : ℕ} (a x : Coord n) : Coord n := fun i => (x i - a i) / 2

private theorem two_halfShift_eq_sub {n : ℕ} {x a : Coord n} (hx : parity x = parity a) :
    (2 : ℤ) • halfShift a x = x - a := by
  funext i
  have hi := (parity_eq_iff x a).mp hx i
  change 2 * ((x i - a i) / 2) = x i - a i
  omega

private theorem halfShift_image_feasible {n : ℕ} {P : Finset (Coord n)}
    (hP : Feasible (SetLike.coe P)) {a : Coord n} (ha : InA a)
    (hclass : ∀ x ∈ P, parity x = parity a) : Feasible (SetLike.coe (P.image (halfShift a))) := by
  have hlin (x) (hx : x ∈ P) := two_halfShift_eq_sub (hclass x hx)
  constructor
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    apply sum_zero_of_two_smul
    rw [hlin x hx]
    change ∑ i, (x i - a i) = 0
    rw [Finset.sum_sub_distrib, hP.1 x hx, ha, sub_zero]
  · intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    apply inDyadicD_of_two_smul
    rw [smul_sub, hlin x hx, hlin y hy, sub_sub_sub_cancel_right]
    exact hP.2 x hx y hy

private theorem card_halfShift_image {n : ℕ} (P : Finset (Coord n)) (a : Coord n)
    (hclass : ∀ x ∈ P, parity x = parity a) : (P.image (halfShift a)).card = P.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hsub : x - a = y - a := by
    rw [← two_halfShift_eq_sub (hclass x hx), ← two_halfShift_eq_sub (hclass y hy), hxy]
  exact sub_left_injective hsub

/-- The upper bound on a single primary parity class in a feasible packing
having a point in another class. -/
private theorem card_primary_fiber_le {d : ℕ} (P : Finset (Coord (d + 1))) (hP : Feasible (SetLike.coe P))
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y) :
    (P.filter fun x => parity x = parity a).card ≤
      2^d + (d+1)^2 * (2*d+1)^2 * (2 * (d+1 + (d+1)/4).choose ((d+1)/4)) := by
  let C := P.filter fun x => parity x = parity a
  let Q := C.image (halfShift a)
  have hclass (x) (hx : x ∈ C) : parity x = parity a := (Finset.mem_filter.mp hx).2
  have hC : Feasible (SetLike.coe C) :=
    ⟨fun x hx => hP.1 x (Finset.mem_filter.mp hx).1,
      fun x hx y hy => hP.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩
  have hQ := halfShift_image_feasible hC (hP.1 a ha) hclass
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    apply inD_of_parity_ne (hP.2 x (Finset.mem_filter.mp hx).1 y hy)
    rwa [hclass x hx]
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y b (fun q hq _ => hD q hq))
  rw [card_halfShift_image C a hclass] at hcount
  exact hcount.trans (Nat.add_le_add (card_parity_le Q hQ.1)
    (Nat.mul_le_mul (card_repeated_parity_le Q hQ) (Nat.sub_le _ _)))

/-- A feasible packing of at least two points has a cardinality-preserving
normalization that occupies at least two parity classes. -/
private theorem exists_normalized_feasible {n : ℕ} (P : Finset (Coord n)) (hP : Feasible (SetLike.coe P))
    (hcard : 1 < P.card) :
    ∃ Q : Finset (Coord n), Feasible (SetLike.coe Q) ∧ Q.card = P.card ∧
      ∃ x ∈ Q, ∃ y ∈ Q, parity x ≠ parity y := by
  have normalize (m : ℕ) (P : Finset (Coord n)) (hP : Feasible (SetLike.coe P))
      (x : Coord n) (hx : x ∈ P) (y : Coord n) (hy : y ∈ P)
      (i : Fin n) (hm : (x i - y i).natAbs = m) (hpos : 0 < m) :
      ∃ Q : Finset (Coord n), Feasible (SetLike.coe Q) ∧ Q.card = P.card ∧
        ∃ a ∈ Q, ∃ b ∈ Q, parity a ≠ parity b := by
    induction m using Nat.strong_induction_on generalizing P x y with
    | h m ih =>
      by_cases hclasses : ∃ a ∈ P, ∃ b ∈ P, parity a ≠ parity b
      · exact ⟨P, hP, rfl, hclasses⟩
      · have hclass (z) (hz : z ∈ P) : parity z = parity y := by
          by_contra hn
          exact hclasses ⟨z, hz, y, hy, hn⟩
        let Q := P.image (halfShift y)
        have hQ := halfShift_image_feasible hP (hP.1 y hy) hclass
        have hQcard := card_halfShift_image P y hclass
        have hgap : x i - y i =
            2 * (halfShift y x i - halfShift y y i) := by
          have hi := congrFun (two_halfShift_eq_sub (hclass x hx)) i
          change 2 * halfShift y x i = x i - y i at hi
          have hzero : halfShift y y i = 0 := by simp [halfShift]
          omega
        have hm2 : m = 2 * (halfShift y x i - halfShift y y i).natAbs := by
          rw [← hm, hgap, Int.natAbs_mul]
          rfl
        obtain ⟨R, hR, hRcard, hRclasses⟩ :=
          ih _ (by omega) Q hQ (halfShift y x) (Finset.mem_image_of_mem _ hx)
            (halfShift y y) (Finset.mem_image_of_mem _ hy) rfl (by omega)
        exact ⟨R, hR, hRcard.trans hQcard, hRclasses⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hcoord : ∃ i, x i ≠ y i := by
    by_contra! heq
    exact hxy (funext heq)
  obtain ⟨i, hi⟩ := hcoord
  exact normalize _ P hP x hx y hy i rfl (by omega)

/-- A subset of one primary class lying near two centers has at most the
midpoint count of secondary labels plus the contribution of repeated labels. -/
private theorem card_primary_subset_near_two_centers_le {d : ℕ}
    {P C : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P)) (hC : C ⊆ P)
    {a y z : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hclass : ∀ x ∈ C, parity x = parity a)
    (I : Finset (Fin (d + 1))) (r s : ℕ) (hdiff : ∀ i ∈ I, y i ≠ z i)
    (hnearY : ∀ x ∈ C, (Finset.univ.filter fun i => |x i - y i| ≠ 1).card ≤ r)
    (hnearZ : ∀ x ∈ C, (Finset.univ.filter fun i => |x i - z i| ≠ 1).card ≤ s) :
    C.card ≤ (2^(d+1 - I.card) * ∑ k ∈ Finset.range (r+s+1), I.card.choose k) +
      (d+1)^2 * (2*d+1)^2 * (2 * (d+1 + (d+1)/4).choose ((d+1)/4)) := by
  let Q := C.image (halfShift a)
  have hCfeasible : Feasible (SetLike.coe C) :=
    ⟨fun x hx => hP.1 x (hC hx), fun x hx y hy => hP.2 x (hC hx) y (hC hy)⟩
  have hQ := halfShift_image_feasible hCfeasible (hP.1 a ha) hclass
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    exact inD_of_parity_ne (hP.2 x (hC hx) y hy) ((hclass x hx).trans_ne hay)
  have hlabels := card_binary_image_le_of_two_centers C id
    (fun i value => parity (fun j => (value - a j) / 2) i) y z I r s hdiff
    (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter
      (fun i => |x i - y i| ≠ 1) (Finset.subset_univ I))).trans
      (hnearY x hx))
    (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter
      (fun i => |x i - z i| ≠ 1) (Finset.subset_univ I))).trans
      (hnearZ x hx))
  change (C.image (parity ∘ halfShift a)).card ≤ _ at hlabels
  rw [← Finset.image_image, Fintype.card_fin] at hlabels
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y b (fun q hq _ => hD q hq))
  rw [card_halfShift_image C a hclass] at hcount
  exact hcount.trans (Nat.add_le_add hlabels
    (Nat.mul_le_mul (card_repeated_parity_le Q hQ) (Nat.sub_le _ _)))

/-- The secondary parity label of a point relative to the primary anchor. -/
private def secondaryLabel {n : ℕ} (a x : Coord n) : Fin n → Fin 2 := parity (halfShift a x)

/-- The binary word obtained by changing every bit. -/
private def flipBits {n : ℕ} (b : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if b i = 0 then 1 else 0

/-- The coordinates at a distance other than one from a center. -/
private def nonunitCoords {n : ℕ} (x y : Coord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => |x i - y i| ≠ 1

private theorem parity_at_eq_iff {n : ℕ} (x y : Coord n) (i : Fin n) :
    parity x i = parity y i ↔ x i % 2 = y i % 2 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change (x i % 2).toNat = (y i % 2).toNat at hv
    omega
  · intro h
    exact Fin.ext (by simp [parity, h])

/-- Any subset of a primary class with an exterior center has at most its
secondary label count plus the uniform excess for repeated labels. -/
private theorem card_le_secondary_image_add {d : ℕ}
    {P S : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P)) (hS : S ⊆ P)
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hclass : ∀ x ∈ S, parity x = parity a) :
    S.card ≤ (S.image (secondaryLabel a)).card + secondaryExcess (d + 1) := by
  classical
  let Q := S.image (halfShift a)
  have hQ : Feasible (SetLike.coe Q) := by
    constructor
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      have hsum : ∑ i, ((2 : ℤ) • halfShift a x) i = 0 := by
        rw [two_halfShift_eq_sub (hclass x hx)]
        change ∑ i, (x i - a i) = 0
        rw [Finset.sum_sub_distrib, hP.1 x (hS hx), hP.1 a ha, sub_zero]
      change (∑ i, 2 * halfShift a x i) = 0 at hsum
      rw [← Finset.mul_sum] at hsum
      change (∑ i, halfShift a x i) = 0
      omega
    · intro q hq r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      apply inDyadicD_of_two_smul
      rw [smul_sub, two_halfShift_eq_sub (hclass x hx), two_halfShift_eq_sub (hclass z hz),
        sub_sub_sub_cancel_right]
      exact hP.2 x (hS hx) z (hS hz)
  have hcard : Q.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx z hz hxz
    have heq : x - a = z - a := by
      rw [← two_halfShift_eq_sub (hclass x hx), ← two_halfShift_eq_sub (hclass z hz), hxz]
    exact sub_left_injective heq
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    exact inD_of_parity_ne (hP.2 x (hS hx) y hy) ((hclass x hx).trans_ne hay)
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y b (fun q hq _ => hD q hq))
  rw [hcard] at hcount
  have hlabels : (Q.image parity).card = (S.image (secondaryLabel a)).card := by
    rw [show Q = S.image (halfShift a) from rfl, Finset.image_image]
    rfl
  rw [hlabels] at hcount
  exact hcount.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (by simpa [repeatedBound] using card_repeated_parity_le Q hQ)
      (Nat.sub_le _ _)) _)

private theorem sum_indicator {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℤ) else 0) = ((Finset.univ.filter p).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

private theorem dist_flip_eq {n : ℕ} (a y : Coord n) :
    (differingBits (parity y) (flipBits (parity a))).card =
      (Finset.univ.filter fun i => (a i - y i) % 2 = 0).card := by
  congr 1
  ext i
  have hflip : ∀ b c : Fin 2, (c ≠ (if b = 0 then 1 else 0)) ↔ c = b := by decide
  simp only [differingBits, flipBits, Finset.mem_filter, Finset.mem_univ, true_and, hflip,
    parity_at_eq_iff]
  omega

private theorem good_of_large_weight {n : ℕ} (x y a t : Coord n)
    (s : Coord n) (hs : ∀ i, s i = (a i - y i) % 2)
    (e : ℤ) (he : e = 1 ∨ e = -1) (hyx : InA (x - y))
    (ht : ∀ i, 0 ≤ t i) (heq : ∀ i, e * (x i - y i) = 2 * t i - s i)
    (hweight : 63*n/128 < (Finset.univ.filter fun i => t i % 2 ≠ 0).card) :
    (nonunitCoords x y).card ≤ n/32 ∧
      (differingBits (parity y) (flipBits (parity a))).card ≤ n/32 := by
  have hs01 (i : Fin n) : 0 ≤ s i ∧ s i ≤ 1 := by rw [hs]; omega
  have hmass : 2 * (∑ i, t i) = ∑ i, s i := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => heq i
    change ∑ i, (x i - y i) = 0 at hyx
    rw [← Finset.mul_sum, hyx, mul_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    omega
  have hbits : (∑ i, t i % 2) = ((Finset.univ.filter fun i => t i % 2 ≠ 0).card : ℤ) := by
    rw [← sum_indicator]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  have hbits_le : (∑ i, t i % 2) ≤ ∑ i, t i := by
    apply Finset.sum_le_sum
    intro i _
    have := ht i
    omega
  have hbad : (∑ i, 4 * (if |x i - y i| ≠ 1 then (1 : ℤ) else 0)) ≤
      ∑ i, (4 * (1 - s i) + 2 * (t i - t i % 2)) := by
    apply Finset.sum_le_sum
    intro i _
    have hsi := hs01 i
    have hti := ht i
    have hi := heq i
    have hnonneg : 0 ≤ 4 * (1 - s i) + 2 * (t i - t i % 2) := by omega
    split
    · rename_i hn
      have hunit : x i - y i ≠ 1 ∧ x i - y i ≠ -1 := by
        constructor
        · intro h
          exact hn (by rw [h]; decide)
        · intro h
          exact hn (by rw [h]; decide)
      rcases he with rfl | rfl <;> omega
    · omega
  rw [← Finset.mul_sum, sum_indicator, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hbad
  have hz : (∑ i, (1 - s i)) = ((Finset.univ.filter fun i => (a i - y i) % 2 = 0).card : ℤ) := by
    rw [← sum_indicator]
    apply Finset.sum_congr rfl
    intro i _
    have hsi := hs01 i
    rw [← hs]
    split <;> omega
  rw [Finset.sum_sub_distrib] at hz
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hbad hz
  rw [dist_flip_eq]
  change 4 * ((nonunitCoords x y).card : ℤ) ≤ _ at hbad
  omega

/-- For an exterior center, at most two low-weight binary balls plus twice the
secondary excess can fail the unit-distance or opposite-parity estimates. -/
private theorem card_primary_exceptions_le {d : ℕ}
    {P : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P))
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y) :
    (P.filter fun x => parity x = parity a ∧
      ((d+1)/32 < (nonunitCoords x y).card ∨
       (d+1)/32 < (differingBits (parity y) (flipBits (parity a))).card)).card ≤
      2 * (binaryBallCount (d+1) (63*(d+1)/128) + secondaryExcess (d+1)) := by
  classical
  let n := d + 1
  let s (i : Fin n) := (a i - y i) % 2
  let t (e : ℤ) (x : Coord n) (i : Fin n) := (e * (x i - y i) + s i) / 2
  let E := P.filter fun x => parity x = parity a ∧
    (n/32 < (nonunitCoords x y).card ∨
      n/32 < (differingBits (parity y) (flipBits (parity a))).card)
  let side (e : ℤ) := E.filter fun x => ∀ i, -1 ≤ e * (x i - y i)
  have hclass (x) (hx : x ∈ E) := (Finset.mem_filter.mp hx).2.1
  have hmem (x) (hx : x ∈ E) := (Finset.mem_filter.mp hx).1
  have hrewrite (x) (hx : x ∈ E) (e : ℤ) (he : e = 1 ∨ e = -1) (i : Fin n) :
      e * (x i - y i) = 2 * t e x i - s i ∧
        t e x i = t e a i + e * halfShift a x i := by
    have hp := (parity_at_eq_iff x a i).mp (congrFun (hclass x hx) i)
    rcases he with rfl | rfl <;> dsimp [t, s, halfShift] <;> omega
  have hside (e : ℤ) (he : e = 1 ∨ e = -1) :
      (side e).card ≤ binaryBallCount n (63*n/128) + secondaryExcess n := by
    have hlabel : ((side e).image (secondaryLabel a)).card ≤ binaryBallCount n (63*n/128) := by
      apply card_binary_ball _ (parity (t e a))
      unfold differingBits
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hx' := (Finset.mem_filter.mp hx).1
      have hD := inD_of_parity_ne (hP.2 x (hmem x hx') y hy) ((hclass x hx').trans_ne hay)
      have hnonneg (i : Fin n) : 0 ≤ t e x i := by
        have hi := (hrewrite x hx' e he i).1
        have hl := (Finset.mem_filter.mp hx).2 i
        dsimp [s] at hi
        omega
      have hweights :
          (Finset.univ.filter fun i => secondaryLabel a x i ≠ parity (t e a) i) =
            Finset.univ.filter fun i => t e x i % 2 ≠ 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, secondaryLabel, ne_eq,
          parity_at_eq_iff]
        have hi := (hrewrite x hx' e he i).2
        rcases he with rfl | rfl <;> omega
      rw [hweights]
      by_contra! hweight
      have hgood := good_of_large_weight x y a (t e x) s (fun _ => rfl) e he hD.1 hnonneg
        (fun i => (hrewrite x hx' e he i).1) hweight
      exact ((Finset.mem_filter.mp hx').2.2).elim
        (fun hbad => (not_lt_of_ge hgood.1) hbad) (fun hbad => (not_lt_of_ge hgood.2) hbad)
    exact (card_le_secondary_image_add hP (fun _ hx => hmem _ (Finset.mem_filter.mp hx).1)
      ha hy hay (fun x hx => hclass x (Finset.mem_filter.mp hx).1)).trans
      (Nat.add_le_add_right hlabel _)
  have hcover : E ⊆ side 1 ∪ side (-1) := by
    intro x hx
    have hD := inD_of_parity_ne (hP.2 x (hmem x hx) y hy) ((hclass x hx).trans_ne hay)
    rcases hD.2 with hp | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by simpa using hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by simpa [add_comm] using hm⟩)
  change E.card ≤ 2 * (binaryBallCount n (63*n/128) + secondaryExcess n)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hp := hside 1 (Or.inl rfl)
  have hm := hside (-1) (Or.inr rfl)
  omega

private def primaryFiber {n : ℕ} (P : Finset (Coord n)) (a : Coord n) :
    Finset (Coord n) := P.filter fun x => parity x = parity a

private theorem class_eq_of_mem {n : ℕ} {P : Finset (Coord n)} {a x : Coord n}
    (hx : x ∈ primaryFiber P a) : parity x = parity a :=
  (Finset.mem_filter.mp hx).2

private theorem mem_of_class {n : ℕ} {P : Finset (Coord n)} {a x : Coord n}
    (hx : x ∈ primaryFiber P a) : x ∈ P :=
  (Finset.mem_filter.mp hx).1

private theorem exists_distant_centers {d : ℕ} {P : Finset (Coord (d+1))}
    (hP : Feasible (SetLike.coe P)) {a b : Coord (d+1)} (ha : a ∈ P) (hb : b ∈ P)
    (hab : parity a ≠ parity b)
    (hlarge : binaryBallCount (d+1) (3*(d+1)/8) + secondaryExcess (d+1) <
      (primaryFiber P a).card) :
    ∃ z ∈ primaryFiber P a, (3*(d+1)+7)/8 ≤
      (differingBits (secondaryLabel a z) (secondaryLabel a a)).card := by
  have hc := card_le_secondary_image_add hP (fun _ => mem_of_class) ha hb hab
    (fun _ => class_eq_of_mem)
  by_contra! h
  have hl := card_binary_ball ((primaryFiber P a).image (secondaryLabel a))
    (secondaryLabel a a) (3*(d+1)/8) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have := h z hz
      omega)
  omega

/-- If one primary class exceeds the threshold, all other primary classes
are bounded by the threshold. -/
private theorem other_class_le {d : ℕ} {P : Finset (Coord (d+1))} (hP : Feasible (SetLike.coe P))
    {a b : Coord (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hab : parity a ≠ parity b)
    (hlarge : largeThreshold (d+1) < (primaryFiber P a).card) :
    (primaryFiber P b).card ≤ largeThreshold (d+1) := by
  classical
  let n := d+1
  have hfar : binaryBallCount n (3*n/8) + secondaryExcess n < (primaryFiber P a).card :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hlarge
  obtain ⟨z, hz, hdist⟩ := exists_distant_centers hP ha hb hab hfar
  let I := differingBits (secondaryLabel a z) (secondaryLabel a a)
  let B := primaryFiber P b
  let Bad (y : Coord n) := P.filter fun x => parity x = parity b ∧
    (n/32 < (nonunitCoords x y).card ∨
      n/32 < (differingBits (parity y) (flipBits (parity b))).card)
  let Good := B.filter fun x =>
    (nonunitCoords x a).card ≤ n/32 ∧ (nonunitCoords x z).card ≤ n/32
  have hdiff (i) (hi : i ∈ I) : a i ≠ z i := by
    have hne := (Finset.mem_filter.mp hi).2
    intro heq
    apply hne
    simp [secondaryLabel, halfShift, parity, heq]
  have hGood := card_primary_subset_near_two_centers_le hP
    (C := Good) (fun _ hx => mem_of_class (Finset.mem_filter.mp hx).1)
    hb ha hab.symm (fun _ hx => class_eq_of_mem (Finset.mem_filter.mp hx).1)
    I (n/32) (n/32) hdiff (fun _ hx => (Finset.mem_filter.mp hx).2.1)
    (fun _ hx => (Finset.mem_filter.mp hx).2.2)
  have hcount : 2^(n-I.card) * binaryBallCount I.card (n/32+n/32) ≤ midpointBound n := by
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdist n)
    · exact binaryBallCount_mono (by simpa using I.card_le_univ) (by omega)
  have hGood' : Good.card ≤ midpointBound n + secondaryExcess n :=
    hGood.trans (Nat.add_le_add_right hcount _)
  have hBadA : (Bad a).card ≤ exceptionBound n :=
    card_primary_exceptions_le hP hb ha hab.symm
  have hbz : parity b ≠ parity z := by simpa only [class_eq_of_mem hz] using hab.symm
  have hBadZ : (Bad z).card ≤ exceptionBound n :=
    card_primary_exceptions_le hP hb (mem_of_class hz) hbz
  have hcover : B ⊆ Good ∪ (Bad a ∪ Bad z) := by
    intro x hx
    by_cases hxa : (nonunitCoords x a).card ≤ n/32
    · by_cases hxz : (nonunitCoords x z).card ≤ n/32
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxa, hxz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inl (Nat.lt_of_not_ge hxz)⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inl (Nat.lt_of_not_ge hxa)⟩))
  have hB := (Finset.card_le_card hcover).trans (Finset.card_union_le Good (Bad a ∪ Bad z))
  have hbad := Finset.card_union_le (Bad a) (Bad z)
  change B.card ≤ largeThreshold n
  unfold largeThreshold
  omega

private theorem exterior_close_to_flip {d : ℕ} {P : Finset (Coord (d+1))} (hP : Feasible (SetLike.coe P))
    {a y : Coord (d+1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hlarge : exceptionBound (d+1) < (primaryFiber P a).card) :
    (differingBits (parity y) (flipBits (parity a))).card ≤ (d+1)/32 := by
  by_contra! hfar
  have hsub : primaryFiber P a ⊆ P.filter (fun x => parity x = parity a ∧
      ((d+1)/32 < (nonunitCoords x y).card ∨
        (d+1)/32 < (differingBits (parity y) (flipBits (parity a))).card)) :=
    fun _ hx => Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inr hfar⟩
  have h := (Finset.card_le_card hsub).trans (card_primary_exceptions_le hP ha hy hay)
  exact (not_le_of_gt hlarge) h

private theorem feasible_subset {n : ℕ} {P Q : Finset (Coord n)} (hP : Feasible (SetLike.coe P))
    (hQ : Q ⊆ P) : Feasible (SetLike.coe Q) :=
  ⟨fun x hx => hP.1 x (hQ hx), fun x hx y hy => hP.2 x (hQ hx) y (hQ hy)⟩

private theorem card_le_image_add_repeated {d : ℕ} (P : Finset (Coord (d+1)))
    (hP : Feasible (SetLike.coe P)) (cap : ℕ)
    (hcap : ∀ a ∈ P, (primaryFiber P a).card ≤ cap) :
    P.card ≤ (P.image parity).card + repeatedBound (d+1) * cap := by
  refine (card_le_image_add_mul_repeatedLabels P parity cap ?_).trans ?_
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    exact hcap a ha
  · apply Nat.add_le_add_left
    exact Nat.mul_le_mul (by simpa [repeatedBound] using card_repeated_parity_le P hP)
      (Nat.sub_le _ _)

/-- Global finite cardinality bound in Genkin's dyadic packing problem. -/
private theorem card_feasible_le_add_packingError {d : ℕ} (P : Finset (Coord (d+1)))
    (hP : Feasible (SetLike.coe P)) : P.card ≤ 2^d + packingError (d+1) := by
  classical
  by_cases hsmall : P.card ≤ 1
  · exact hsmall.trans ((Nat.one_le_pow _ _ (by decide)).trans (Nat.le_add_right _ _))
  obtain ⟨Q, hQ, hcard, u, hu, v, hv, huv⟩ := exists_normalized_feasible P hP (by omega)
  rw [← hcard]
  let n := d+1
  by_cases hex : ∃ a ∈ Q, largeThreshold n < (primaryFiber Q a).card
  · obtain ⟨a, ha, haLarge⟩ := hex
    let C := primaryFiber Q a
    let R := Q \ C
    have hRsub : R ⊆ Q := fun _ hx => (Finset.mem_sdiff.mp hx).1
    have hRpar (x) (hx : x ∈ R) : parity a ≠ parity x := by
      intro heq
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hRsub hx, heq.symm⟩)
    have hRcap (x) (hx : x ∈ R) : (primaryFiber R x).card ≤ largeThreshold n := by
      have hs : primaryFiber R x ⊆ primaryFiber Q x :=
        fun _ hy => Finset.mem_filter.mpr ⟨hRsub (mem_of_class hy), class_eq_of_mem hy⟩
      exact (Finset.card_le_card hs).trans (other_class_le hQ ha (hRsub hx) (hRpar x hx) haLarge)
    have hE : exceptionBound n < C.card :=
      lt_of_le_of_lt (by unfold largeThreshold; omega) haLarge
    have hlabels : (R.image parity).card ≤ binaryBallCount n (n/32) := by
      apply card_binary_ball _ (flipBits (parity a))
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact exterior_close_to_flip hQ ha (hRsub hx) (hRpar x hx) hE
    have hRcount := (card_le_image_add_repeated R (feasible_subset hQ hRsub) _ hRcap).trans
      (Nat.add_le_add_right hlabels _)
    change R.card ≤ binaryBallCount n (n/32) + repeatedBound n * largeThreshold n at hRcount
    have hCcount : C.card ≤ 2^d + secondaryExcess n := by
      by_cases hau : parity a = parity u
      · simpa [C, primaryFiber, secondaryExcess, repeatedBound, n] using
          card_primary_fiber_le Q hQ ha hv (hau.trans_ne huv)
      · simpa [C, primaryFiber, secondaryExcess, repeatedBound, n] using
          card_primary_fiber_le Q hQ ha hu hau
    have hcover : Q ⊆ C ∪ R := by
      intro x hx
      by_cases h : x ∈ C
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le C R)
    change Q.card ≤ 2^d + packingError n
    unfold packingError
    omega
  · have hcaps : ∀ a ∈ Q, (primaryFiber Q a).card ≤ largeThreshold n :=
      fun a ha => Nat.le_of_not_gt (fun h => hex ⟨a, ha, h⟩)
    have h := (card_le_image_add_repeated Q hQ _ hcaps).trans
      (Nat.add_le_add_right (card_parity_le Q hQ.1) _)
    change Q.card ≤ 2^d + repeatedBound n * largeThreshold n at h
    change Q.card ≤ 2^d + packingError n
    unfold packingError
    omega

/-- Every feasible set in positive dimension is finite and satisfies a uniform quantitative bound. -/
theorem finite_and_ncard_le {n : ℕ} (hn : 1 ≤ n) {P : Set (Coord n)} (hP : Feasible P) :
    P.Finite ∧ (P.ncard : ℝ) ≤ (2 : ℝ)^(n-1) + 225 * (n : ℝ)^8 * (9999 / 5000 : ℝ)^n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have bound_subset (Q : Finset (Coord (d + 1))) (hQ : (Q : Set _) ⊆ P) :
      Q.card ≤ 2^d + packingError (d+1) :=
    card_feasible_le_add_packingError Q
      ⟨fun x hx => hP.1 x (hQ hx), fun x hx y hy => hP.2 x (hQ hx) y (hQ hy)⟩
  have hfin : P.Finite := by
    by_contra h
    obtain ⟨S, hS, hSfin, hcard⟩ :=
      (show P.Infinite from h).exists_subset_ncard_eq (2^d + packingError (d+1) + 1)
    have hle := bound_subset hSfin.toFinset (by simpa only [Set.Finite.coe_toFinset] using hS)
    rw [← Set.ncard_eq_toFinset_card S hSfin, hcard] at hle
    omega
  have hle := bound_subset hfin.toFinset (by simp)
  rw [← Set.ncard_eq_toFinset_card P hfin] at hle
  refine ⟨hfin, ?_⟩
  have hcast : (P.ncard : ℝ) ≤ (2 : ℝ)^d + (packingError (d+1) : ℝ) := by
    exact_mod_cast hle
  exact hcast.trans (add_le_add_right (packingError_le_polynomial_mul_pow (d+1) hn) _)

/-- The explicit upper estimate on the error is eventually smaller than any positive
multiple of the packing baseline. -/
private theorem eventually_polynomial_error_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      225 * (n : ℝ)^8 * (9999 / 5000 : ℝ)^n < ε * (2 : ℝ)^(n-1) := by
  let packingRate : ℝ := 9999 / 5000
  change ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    225 * (n : ℝ)^8 * packingRate^n < ε * (2 : ℝ)^(n-1)
  have hratio : |packingRate / 2| < 1 := by norm_num [packingRate]
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 hratio).const_mul (450 : ℝ)
  have hevent : ∀ᶠ n : ℕ in atTop, 450 * ((n : ℝ)^8 * (packingRate/2)^n) < ε :=
    hlim.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hNn := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [div_pow, pow_succ (2 : ℝ) d] at hNn
  have h := (div_lt_iff₀ (show 0 < (2 : ℝ)^d * 2 by positivity)).mp
    (show (450 * ((↑(d+1) : ℝ)^8 * packingRate^(d+1))) / ((2 : ℝ)^d * 2) < ε by
      rw [mul_div_assoc, mul_div_assoc]
      exact hNn)
  change 225 * ((d+1 : ℕ) : ℝ)^8 * packingRate^(d+1) < ε * (2 : ℝ)^d
  linarith

/-- A single dimension threshold works for every feasible set. -/
theorem eventually_ncard_set_lt_mul (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ P : Set (Coord n), Feasible P →
      (P.ncard : ℝ) < (1 + ε) * (2 : ℝ)^(n-1) := by
  obtain ⟨N, hN, herror⟩ := eventually_polynomial_error_lt ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn P hP
  rw [add_mul, one_mul]
  exact (finite_and_ncard_le (hN.trans hn) hP).2.trans_lt
    (add_lt_add_right (herror n hn) _)

/-- The uniform multiplicative improvement asked for in Genkin, §9. -/
def UniformPackingGain : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ P : Set (Coord n), Feasible P ∧ (1 + ε) * (2 : ℝ)^(n-1) ≤ (P.ncard : ℝ)

/-- Genkin’s §9 uniform multiplicative improvement is impossible. -/
theorem not_uniform_packing_gain : ¬ UniformPackingGain := by
  rintro ⟨ε, hε, hgain⟩
  obtain ⟨N, hN, herror⟩ := eventually_polynomial_error_lt ε hε
  obtain ⟨P, hP, hlower⟩ := hgain N hN
  have hupper := (finite_and_ncard_le hN hP).2.trans_lt
    (add_lt_add_right (herror N le_rfl) _)
  rw [add_mul, one_mul] at hlower
  exact (not_lt_of_ge hlower) hupper

end GenkinPacking

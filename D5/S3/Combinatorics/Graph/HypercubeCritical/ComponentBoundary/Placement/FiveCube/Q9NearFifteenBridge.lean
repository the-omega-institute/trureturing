/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9NearFifteenBridge
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize the fifteen chosen points at the unique deficient active slice. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedEdgeBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearFifteenOppositeEdge

/-! The ambient parity banks of a fifteen-slot edge supply the normalized
three-active-coordinate geometry used by the local classifier. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearFifteenBridge

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj flip_apply_same IsBalanced)
local notation "cubeFlip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (no_selected_square)
open BalancedCubeComponentBoundary (directions mem_directions)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (sameFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9NearFifteenOppositeEdge
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private diff_pair from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private differingAxes mem_minimumDisplacements parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private sameFibre_flip_both from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

/-- Coordinates shared by the one- and two-defect calculations. -/
structure Axes where
  A : Finset (Fin 9)
  i : Fin 9
  j : Fin 9
  k : Fin 9
  f : Fin 3 ↪ Fin 9
  hi : i ∉ A
  hj : j ∈ A
  hk : k ∈ A
  hjk : j ≠ k
  hf : univ.map f = A \ {j, k}

private theorem Axes.active (a : Axes) (t : Fin 3) :
    a.f t ∈ a.A ∧ a.f t ≠ a.j ∧ a.f t ≠ a.k := by
  have ht := mem_map_of_mem a.f (mem_univ t)
  rw [a.hf] at ht
  obtain ⟨ha, hn⟩ := mem_sdiff.mp ht
  exact ⟨ha, fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩

private theorem Axes.active_ne_i (a : Axes) (t : Fin 3) : a.f t ≠ a.i :=
  fun h => a.hi (h ▸ (a.active t).1)

private theorem Axes.i_ne_j (a : Axes) : a.i ≠ a.j := fun h => a.hi (h.symm ▸ a.hj)
private theorem Axes.i_ne_k (a : Axes) : a.i ≠ a.k := fun h => a.hi (h.symm ▸ a.hk)

private def bits : Fin 8 ≃ Q 3 :=
  (show Fin (2 ^ 3) ≃ BitVec 3 from
    ⟨@BitVec.ofFin 3, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩).trans (cubeBitVec 3)

private def next (r : Fin 8) (t : Fin 3) : Fin 8 :=
  ![(neighbours r).1, (neighbours r).2.1, (neighbours r).2.2] t

private theorem bits_next (r : Fin 8) (t : Fin 3) :
    bits (next r t) = cubeFlip (bits r) t := by
  funext l
  fin_cases r <;> fin_cases t <;> fin_cases l <;> rfl

private theorem bits_zero : bits 0 = fun _ => false := by
  funext t
  fin_cases t <;> rfl

private theorem xor_cancel (x y : Bool) : Bool.xor x (Bool.xor x y) = y := by
  cases x <;> cases y <;> rfl

private theorem xor_not_right (x y : Bool) : Bool.xor x (!y) = !(Bool.xor x y) := by
  cases x <;> cases y <;> rfl

private def Axes.centre (a : Axes) (x : Q 9) (s : Bool) : Q 9 :=
  if s then cubeFlip x a.i else x

private theorem Axes.centre_not (a : Axes) (x : Q 9) (s : Bool) :
    a.centre x (!s) = cubeFlip (a.centre x s) a.i := by
  cases s <;> simp [Axes.centre, BalancedCriticalSpectrum.flip_flip]

private theorem Axes.centre_i (a : Axes) (x : Q 9) (s : Bool) :
    a.centre x s a.i = Bool.xor (x a.i) s := by
  cases s <;> cases h : x a.i <;> simp [Axes.centre, h]

open Classical in
private noncomputable def Axes.raw (a : Axes) (x : Q 9) (r : Fin 8) (s c : Bool) : Q 9 :=
  fun l => if l = a.i then Bool.xor (x l) s else
    if l = a.j then Bool.xor (x l) c else
    if h : ∃ t, a.f t = l then Bool.xor (x l) (bits r (Classical.choose h)) else x l

/-- The five recorded bits are relative to the anchor. Parity restores the bit at `k`. -/
private noncomputable def Axes.point (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) : Q 9 :=
  let y := a.raw x r s c
  if parity y = p then y else cubeFlip y a.k

private theorem Axes.point_off_k (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) {l : Fin 9} (hl : l ≠ a.k) :
    a.point x p r s c l = a.raw x r s c l := by
  unfold Axes.point
  split
  · rfl
  · exact Function.update_of_ne hl _ _

private theorem Axes.point_parity (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) : parity (a.point x p r s c) = p := by
  by_cases h : parity (a.raw x r s c) = p
  · simp [Axes.point, h]
  · unfold Axes.point
    rw [if_neg h, parity_flip, Bool.eq_not_of_ne h, Bool.not_not]

private theorem Axes.point_i (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) : a.point x p r s c a.i = Bool.xor (x a.i) s := by
  rw [a.point_off_k x p r s c a.i_ne_k]
  simp [Axes.raw]

private theorem Axes.point_j (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) : a.point x p r s c a.j = Bool.xor (x a.j) c := by
  rw [a.point_off_k x p r s c a.hjk]
  simp [Axes.raw, a.i_ne_j.symm]

private theorem Axes.point_active (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) (t : Fin 3) :
    a.point x p r s c (a.f t) = Bool.xor (x (a.f t)) (bits r t) := by
  rw [a.point_off_k x p r s c (a.active t).2.2]
  have ht : ∃ u, a.f u = a.f t := ⟨t, rfl⟩
  have he : Classical.choose ht = t := a.f.injective (Classical.choose_spec ht)
  simp only [Axes.raw, if_neg (a.active_ne_i t), if_neg (a.active t).2.1, dif_pos ht, he]

private theorem Axes.point_fibre (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) : sameFibre a.A (a.centre x s) (a.point x p r s c) := by
  intro l hl
  by_cases hi : l = a.i
  · subst l
    rw [a.point_i, a.centre_i]
  · have hne (m : Fin 9) (hm : m ∈ a.A) : l ≠ m := fun h => hl (h.symm ▸ hm)
    have hnf : ¬ ∃ t, a.f t = l := by
      rintro ⟨t, rfl⟩
      exact hl (a.active t).1
    rw [a.point_off_k x p r s c (hne a.k a.hk)]
    cases s <;> simp [Axes.centre, Axes.raw, hi, hne a.j a.hj, hnf, BalancedCriticalSpectrum.flip]

private theorem eq_of_parity_and_off {x y : Q 9} {k : Fin 9}
    (hp : parity x = parity y) (hoff : ∀ l, l ≠ k → x l = y l) : x = y := by
  by_cases hk : x k = y k
  · funext l
    by_cases h : l = k
    · simpa [h] using hk
    · exact hoff l h
  · have he : x = cubeFlip y k := by
      funext l
      by_cases h : l = k
      · subst l
        rw [flip_apply_same]
        exact Bool.eq_not_of_ne hk
      · rw [BalancedCriticalSpectrum.flip, Function.update_of_ne h]
        exact hoff l h
    rw [he, parity_flip] at hp
    exact ((Bool.not_eq_self _).mp hp).elim

private theorem Axes.point_eq (a : Axes) {x y : Q 9} {p : Bool}
    {r : Fin 8} {s c : Bool}
    (hp : parity y = p) (hf : sameFibre a.A (a.centre x s) y)
    (hj : y a.j = Bool.xor (x a.j) c)
    (ha : ∀ t, y (a.f t) = Bool.xor (x (a.f t)) (bits r t)) :
    a.point x p r s c = y := by
  apply eq_of_parity_and_off (k := a.k) ((a.point_parity x p r s c).trans hp.symm)
  intro l hlk
  by_cases hl : l ∈ a.A
  · by_cases hlj : l = a.j
    · subst l
      rw [a.point_j, hj]
    · have hm : l ∈ univ.map a.f := by
        rw [a.hf]
        exact mem_sdiff.mpr ⟨hl, by simp [hlj, hlk]⟩
      obtain ⟨t, _, rfl⟩ := mem_map.mp hm
      rw [a.point_active, ha]
  · exact (a.point_fibre x p r s c l hl).trans (hf l hl).symm

private theorem Axes.point_zero (a : Axes) (x : Q 9) :
    a.point x (parity x) 0 false false = x := by
  have hraw : a.raw x 0 false false = x := by
    funext l
    by_cases hi : l = a.i
    · simp [Axes.raw, hi]
    · by_cases hj : l = a.j
      · simp [Axes.raw, hi, hj]
      · by_cases ht : ∃ t, a.f t = l
        · simp [Axes.raw, hi, hj, ht, bits_zero]
        · simp [Axes.raw, hi, hj, ht]
  simp [Axes.point, hraw]

private theorem Axes.point_exists (a : Axes) {x y : Q 9} {p s : Bool}
    (hp : parity y = p) (hf : sameFibre a.A (a.centre x s) y) :
    ∃ r c, a.point x p r s c = y := by
  let v : Q 3 := fun t => Bool.xor (x (a.f t)) (y (a.f t))
  refine ⟨bits.symm v, Bool.xor (x a.j) (y a.j), a.point_eq hp hf ?_ ?_⟩
  · exact (xor_cancel _ _).symm
  · intro t
    rw [Equiv.apply_symm_apply]
    exact (xor_cancel _ _).symm

private theorem Axes.flip_k (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) :
    cubeFlip (a.point x p r s c) a.k = a.point x (!p) r s c := by
  symm
  apply a.point_eq
  · rw [parity_flip, a.point_parity]
  · intro l hl
    change cubeFlip (a.point x p r s c) a.k l = a.centre x s l
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (fun h => hl (by simpa only [h] using a.hk))]
    exact a.point_fibre x p r s c l hl
  · rw [BalancedCriticalSpectrum.flip, Function.update_of_ne a.hjk, a.point_j]
  · intro t
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (a.active t).2.2, a.point_active]

private theorem Axes.flip_j (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) :
    cubeFlip (a.point x p r s c) a.j = a.point x (!p) r s (!c) := by
  symm
  apply a.point_eq
  · rw [parity_flip, a.point_parity]
  · intro l hl
    change cubeFlip (a.point x p r s c) a.j l = a.centre x s l
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (fun h => hl (by simpa only [h] using a.hj))]
    exact a.point_fibre x p r s c l hl
  · rw [flip_apply_same, a.point_j, xor_not_right]
  · intro t
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (a.active t).2.1, a.point_active]

private theorem Axes.flip_i (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) :
    cubeFlip (a.point x p r s c) a.i = a.point x (!p) r (!s) c := by
  symm
  apply a.point_eq
  · rw [parity_flip, a.point_parity]
  · rw [a.centre_not]
    exact sameFibre_flip_both (a.point_fibre x p r s c) a.i
  · rw [BalancedCriticalSpectrum.flip, Function.update_of_ne a.i_ne_j.symm, a.point_j]
  · intro t
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (a.active_ne_i t), a.point_active]

private theorem Axes.flip_active (a : Axes) (x : Q 9) (p : Bool)
    (r : Fin 8) (s c : Bool) (t : Fin 3) :
    cubeFlip (a.point x p r s c) (a.f t) = a.point x (!p) (next r t) s c := by
  symm
  apply a.point_eq
  · rw [parity_flip, a.point_parity]
  · intro l hl
    change cubeFlip (a.point x p r s c) (a.f t) l = a.centre x s l
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (fun h => hl (by simpa only [h] using (a.active t).1))]
    exact a.point_fibre x p r s c l hl
  · rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (a.active t).2.1.symm, a.point_j]
  · intro u
    rw [bits_next]
    by_cases h : u = t
    · subst u
      rw [flip_apply_same, flip_apply_same, a.point_active, xor_not_right]
    · rw [show cubeFlip (bits r) t u = bits r u from Function.update_of_ne h _ _,
        BalancedCriticalSpectrum.flip, Function.update_of_ne (a.f.injective.ne h), a.point_active]

private theorem Axes.point_project_eq (a : Axes) (x : Q 9) (p q : Bool)
    (r u : Fin 8) (s c t d : Bool) :
    a.point x p r s c ∘ a.f = a.point x q u t d ∘ a.f ↔ r = u := by
  constructor
  · intro h
    apply bits.injective
    funext l
    have he := congrFun h l
    change a.point x p r s c (a.f l) = a.point x q u t d (a.f l) at he
    rw [a.point_active, a.point_active] at he
    simpa only [xor_cancel] using congrArg (Bool.xor (x (a.f l))) he
  · intro h
    subst u
    funext l
    change a.point x p r s c (a.f l) = a.point x q r t d (a.f l)
    rw [a.point_active, a.point_active]

private theorem Axes.point_corner_eq (a : Axes) (x : Q 9) (p q : Bool)
    (r u : Fin 8) (s c t d : Bool)
    (h : a.point x p r s c = a.point x q u t d) : c = d := by
  have he := congrFun h a.j
  rw [a.point_j, a.point_j] at he
  simpa only [xor_cancel] using congrArg (Bool.xor (x a.j)) he

private theorem Axes.point_side_eq (a : Axes) (x : Q 9) (p q : Bool)
    (r u : Fin 8) (s c t d : Bool)
    (h : a.point x p r s c = a.point x q u t d) : s = t := by
  have he := congrFun h a.i
  rw [a.point_i, a.point_i] at he
  simpa only [xor_cancel] using congrArg (Bool.xor (x a.i)) he

open Classical in
private theorem Axes.card_bank (a : Axes) (x : Q 9) (p s : Bool) (S : Finset (Q 9)) :
    (parityBank S a.A (a.centre x s) p).card =
      ∑ r : Fin 8, (bit (decide (a.point x p r s false ∈ S)) +
        bit (decide (a.point x p r s true ∈ S))) := by
  let e : Fin 8 × Bool ↪ Q 9 := ⟨fun u => a.point x p u.1 s u.2, by
    intro u v h
    change a.point x p u.1 s u.2 = a.point x p v.1 s v.2 at h
    exact Prod.ext ((a.point_project_eq x p p u.1 v.1 s u.2 s v.2).mp
      (congrArg (fun y : Q 9 => y ∘ a.f) h))
      (a.point_corner_eq x p p u.1 v.1 s u.2 s v.2 h)⟩
  have hbank : parityBank S a.A (a.centre x s) p =
      (univ.filter fun u => e u ∈ S).map e := by
    ext y
    rw [mem_parityBank, mem_map]
    constructor
    · rintro ⟨hyS, hyF, hyP⟩
      obtain ⟨r, c, h⟩ := a.point_exists hyP hyF
      refine ⟨(r, c), mem_filter.mpr ⟨mem_univ _, ?_⟩, h⟩
      change a.point x p r s c ∈ S
      rwa [h]
    · rintro ⟨⟨r, c⟩, h, rfl⟩
      exact ⟨(mem_filter.mp h).2, a.point_fibre x p r s c, a.point_parity x p r s c⟩
  rw [hbank, card_map, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [show (univ : Finset Bool) = {false, true} from by decide +kernel]
  simp only [sum_insert (show false ∉ ({true} : Finset Bool) by decide), sum_singleton]
  change (if a.point x p r s false ∈ S then 1 else 0) +
      (if a.point x p r s true ∈ S then 1 else 0) = _
  by_cases h₀ : a.point x p r s false ∈ S <;>
    by_cases h₁ : a.point x p r s true ∈ S <;> simp [bit, h₀, h₁]

private theorem bank_centre_congr {S : Finset (Q 9)} {A : Finset (Fin 9)}
    {x z : Q 9} {b : Bool} (h : sameFibre A z x) :
    parityBank S A x b = parityBank S A z b := by
  ext y
  simp only [mem_parityBank]
  constructor
  · rintro ⟨hy, hf, hp⟩
    exact ⟨hy, fun l hl => (hf l hl).trans (h l hl), hp⟩
  · rintro ⟨hy, hf, hp⟩
    exact ⟨hy, fun l hl => (hf l hl).trans (h l hl).symm, hp⟩

private def sideSupport (C D : Finset (Q 9)) (s : Bool) : Finset (Q 9) :=
  if s then D else C

open Classical in
private noncomputable def Axes.selected (a : Axes) (C D : Finset (Q 9))
    (x : Q 9) (b : Bool) : Occupancy :=
  fun r s c => decide (a.point x b r s c ∈ sideSupport C D s)

open Classical in
private theorem Axes.selected_iff (a : Axes) (C D : Finset (Q 9)) (x : Q 9)
    (b : Bool) (r : Fin 8) (s c : Bool) :
    a.selected C D x b r s c = true ↔ a.point x b r s c ∈ sideSupport C D s := by
  simp only [Axes.selected, decide_eq_true_eq]

private theorem Axes.card_selected (a : Axes) (C D : Finset (Q 9))
    (x : Q 9) (b s : Bool) :
    (parityBank (sideSupport C D s) a.A (a.centre x s) b).card =
      ∑ r : Fin 8, sideCount (a.selected C D x b) r s :=
  a.card_bank x b s (sideSupport C D s)

private theorem Axes.exclusive (a : Axes) {C D : Finset (Q 9)}
    {x : Q 9} {b : Bool}
    (hmj : ({a.i, a.j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({a.i, a.k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (r : Fin 8) (c d : Bool) (hL : a.selected C D x b r false c = true)
    (hR : a.selected C D x b r true d = true) : False := by
  have hC : a.point x b r false c ∈ C := (a.selected_iff C D x b r false c).mp hL
  have hD : a.point x b r true d ∈ D := (a.selected_iff C D x b r true d).mp hR
  have hforbid {l : Fin 9} (hil : a.i ≠ l)
      (hm : ({a.i, l} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
      (he : cubeFlip (cubeFlip (a.point x b r false c) a.i) l = a.point x b r true d) : False := by
    let y := a.point x b r false c
    have hd := diff_pair y hil
    change differingAxes y (cubeFlip (cubeFlip y a.i) l) = {a.i, l} at hd
    rw [he] at hd
    refine hm (mem_minimumDisplacements.mpr
      ⟨y, hC, a.point x b r true d, hD, a.point_parity x b r false c, ?_, hd⟩)
    change (differingAxes y (a.point x b r true d)).card = 2
    rw [hd, card_pair hil]
  by_cases h : d = c
  · subst d
    apply hforbid a.i_ne_k hmk
    rw [a.flip_i, a.flip_k, Bool.not_not] <;> rfl
  · have hd : d = !c := Bool.eq_not_of_ne h
    apply hforbid a.i_ne_j hmj
    rw [a.flip_i, a.flip_j, Bool.not_not, hd] <;> rfl

private theorem slice_capacity {selected : Occupancy} {r : Fin 8}
    (hex : ∀ c d, selected r false c = true → selected r true d = true → False) :
    sideCount selected r false + sideCount selected r true ≤ 2 := by
  by_cases h₀ : selected r false false = true <;>
    by_cases h₁ : selected r false true = true
  · have hr₀ := Bool.eq_false_iff.mpr (hex false false h₀)
    have hr₁ := Bool.eq_false_iff.mpr (hex false true h₀)
    simp [sideCount, bit, h₀, h₁, hr₀, hr₁]
  · have hr₀ := Bool.eq_false_iff.mpr (hex false false h₀)
    have hr₁ := Bool.eq_false_iff.mpr (hex false true h₀)
    simp [sideCount, bit, h₀, Bool.eq_false_iff.mpr h₁, hr₀, hr₁]
  · have hr₀ := Bool.eq_false_iff.mpr (hex true false h₁)
    have hr₁ := Bool.eq_false_iff.mpr (hex true true h₁)
    simp [sideCount, bit, Bool.eq_false_iff.mpr h₀, h₁, hr₀, hr₁]
  · simp only [sideCount, Bool.eq_false_iff.mpr h₀, Bool.eq_false_iff.mpr h₁, bit,
      Bool.false_eq_true, if_false, Nat.zero_add]
    cases selected r true false <;> cases selected r true true <;> decide

open Classical in
private theorem Axes.slice_total (a : Axes) (C D : Finset (Q 9)) (x : Q 9) (b : Bool) :
    (parityBank C a.A x b).card + (parityBank D a.A (cubeFlip x a.i) b).card =
      ∑ r : Fin 8, (sideCount (a.selected C D x b) r false +
        sideCount (a.selected C D x b) r true) := by
  rw [sum_add_distrib]
  exact congrArg₂ Nat.add (a.card_selected C D x b false) (a.card_selected C D x b true)

private theorem single_slot {selected : Occupancy} {r : Fin 8}
    (h : sideCount selected r false + sideCount selected r true = 1) :
    ∃ s c, selected r s c = true ∧
      ∀ t d, selected r t d = true → t = s ∧ d = c := by
  classical
  let T : Finset (Bool × Bool) := univ.filter fun u => selected r u.1 u.2 = true
  have hT : T.card = 1 := by
    rw [show T.card = ∑ u : Bool × Bool, bit (selected r u.1 u.2) from by
      simp only [T, card_eq_sum_ones, sum_filter, bit]]
    rw [Fintype.sum_prod_type]
    simp only [show (univ : Finset Bool) = {false, true} from by decide +kernel,
      sum_insert (show false ∉ ({true} : Finset Bool) by decide), sum_singleton]
    exact h
  obtain ⟨⟨s, c⟩, he⟩ := card_eq_one.mp hT
  refine ⟨s, c, (mem_filter.mp (show (s, c) ∈ T by rw [he]; exact mem_singleton_self _)).2, ?_⟩
  intro t d hd
  have hm : (t, d) ∈ T := mem_filter.mpr ⟨mem_univ _, hd⟩
  rw [he, mem_singleton] at hm
  exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩

private theorem Axes.defect (a : Axes) {C D : Finset (Q 9)} (x : Q 9) (b : Bool)
    (hmj : ({a.i, a.j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({a.i, a.k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (htotal : (parityBank C a.A x b).card + (parityBank D a.A (cubeFlip x a.i) b).card = 15) :
    let L := parityBank C a.A x b
    let R := parityBank D a.A (cubeFlip x a.i) b
    ∃ y ∈ L ∪ R, ∀ v ∈ L ∪ R, v ∘ a.f = y ∘ a.f → v = y := by
  intro L R
  let selected := a.selected C D x b
  obtain ⟨r, hr, _⟩ := unique_defect
    (fun r => sideCount selected r false + sideCount selected r true)
    (fun r => slice_capacity (a.exclusive hmj hmk r))
    ((a.slice_total C D x b).symm.trans htotal)
  obtain ⟨s, c, hy, hunique⟩ := single_slot hr
  have hmem (r : Fin 8) (s c : Bool) :
      a.point x b r s c ∈ parityBank (sideSupport C D s) a.A (a.centre x s) b ↔
        selected r s c = true := by
    change _ ↔ a.selected C D x b r s c = true
    rw [mem_parityBank, a.selected_iff]
    exact ⟨And.left, fun h => ⟨h, a.point_fibre x b r s c, a.point_parity x b r s c⟩⟩
  have hput (s : Bool) {v : Q 9}
      (hv : v ∈ parityBank (sideSupport C D s) a.A (a.centre x s) b) : v ∈ L ∪ R := by
    cases s
    · exact mem_union_left R hv
    · exact mem_union_right L hv
  have hget (v : Q 9) (hv : v ∈ L ∪ R) :
      ∃ t, v ∈ parityBank (sideSupport C D t) a.A (a.centre x t) b := by
    rcases mem_union.mp hv with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨a.point x b r s c, hput s ((hmem r s c).mpr hy), ?_⟩
  intro v hv hp
  obtain ⟨t, ht⟩ := hget v hv
  obtain ⟨u, d, rfl⟩ := a.point_exists (x := x)
    (mem_parityBank.mp ht).2.2 (mem_parityBank.mp ht).2.1
  have he := (a.point_project_eq x b b u r t d s c).mp hp
  subst u
  obtain ⟨rfl, rfl⟩ := hunique t d ((hmem r t d).mp ht)
  rfl

private theorem both_slots {a b : Bool} (h : bit a + bit b = 2) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [bit]

private theorem normalized_selected {selected : Occupancy}
    (hroot : selected 0 false false = true)
    (hunique : ∀ s c, selected 0 s c = true → s = false ∧ c = false)
    (hfull : ∀ r, r ≠ 0 → sideCount selected r false + sideCount selected r true = 2)
    (hex : ∀ r c d, selected r false c = true → selected r true d = true → False) :
    ∃ owner : Fin 8 → Bool, owner 0 = false ∧
      ∀ r s c, selected r s c = chosen owner r s c := by
  let owner : Fin 8 → Bool := fun r => selected r true false || selected r true true
  have hr (c : Bool) : selected 0 true c = false :=
    Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hunique true c h).1
  have hl : selected 0 false true = false :=
    Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hunique false true h).2
  have h0 : owner 0 = false := by simp [owner, hr]
  refine ⟨owner, h0, ?_⟩
  intro r s c
  by_cases hz : r = 0
  · subst r
    cases s <;> cases c <;> simp [chosen, pairAt, present, h0, hroot, hl, hr]
  · have hsum := hfull r hz
    by_cases hb : owner r = true
    · obtain ⟨d, hd⟩ : ∃ d, selected r true d = true := by
        change (selected r true false || selected r true true) = true at hb
        rcases Bool.or_eq_true_iff.mp hb with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      have hcL (c : Bool) : selected r false c = false :=
        Bool.eq_false_iff.mpr fun h => hex r c d h hd
      have hpair : bit (selected r true false) + bit (selected r true true) = 2 := by
        simpa [sideCount, hcL, bit] using hsum
      have hcR (c : Bool) : selected r true c = true := by
        obtain ⟨h₀, h₁⟩ := both_slots hpair
        cases c
        · exact h₀
        · exact h₁
      cases s <;> simp [chosen, pairAt, present, hb, hz, hcL, hcR]
    · have hb' := Bool.eq_false_iff.mpr hb
      have hright : selected r true false = false ∧ selected r true true = false :=
        Bool.or_eq_false_iff.mp hb'
      have hcR (c : Bool) : selected r true c = false := by
        cases c
        · exact hright.1
        · exact hright.2
      have hpair : bit (selected r false false) + bit (selected r false true) = 2 := by
        simpa [sideCount, hcR, bit] using hsum
      have hcL (c : Bool) : selected r false c = true := by
        obtain ⟨h₀, h₁⟩ := both_slots hpair
        cases c
        · exact h₀
        · exact h₁
      cases s <;> simp [chosen, pairAt, present, hb', hz, hcL, hcR]

private def Axes.degreeAxes (a : Axes) : Fin 6 ↪ Fin 9 where
  toFun := ![a.k, a.j, a.f 0, a.f 1, a.f 2, a.i]
  inj' := by
    have hf₀₁ : a.f 0 ≠ a.f 1 := a.f.injective.ne (by decide)
    have hf₀₂ : a.f 0 ≠ a.f 2 := a.f.injective.ne (by decide)
    have hf₁₂ : a.f 1 ≠ a.f 2 := a.f.injective.ne (by decide)
    have hfj (t : Fin 3) := (a.active t).2.1
    have hfk (t : Fin 3) := (a.active t).2.2
    have hfi (t : Fin 3) := a.active_ne_i t
    intro u v he
    fin_cases u <;> fin_cases v <;>
      simp_all [a.hjk, a.i_ne_j, a.i_ne_k, hfj, hfk, hfi, hf₀₁, hf₀₂, hf₁₂, Ne.symm]

open Classical in
private theorem colour_of_adjacent {C D : Finset (Q 9)}
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    {y v : Q 9} {s : Bool} (hy : y ∈ C ∪ D) (hv : v ∈ sideSupport C D s)
    (ha : (hypercube 9).Adj y v) : decide (y ∈ D) = s := by
  cases s
  · exact decide_eq_false (fun h => hsep v hv y h ha.symm)
  · apply decide_eq_true
    rcases mem_union.mp hy with hc | hd
    · exact (hsep y hc v hv ha).elim
    · exact hd

open Classical in
private theorem Axes.geometry (a : Axes) {C D : Finset (Q 9)} (x : Q 9)
    (b : Bool) (owner : Fin 8 → Bool)
    (hchosen : ∀ r s c, a.selected C D x b r s c = chosen owner r s c)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D)) :
    Geometry owner (fun r s c => decide (a.point x (!b) r s c ∈ C ∪ D))
      (fun r s c => decide (a.point x (!b) r s c ∈ D)) := by
  have hm (r : Fin 8) (s c : Bool) :
      chosen owner r s c = true ↔ a.point x b r s c ∈ sideSupport C D s := by
    rw [← hchosen r s c]
    exact a.selected_iff C D x b r s c
  have hu {v : Q 9} {s : Bool} (h : v ∈ sideSupport C D s) : v ∈ C ∪ D := by
    cases s
    · exact mem_union_left D h
    · exact mem_union_right C h
  have hfree (r : Fin 8) (s c : Bool) :
      (site owner r).free s c = bit (chosen owner r s false) + bit (chosen owner r s true) +
        bit (chosen owner (next r 0) s c) + bit (chosen owner (next r 1) s c) +
        bit (chosen owner (next r 2) s c) := rfl
  have hacross (r : Fin 8) (s c : Bool) :
      (site owner r).across s c = chosen owner r (!s) c := rfl
  have hk (r : Fin 8) (s c : Bool) :
      chosen owner r s c = true →
      cubeFlip (a.point x (!b) r s c) a.k ∈ sideSupport C D s := by
    rw [a.flip_k, Bool.not_not]
    exact (hm r s c).mp
  have hj (r : Fin 8) (s c : Bool) :
      chosen owner r s (!c) = true →
      cubeFlip (a.point x (!b) r s c) a.j ∈ sideSupport C D s := by
    rw [a.flip_j, Bool.not_not]
    exact (hm r s (!c)).mp
  have ha (r : Fin 8) (s c : Bool) (t : Fin 3) :
      chosen owner (next r t) s c = true →
      cubeFlip (a.point x (!b) r s c) (a.f t) ∈ sideSupport C D s := by
    rw [a.flip_active, Bool.not_not]
    exact (hm (next r t) s c).mp
  have hi (r : Fin 8) (s c : Bool) :
      chosen owner r (!s) c = true →
      cubeFlip (a.point x (!b) r s c) a.i ∈ sideSupport C D (!s) := by
    rw [a.flip_i, Bool.not_not]
    exact (hm r (!s) c).mp
  constructor
  · intro r s c ho
    let y := a.point x (!b) r s c
    let n : Fin 6 → Bool := ![chosen owner r s c, chosen owner r s (!c),
      chosen owner (next r 0) s c, chosen owner (next r 1) s c,
      chosen owner (next r 2) s c, chosen owner r (!s) c]
    let T : Finset (Fin 6) := univ.filter fun t => n t = true
    have hsub : T.map a.degreeAxes ⊆ directions (C ∪ D) y := by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hl
      have hn := (mem_filter.mp ht).2
      apply (mem_directions _ _ _).mpr
      fin_cases t
      · exact hu (hk r s c hn)
      · exact hu (hj r s c hn)
      · exact hu (ha r s c 0 hn)
      · exact hu (ha r s c 1 hn)
      · exact hu (ha r s c 2 hn)
      · exact hu (hi r s c hn)
    have hbound := (card_le_card hsub).trans (hdeg y (of_decide_eq_true ho))
    rw [card_map] at hbound
    have hcard : T.card = ∑ t : Fin 6, bit (n t) := by
      simp only [T, card_eq_sum_ones, sum_filter, bit]
    rw [hcard] at hbound
    rw [hfree, hacross]
    simp [Fin.sum_univ_succ, Fin.sum_univ_zero, n] at hbound
    cases c <;> simp at hbound ⊢ <;> omega
  · intro r s c ho hf
    let y := a.point x (!b) r s c
    have hy : y ∈ C ∪ D := of_decide_eq_true ho
    have hnear : ∃ l, cubeFlip y l ∈ sideSupport C D s := by
      by_contra! hn
      have hsame : chosen owner r s c = false :=
        Bool.eq_false_iff.mpr fun h => hn a.k (hk r s c h)
      have hother : chosen owner r s (!c) = false :=
        Bool.eq_false_iff.mpr fun h => hn a.j (hj r s c h)
      have hactive (t : Fin 3) : chosen owner (next r t) s c = false :=
        Bool.eq_false_iff.mpr fun h => hn (a.f t) (ha r s c t h)
      rw [hfree] at hf
      cases c <;> simp_all [bit]
    obtain ⟨l, hl⟩ := hnear
    exact colour_of_adjacent hsep hy hl (flip_adj y l)
  · intro r s c ho ht
    rw [hacross] at ht
    exact colour_of_adjacent hsep (of_decide_eq_true ho) (hi r s c ht) (flip_adj _ _)
  · intro r s h₀ h₁ ho
    apply Bool.eq_false_iff.mpr
    intro hbad
    let y := a.point x (!b) r s false
    have hsquare := no_selected_square hbal a.hjk (show y ∈ C ∪ D from of_decide_eq_true ho)
      (hu (hj r s false h₁)) (hu (hk r s false h₀))
    apply hsquare
    rw [show y = a.point x (!b) r s false from rfl, a.flip_j, a.flip_k, Bool.not_not]
    exact of_decide_eq_true hbad

/-- The orientation in which the deficient slice's unique point is on the left. -/
private theorem Axes.oriented (a : Axes) {C D : Finset (Q 9)} (z : Q 9) (b : Bool)
    (hmj : ({a.i, a.j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({a.i, a.k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hR : (parityBank D a.A (cubeFlip z a.i) b).Nonempty)
    (htotal : (parityBank C a.A z b).card + (parityBank D a.A (cubeFlip z a.i) b).card = 15)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D))
    (hopp : 13 ≤ (parityBank (C ∪ D) a.A z (!b)).card +
      (parityBank (C ∪ D) a.A (cubeFlip z a.i) (!b)).card)
    {x : Q 9} (hx : x ∈ parityBank C a.A z b)
    (hdef : ∀ y ∈ parityBank C a.A z b ∪ parityBank D a.A (cubeFlip z a.i) b,
      y ∘ a.f = x ∘ a.f → y = x) :
    (parityBank C a.A z b).card = 1 ∧ (parityBank D a.A (cubeFlip z a.i) b).card = 14 := by
  classical
  obtain ⟨hxC, hxF, hxP⟩ := mem_parityBank.mp hx
  have hxF' := sameFibre_flip_both hxF a.i
  have hLbank (S : Finset (Q 9)) (p : Bool) :
      parityBank S a.A x p = parityBank S a.A z p :=
    bank_centre_congr hxF
  have hRbank (S : Finset (Q 9)) (p : Bool) :
      parityBank S a.A (cubeFlip x a.i) p = parityBank S a.A (cubeFlip z a.i) p :=
    bank_centre_congr hxF'
  let selected := a.selected C D x b
  have hp₀ : a.point x b 0 false false = x := by rw [← hxP, a.point_zero]
  have hroot : selected 0 false false = true :=
    (a.selected_iff C D x b 0 false false).mpr (by rw [hp₀]; exact hxC)
  have hunique (s c : Bool) (h : selected 0 s c = true) : s = false ∧ c = false := by
    let y := a.point x b 0 s c
    have hy : y ∈ parityBank (sideSupport C D s) a.A (a.centre x s) b :=
      mem_parityBank.mpr ⟨(a.selected_iff C D x b 0 s c).mp h,
        a.point_fibre x b 0 s c, a.point_parity x b 0 s c⟩
    have hy' : y ∈ parityBank C a.A z b ∪ parityBank D a.A (cubeFlip z a.i) b := by
      cases s
      · apply mem_union_left
        rw [← hLbank C b]
        exact hy
      · apply mem_union_right
        rw [← hRbank D b]
        exact hy
    have he : y = x := hdef y hy' (by
      rw [← hp₀]
      exact (a.point_project_eq x b b 0 0 s c false false).mpr rfl)
    exact ⟨a.point_side_eq x b b 0 0 s c false false (he.trans hp₀.symm),
      a.point_corner_eq x b b 0 0 s c false false (he.trans hp₀.symm)⟩
  have hrootCount : sideCount selected 0 false + sideCount selected 0 true = 1 := by
    have hnot (c : Bool) : selected 0 true c = false :=
      Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hunique true c h).1
    have hc : selected 0 false true = false :=
      Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hunique false true h).2
    simp [sideCount, bit, hroot, hnot, hc]
  have hsum : ∑ r : Fin 8, (sideCount selected r false + sideCount selected r true) = 15 := by
    rw [← a.slice_total C D x b, hLbank, hRbank]
    exact htotal
  have hex (r : Fin 8) := a.exclusive (x := x) hmj hmk r
  obtain ⟨d, _, hfull⟩ := unique_defect
    (fun r => sideCount selected r false + sideCount selected r true)
    (fun r => slice_capacity (hex r)) hsum
  have hd : d = 0 := by
    by_contra hn
    have h := hfull 0 (Ne.symm hn)
    omega
  subst d
  obtain ⟨owner, h0, hchosen⟩ := normalized_selected hroot hunique hfull hex
  have hother : ∃ r, owner r = true := by
    obtain ⟨y, hy⟩ := hR
    rw [← hRbank D b] at hy
    obtain ⟨hyD, hyF, hyP⟩ := mem_parityBank.mp hy
    obtain ⟨r, c, rfl⟩ := a.point_exists (x := x) (s := true) hyP hyF
    have h : chosen owner r true c = true := by
      rw [← hchosen r true c]
      exact (a.selected_iff C D x b r true c).mpr hyD
    refine ⟨r, ?_⟩
    cases he : owner r
    · simp [chosen, pairAt, present, he] at h
    · rfl
  let occupied : Occupancy := fun r s c => decide (a.point x (!b) r s c ∈ C ∪ D)
  have hcL : (parityBank C a.A z b).card = chosenCount owner false := by
    rw [← hLbank C b]
    change (parityBank (sideSupport C D false) a.A (a.centre x false) b).card = _
    rw [a.card_selected]
    unfold chosenCount
    apply sum_congr rfl
    intro r _
    rw [← hchosen, ← hchosen]
    rfl
  have hcR : (parityBank D a.A (cubeFlip z a.i) b).card = chosenCount owner true := by
    rw [← hRbank D b]
    change (parityBank (sideSupport C D true) a.A (a.centre x true) b).card = _
    rw [a.card_selected]
    unfold chosenCount
    apply sum_congr rfl
    intro r _
    rw [← hchosen, ← hchosen]
    rfl
  have hoL : (parityBank (C ∪ D) a.A z (!b)).card =
      ∑ r : Fin 8, sideCount occupied r false := by
    rw [← hLbank (C ∪ D) (!b)]
    exact a.card_bank x (!b) false (C ∪ D)
  have hoR : (parityBank (C ∪ D) a.A (cubeFlip z a.i) (!b)).card =
      ∑ r : Fin 8, sideCount occupied r true := by
    rw [← hRbank (C ∪ D) (!b)]
    exact a.card_bank x (!b) true (C ∪ D)
  have hosum : (∑ r : Fin 8, sideCount occupied r false) +
      (∑ r : Fin 8, sideCount occupied r true) = totalOpposite occupied := by
    have expand (n : Fin 8 → ℕ) :
        (∑ r, n r) = n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 := by
      simp [Fin.sum_univ_succ, Nat.add_assoc]
    rw [expand, expand]
    simp only [totalOpposite]
    omega
  have hscore : 43 ≤ 2 * 15 + totalOpposite occupied := by
    rw [hoL, hoR, hosum] at hopp
    omega
  obtain ⟨hOne, hFourteen⟩ :=
    classify h0 hother (a.geometry x b owner hchosen hsep hdeg hbal) hscore
  exact ⟨hcL.trans hOne, hcR.trans hFourteen⟩

open Classical in
/-- If two opposite chosen banks have total occupancy fifteen, at least thirteen
opposite-parity points force chosen sizes one and fourteen, in either order. -/
theorem near_fifteen_opposite_edge_split {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hL : (parityBank C (univ.map e) z b).Nonempty)
    (hR : (parityBank D (univ.map e) (cubeFlip z i) b).Nonempty)
    (htotal : (parityBank C (univ.map e) z b).card +
      (parityBank D (univ.map e) (cubeFlip z i) b).card = 15)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D))
    (hopp : 13 ≤ (parityBank (C ∪ D) (univ.map e) z (!b)).card +
      (parityBank (C ∪ D) (univ.map e) (cubeFlip z i) (!b)).card) :
    let L := parityBank C (univ.map e) z b
    let R := parityBank D (univ.map e) (cubeFlip z i) b
    (L.card = 1 ∧ R.card = 14) ∨ (L.card = 14 ∧ R.card = 1) := by
  intro L R
  let A : Finset (Fin 9) := univ.map e
  let E : Finset (Fin 9) := A \ {j, k}
  have hsub : ({j, k} : Finset (Fin 9)) ⊆ A := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hj
    · obtain rfl := mem_singleton.mp hl
      exact hk
  have hE : E.card = 3 := by
    dsimp only [E]
    rw [card_sdiff_of_subset hsub, card_pair hjk] <;> simp [A]
  let equiv : Fin 3 ≃ ↥E := (Finset.equivFinOfCardEq hE).symm
  let f : Fin 3 ↪ Fin 9 := equiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ E))
  have hf : univ.map f = E := by
    ext l
    rw [mem_map]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact (equiv t).property
    · intro hl
      refine ⟨equiv.symm ⟨l, hl⟩, mem_univ _, ?_⟩
      change (equiv (equiv.symm ⟨l, hl⟩)).val = l
      rw [Equiv.apply_symm_apply]
  let a : Axes := ⟨A, i, j, k, f, hi, hj, hk, hjk, hf⟩
  obtain ⟨x, hx, hdef⟩ := a.defect z b hmj hmk htotal
  change x ∈ L ∪ R at hx
  rcases mem_union.mp hx with hxL | hxR
  · exact Or.inl (a.oriented z b hmj hmk hR htotal hsep hdeg hbal hopp hxL hdef)
  · have hmj' : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
      rwa [minimumDisplacements_swap_two D C b]
    have hmk' : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
      rwa [minimumDisplacements_swap_two D C b]
    have hL' : (parityBank C A (cubeFlip (cubeFlip z i) i) b).Nonempty := by simpa only [BalancedCriticalSpectrum.flip_flip] using hL
    have ht' : R.card + (parityBank C A (cubeFlip (cubeFlip z i) i) b).card = 15 := by
      rw [BalancedCriticalSpectrum.flip_flip, Nat.add_comm]
      exact htotal
    have hs' : ∀ u ∈ D, ∀ v ∈ C, ¬ (hypercube 9).Adj u v :=
      fun u hu v hv ha => hsep v hv u hu ha.symm
    have hd' : ∀ u ∈ D ∪ C, (directions (D ∪ C) u).card ≤ 3 := by
      simpa only [union_comm D C] using hdeg
    have hb' : IsBalanced (D ∪ C) := by simpa only [union_comm D C] using hbal
    have ho' : 13 ≤ (parityBank (D ∪ C) A (cubeFlip z i) (!b)).card +
        (parityBank (D ∪ C) A (cubeFlip (cubeFlip z i) i) (!b)).card := by
      rw [BalancedCriticalSpectrum.flip_flip, union_comm D C, Nat.add_comm]
      exact hopp
    have hdef' : ∀ y ∈ R ∪ parityBank C A (cubeFlip (cubeFlip z i) i) b,
        y ∘ a.f = x ∘ a.f → y = x := by
      rw [BalancedCriticalSpectrum.flip_flip]
      change ∀ y ∈ R ∪ L, y ∘ a.f = x ∘ a.f → y = x
      rw [union_comm R L]
      exact hdef
    obtain ⟨hr, hl⟩ := a.oriented (cubeFlip z i) b hmj' hmk' hL' ht' hs' hd' hb' ho' hxR hdef'
    rw [BalancedCriticalSpectrum.flip_flip] at hl
    exact Or.inr ⟨hl, hr⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearFifteenBridge

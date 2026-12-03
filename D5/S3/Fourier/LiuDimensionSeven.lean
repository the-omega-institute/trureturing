/- GID: D5/S3/Fourier/LiuDimensionSeven
   generality: I
   mirror-B: D5/B/S3/Fourier/LiuDimensionSeven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Liu's minimum full Fourier support in dimension seven is twenty. -/

/-
proof_shape: nu_seven is content. Its proof establishes a signed-pair bound for
every admissible function and constructs a function attaining it.
escape_witness: the pair-fiber estimate and the explicit inverse character sum.
admission_basis: escape-witness.
Direct frozen dependencies: none.
Utility: the public theorem gives the sharp uniform bound over all functions
and attains it by an explicit construction.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
Liu's question after equation (29) in *Davenport constants with growing binary rank*
(arXiv:2610.38447v1) asks for the minimum full support in every dimension.
The lower bound uses the sign count in Lemma 5.1 and §5.3. The upper bound uses
the multiplication graph over the four-element field and an opposite-sign coset.
-/

namespace LiuSeven

open Finset
open scoped BigOperators

private abbrev V := Fin 7 → ZMod 2
private abbrev K := ZMod 3

private def dot (u x : V) : ZMod 2 := ∑ i, u i * x i

private def chi (u x : V) : K := (-1 : K) ^ (dot u x).val

private def normFactor : K := ((2 : K) ^ 7)⁻¹

private def fourier (f : V → K) (u : V) : K :=
  normFactor * ∑ x, chi u x * f x

private def synthesis (a : V → K) (x : V) : K := ∑ u, a u * chi u x

private def support (a : V → K) : Finset V := univ.filter (fun u => a u ≠ 0)

/-- Counts every nonzero coefficient, including frequency zero. -/
def sparsity (f : (Fin 7 → ZMod 2) → ZMod 3) : ℕ := (support (fourier f)).card

/-- Vanishing precisely at the zero vector. -/
def UniqueZero (f : (Fin 7 → ZMod 2) → ZMod 3) : Prop := ∀ x, f x = 0 ↔ x = 0

private theorem card_V : Fintype.card V = 128 := by
  simp [V, Fintype.card_pi]

private theorem normFactor_eq : normFactor = 2 := by
  have hpow : (2 : K) ^ 7 = 2 := by decide
  rw [normFactor, hpow]
  exact inv_eq_of_mul_eq_one_left (by decide : (2 : K) * 2 = 1)

private theorem normFactor_card : normFactor * (Fintype.card V : K) = 1 := by
  rw [card_V, normFactor_eq]
  decide

private theorem chi_symm (u x : V) : chi u x = chi x u := by
  unfold chi dot
  simp_rw [mul_comm (u _) (x _)]

@[simp] private theorem chi_zero (x : V) : chi 0 x = 1 := by
  simp [chi, dot]

@[simp] private theorem chi_zero_right (u : V) : chi u 0 = 1 := by rw [chi_symm, chi_zero]

private theorem sign_add (a b : ZMod 2) :
    (-1 : K) ^ (a + b).val = (-1 : K) ^ a.val * (-1 : K) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private theorem chi_add (u v x : V) : chi (u + v) x = chi u x * chi v x := by
  have h : dot (u + v) x = dot u x + dot v x := by
    simp [dot, Pi.add_apply, add_mul, sum_add_distrib]
  unfold chi
  rw [h, sign_add]

private theorem chi_add_right (u x y : V) : chi u (x + y) = chi u x * chi u y := by
  rw [chi_symm, chi_add, chi_symm x u, chi_symm y u]

private theorem self_add (x : V) : x + x = 0 := by
  funext i
  change x i + x i = 0
  have h (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
  exact h (x i)

private theorem add_eq_zero_iff (x y : V) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = (x + y) + y := by rw [add_assoc, self_add, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact self_add x

private def additiveCharacter (u : V) : AddChar V K where
  toFun := chi u
  map_zero_eq_one' := chi_zero_right u
  map_add_eq_mul' := chi_add_right u

private theorem character_eq_zero_iff (u : V) : additiveCharacter u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi : chi u (fun j => if j = i then 1 else 0) = 1 := by
      change additiveCharacter u _ = 1
      rw [h]
      simp
    have hd : dot u (fun j => if j = i then 1 else 0) = u i := by
      simp [dot, mul_ite]
    rw [chi, hd] at hi
    generalize u i = a at *
    change a = 0
    fin_cases a <;> first | rfl | exact False.elim (by revert hi; decide)
  · rintro rfl
    ext x
    change chi 0 x = 1
    exact chi_zero x

private theorem sum_chi (u : V) : ∑ x, chi u x = if u = 0 then (Fintype.card V : K) else 0 := by
  classical
  change ∑ x, additiveCharacter u x = _
  simp only [AddChar.sum_eq_ite, character_eq_zero_iff]

private theorem normalized_orthogonality (u v : V) :
    normFactor * (∑ x, chi u x * chi v x) = if u = v then 1 else 0 := by
  simp_rw [← chi_add]
  simp only [sum_chi, add_eq_zero_iff]
  by_cases h : u = v
  · simpa only [ite_eq_left h] using normFactor_card
  · simp [h]

private theorem fourier_synthesis (a : V → K) : fourier (synthesis a) = a := by
  funext t
  classical
  unfold fourier synthesis
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    normFactor * (∑ u, ∑ x, chi t x * (a u * chi u x)) =
        ∑ u, a u * (normFactor * ∑ x, chi t x * chi u x) := by
      simp_rw [mul_sum, mul_left_comm (chi t _) (a _), mul_left_comm normFactor (a _)]
    _ = a t := by
      simp_rw [normalized_orthogonality, mul_ite, mul_one, mul_zero]
      simp

private theorem synthesis_fourier (f : V → K) (x : V) : synthesis (fourier f) x = f x := by
  classical
  unfold synthesis fourier
  simp_rw [mul_assoc, sum_mul, ← chi_symm x, mul_sum]
  rw [sum_comm]
  calc
    (∑ y, ∑ u, normFactor * (chi u y * f y * chi x u)) =
        ∑ y, f y * (normFactor * ∑ u, chi y u * chi x u) := by
      simp_rw [mul_sum, mul_assoc]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro u _
      rw [chi_symm u y]
      ring
    _ = f x := by
      simp_rw [normalized_orthogonality, mul_ite, mul_one, mul_zero]
      simp

private theorem field_cases (a : K) : a = 0 ∨ a = 1 ∨ a = -1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem square_eq (f : V → K) (hf : UniqueZero f) (x : V) :
    f x ^ 2 = 1 - (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · subst x
    simp [(hf 0).2 rfl]
  · have hn := mt (hf x).1 hx
    rcases field_cases (f x) with h | h | h
    · exact (hn h).elim
    · simp [h, hx]
    · simp [h, hx]

private theorem fourier_square (f : V → K) (hf : UniqueZero f) (t : V) :
    fourier (fun x => f x ^ 2) t = if t = 0 then 2 else 1 := by
  unfold fourier
  simp_rw [square_eq f hf, mul_sub, mul_one, mul_ite, mul_zero]
  rw [sum_sub_distrib, sum_chi]
  simp only [sum_ite_eq', mem_univ, ite_true, chi_zero_right]
  rw [mul_sub, normFactor_eq]
  have hn : normFactor * (Fintype.card V : K) = 1 := normFactor_card
  rw [normFactor_eq] at hn
  split_ifs <;> simp_all <;> decide

section SignedPairs

set_option maxRecDepth 2048
set_option maxHeartbeats 600000

attribute [local irreducible] fourier support sparsity

private theorem mem_support (a : V → K) (u : V) :
    u ∈ support a ↔ a u ≠ 0 := by simp [support]

private def positive (a : V → K) : Finset V := univ.filter (fun u => a u = 1)

private def negative (a : V → K) : Finset V := univ.filter (fun u => a u = -1)

private theorem support_signs (a : V → K) :
    (support a).filter (fun u => a u = 1) = positive a ∧
    (support a).filter (fun u => a u ≠ 1) = negative a := by
  have h₁ : (1 : K) ≠ 0 := by decide
  have h₂ : (-1 : K) ≠ 1 := by decide
  have h₃ : (-1 : K) ≠ 0 := by decide
  constructor <;> ext u <;> simp only [positive, negative, mem_filter, mem_univ, true_and,
    mem_support]
  · exact ⟨And.right, fun h => ⟨h ▸ h₁, h⟩⟩
  · rcases field_cases (a u) with h | h | h <;> simp [h, h₁, h₂, h₃, Ne.symm h₂]

private theorem card_signs (a : V → K) :
    (positive a).card + (negative a).card = (support a).card := by
  rw [← (support_signs a).1, ← (support_signs a).2]
  exact card_filter_add_card_filter_not _

private theorem sum_signs (a : V → K) :
    (∑ u, a u) = ((positive a).card : K) - ((negative a).card : K) := by
  classical
  calc
    (∑ u, a u) = ∑ u, ((if a u = 1 then 1 else 0) - (if a u = -1 then 1 else 0) : K) := by
      apply sum_congr rfl
      intro u _
      rcases field_cases (a u) with h | h | h <;> rw [h] <;> decide
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
      simp [positive, negative]

/-- The ordered-pair expansion of the square at a direction, restricted to the support. -/
private theorem square_convolution (f : V → K) (t : V) :
    let a := fourier f
    fourier (fun x => f x ^ 2) t =
      ∑ p ∈ ((support a) ×ˢ (support a)).filter (fun p => p.1 + p.2 = t),
        a p.1 * a p.2 := by
  classical
  let a := fourier f
  let c : V → K := fun t =>
    ∑ p ∈ ((support a) ×ˢ (support a)).filter (fun p => p.1 + p.2 = t), a p.1 * a p.2
  change fourier (fun x => f x ^ 2) t = c t
  have hs : synthesis c = fun x => f x ^ 2 := by
    funext x
    have hsupport : (∑ u ∈ support a, a u * chi u x) = f x := by
      rw [← synthesis_fourier f x]
      unfold synthesis
      apply sum_subset (subset_univ (support a))
      intro u _ hu
      have hz : a u = 0 := by simpa [mem_support] using hu
      rw [hz, zero_mul]
    calc
      synthesis c x = ∑ p ∈ (support a) ×ˢ (support a), (a p.1 * a p.2) * chi (p.1 + p.2) x := by
        unfold synthesis
        simp_rw [c, sum_mul]
        have hm : Set.MapsTo (fun p : V × V => p.1 + p.2)
            ((support a) ×ˢ (support a) : Finset (V × V)) (univ : Finset V) :=
          fun _ _ => mem_univ _
        rw [← sum_fiberwise_of_maps_to hm
          (fun p => (a p.1 * a p.2) * chi (p.1 + p.2) x)]
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = (∑ u ∈ support a, a u * chi u x) ^ 2 := by
        rw [pow_two, sum_mul_sum, sum_product]
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        rw [chi_add]
        ring
      _ = f x ^ 2 := by rw [hsupport]
  rw [← hs, fourier_synthesis]

private theorem square_convolution_zero (f : V → K) :
    fourier (fun x => f x ^ 2) 0 = ((sparsity f : ℕ) : K) := by
  classical
  let a := fourier f
  have hd : (((support a) ×ˢ (support a)).filter (fun p => p.1 + p.2 = 0)) =
      (support a).diag := by
    ext p
    simp [mem_diag, add_eq_zero_iff]
    aesop
  rw [square_convolution]
  change (∑ p ∈ (((support a) ×ˢ (support a)).filter (fun p => p.1 + p.2 = 0)),
    a p.1 * a p.2) = _
  rw [hd]
  calc
    (∑ p ∈ (support a).diag, a p.1 * a p.2) =
        ∑ p ∈ (support a).diag, (1 : K) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hmem, heq⟩ := mem_diag.mp hp
      have hn := (mem_support a p.1).mp hmem
      rw [← heq]
      rcases field_cases (a p.1) with h | h | h
      · exact (hn h).elim
      · rw [h, one_mul]
      · rw [h, neg_mul_neg, one_mul]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one, diag_card, sparsity, a]

private def pairSum : Sym2 V → V :=
  Sym2.lift ⟨fun u v => u + v, add_comm⟩

private def pairWeight (a : V → K) : Sym2 V → K :=
  Sym2.lift ⟨fun u v => a u * a v, fun u v => mul_comm (a u) (a v)⟩

@[simp] private theorem pairSum_mk (p : V × V) :
    pairSum (Sym2.mk.uncurry p) = p.1 + p.2 := rfl

@[simp] private theorem pairWeight_mk (a : V → K) (p : V × V) :
    pairWeight a (Sym2.mk.uncurry p) = a p.1 * a p.2 := rfl

private def pairs (a : V → K) : Finset (Sym2 V) :=
  (support a).offDiag.image Sym2.mk.uncurry

private def pairFiber (a : V → K) (t : V) : Finset (Sym2 V) :=
  (pairs a).filter (fun p => pairSum p = t)

private def mixedPairs (a : V → K) : Finset (Sym2 V) :=
  ((positive a) ×ˢ (negative a)).image Sym2.mk.uncurry

private def mixedFiber (a : V → K) (t : V) : Finset (Sym2 V) :=
  (mixedPairs a).filter (fun p => pairSum p = t)

private def nonzeroDirections : Finset V := univ.erase 0

private theorem card_nonzeroDirections : nonzeroDirections.card = 127 := by
  simp [nonzeroDirections]

private theorem pair_maps (a : V → K) {p : Sym2 V} (hp : p ∈ pairs a) :
    pairSum p ∈ nonzeroDirections := by
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hp
  simp only [mem_offDiag, ne_eq] at huv
  change u + v ∈ nonzeroDirections
  simp [nonzeroDirections, add_eq_zero_iff, huv.2.2]

private theorem mixed_subset (a : V → K) : mixedPairs a ⊆ pairs a := by
  intro p hp
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  simp only [positive, negative, mem_filter, mem_univ, true_and] at hu hv
  have h₁ : (1 : K) ≠ 0 := by decide
  have h₂ : (-1 : K) ≠ 0 := by decide
  have h₃ : (1 : K) ≠ -1 := by decide
  refine mem_image.mpr ⟨(u,v), mem_offDiag.mpr ⟨(mem_support a u).2 (hu ▸ h₁),
    (mem_support a v).2 (hv ▸ h₂), ?_⟩, rfl⟩
  intro h
  change u = v at h
  subst v
  exact h₃ (hu.symm.trans hv)

private theorem card_pairs (a : V → K) :
    (pairs a).card = (support a).card.choose 2 :=
  Sym2.card_image_offDiag _

private theorem card_mixedPairs_le (a : V → K) :
    (mixedPairs a).card ≤ (positive a).card * (negative a).card :=
  card_image_le.trans_eq (card_product _ _)

private theorem orderedFiber_eq (a : V → K) {t : V} (ht : t ≠ 0) :
    (((support a) ×ˢ (support a)).filter (fun p => p.1 + p.2 = t)) =
      (support a).offDiag.filter (fun p => p.1 + p.2 = t) := by
  ext p
  simp only [mem_filter, mem_product, mem_offDiag]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, he⟩
    refine ⟨⟨h₁, h₂, ?_⟩, he⟩
    exact fun h => ht (he.symm.trans ((add_eq_zero_iff _ _).2 h))
  · rintro ⟨⟨h₁, h₂, _⟩, he⟩
    exact ⟨⟨h₁, h₂⟩, he⟩

private theorem orderedFiber_maps (a : V → K) {t : V} {p : V × V}
    (hp : p ∈ (support a).offDiag.filter (fun p => p.1 + p.2 = t)) :
    Sym2.mk.uncurry p ∈ pairFiber a t := by
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, ht⟩

private theorem ordered_preimages (a : V → K) {t : V} {z : Sym2 V}
    (hz : z ∈ pairFiber a t) :
    ∃ p : V × V, p ≠ p.swap ∧ Sym2.mk.uncurry p = z ∧
      ((support a).offDiag.filter (fun q => q.1 + q.2 = t)).filter
        (fun q => Sym2.mk.uncurry q = z) = {p, p.swap} := by
  obtain ⟨hz, ht⟩ := mem_filter.mp hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  have hswap : p.swap ∈ (support a).offDiag := by
    simpa [mem_offDiag, ne_comm, and_left_comm] using hp
  have hne : p ≠ p.swap := by
    intro h
    exact (mem_offDiag.mp hp).2.2 (congrArg Prod.fst h)
  refine ⟨p, hne, rfl, ?_⟩
  ext q
  simp only [mem_filter, mem_insert, mem_singleton, Function.uncurry, Sym2.mk_eq_mk_iff]
  constructor
  · exact And.right
  · rintro (rfl | rfl)
    · exact ⟨⟨hp, ht⟩, Or.inl rfl⟩
    · exact ⟨⟨hswap, by simpa [add_comm] using ht⟩, Or.inr (Prod.swap_swap _).symm⟩

/-- Each unordered off-zero pair occurs twice in the ordered convolution. -/
private theorem offzero_signed_sum (f : V → K) (hf : UniqueZero f) (t : V) (ht : t ≠ 0) :
    let a := fourier f
    ∑ p ∈ pairFiber a t, pairWeight a p = -1 := by
  classical
  let a := fourier f
  change (∑ p ∈ pairFiber a t, pairWeight a p) = -1
  have h := fourier_square f hf t
  rw [ite_eq_right ht, square_convolution, orderedFiber_eq a ht] at h
  have hsum :
      (∑ q ∈ (support a).offDiag.filter (fun q => q.1 + q.2 = t), a q.1 * a q.2) =
        2 * ∑ p ∈ pairFiber a t, pairWeight a p := by
    have hm : Set.MapsTo (Sym2.mk.uncurry : (V × V) → Sym2 V)
        ((support a).offDiag.filter (fun q => q.1 + q.2 = t)) (pairFiber a t) :=
      fun _ hq => orderedFiber_maps a hq
    rw [← sum_fiberwise_of_maps_to hm (fun q : V × V => a q.1 * a q.2), mul_sum]
    apply sum_congr rfl
    intro z hz
    obtain ⟨p, hne, rfl, hpre⟩ := ordered_preimages a hz
    rw [hpre, sum_insert (by simpa using hne), sum_singleton, pairWeight_mk]
    change a p.1 * a p.2 + a p.2 * a p.1 = 2 * (a p.1 * a p.2)
    ring
  change (∑ p ∈ (support a).offDiag.filter (fun p => p.1 + p.2 = t),
    a p.1 * a p.2) = 1 at h
  rw [hsum] at h
  apply mul_left_cancel₀ (by decide : (2 : K) ≠ 0)
  exact h.trans (by decide : (2 : K) * (-1) = 1).symm

private theorem pairWeight_neg_mem_mixed {a : V → K} {z : Sym2 V}
    (hz : z ∈ pairs a) (hw : pairWeight a z = -1) : z ∈ mixedPairs a := by
  obtain ⟨⟨u, v⟩, hmem, rfl⟩ := mem_image.mp hz
  have hnu := (mem_support a u).mp (mem_offDiag.mp hmem).1
  have hnv := (mem_support a v).mp (mem_offDiag.mp hmem).2.1
  rw [pairWeight_mk] at hw
  rcases (field_cases (a u)).resolve_left hnu with hu | hu <;>
    rcases (field_cases (a v)).resolve_left hnv with hv | hv
  · rw [hu, hv] at hw
    exact False.elim (by revert hw; decide)
  · exact mem_image.mpr ⟨(u,v), by simp [positive, negative, hu, hv], rfl⟩
  · exact mem_image.mpr ⟨(v,u), by simp [positive, negative, hu, hv], Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [hu, hv] at hw
    exact False.elim (by revert hw; decide)

private theorem offzero_fiber_positive (f : V → K) (hf : UniqueZero f)
    (t : V) (ht : t ≠ 0) : 1 ≤ (pairFiber (fourier f) t).card := by
  by_contra! h
  have he := card_eq_zero.mp (by omega : (pairFiber (fourier f) t).card = 0)
  have hs := offzero_signed_sum f hf t ht
  change (∑ p ∈ pairFiber (fourier f) t, pairWeight (fourier f) p) = -1 at hs
  rw [he, sum_empty] at hs
  exact (by decide : (0 : K) ≠ -1) hs

/-- A uniquely represented nonzero direction has a mixed-sign pair. -/
private theorem unique_pair_mixed (f : V → K) (hf : UniqueZero f) (t : V) (ht : t ≠ 0)
    (hu : (pairFiber (fourier f) t).card = 1) :
    1 ≤ (mixedFiber (fourier f) t).card := by
  obtain ⟨z, hz⟩ := card_eq_one.mp hu
  have hm : z ∈ pairFiber (fourier f) t := by rw [hz]; exact mem_singleton_self _
  have hs := offzero_signed_sum f hf t ht
  change (∑ p ∈ pairFiber (fourier f) t, pairWeight (fourier f) p) = -1 at hs
  rw [hz, sum_singleton] at hs
  exact card_pos.mpr ⟨z, mem_filter.mpr ⟨pairWeight_neg_mem_mixed (mem_filter.mp hm).1 hs,
    (mem_filter.mp hm).2⟩⟩

/-- All four sign and counting conclusions of the dimension-seven signed pair bound. -/
private theorem signed_pair_bound (f : V → K) (hf : UniqueZero f) :
    let n := sparsity f
    let P := (positive (fourier f)).card
    let Q := (negative (fourier f)).card
    P + Q = n ∧ n % 3 = 2 ∧ (P : K) = (Q : K) ∧
      127 ≤ n.choose 2 ∧ 2 * 127 ≤ n.choose 2 + P * Q := by
  classical
  let a := fourier f
  have hn := square_convolution_zero f
  rw [fourier_square f hf, ite_eq_left rfl] at hn
  have hmod : sparsity f % 3 = 2 := by
    have hval := congrArg ZMod.val hn.symm
    rw [ZMod.val_natCast] at hval
    exact hval.trans (by rfl : (2 : K).val = 2)
  have hbal : ((positive a).card : K) = ((negative a).card : K) := by
    have hs := synthesis_fourier f 0
    unfold synthesis at hs
    simp only [chi_zero_right, mul_one, (hf 0).2 rfl] at hs
    rw [sum_signs] at hs
    exact sub_eq_zero.mp hs
  have hpair :
      ∑ t ∈ nonzeroDirections, (pairFiber a t).card = (sparsity f).choose 2 :=
    (card_eq_sum_card_fiberwise (fun _ => pair_maps a)).symm.trans
      (by simpa only [sparsity] using card_pairs a)
  have hmixed :
      ∑ t ∈ nonzeroDirections, (mixedFiber a t).card ≤ (positive a).card * (negative a).card :=
    (card_eq_sum_card_fiberwise (fun _ h => pair_maps a (mixed_subset a h))).symm.le.trans
      (card_mixedPairs_le a)
  have hcard : (positive a).card + (negative a).card = sparsity f := by
    simpa only [sparsity] using card_signs a
  refine ⟨hcard, hmod, hbal, ?_, ?_⟩
  · rw [← hpair, ← card_nonzeroDirections, card_eq_sum_ones]
    exact sum_le_sum fun t ht => offzero_fiber_positive f hf t (mem_erase.mp ht).1
  · rw [← hpair, ← card_nonzeroDirections]
    calc
      2 * nonzeroDirections.card = ∑ _t ∈ nonzeroDirections, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ t ∈ nonzeroDirections, ((pairFiber a t).card + (mixedFiber a t).card) := by
        apply sum_le_sum
        intro t ht
        have ht0 := (mem_erase.mp ht).1
        have hp : 1 ≤ (pairFiber a t).card := offzero_fiber_positive f hf t ht0
        by_cases hu : (pairFiber a t).card = 1
        · have hm : 1 ≤ (mixedFiber a t).card := unique_pair_mixed f hf t ht0 hu
          exact Nat.add_le_add hp hm
        · exact (Nat.succ_le_of_lt (lt_of_le_of_ne hp (Ne.symm hu))).trans
            (Nat.le_add_right _ _)
      _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_left hmixed _

private theorem sign_product_le (P Q : ℕ) (ht : P + Q ≤ 17) : P * Q ≤ 72 := by
  have hsquare : (P + Q) * (P + Q) ≤ 17 * 17 := Nat.mul_le_mul ht ht
  have hfour : 4 * (P * Q) ≤ (P + Q) * (P + Q) := by
    zify
    nlinarith [sq_nonneg ((P : ℤ) - Q)]
  omega

private theorem sparsity_lower_bound (f : V → K) (hf : UniqueZero f) : 20 ≤ sparsity f := by
  obtain ⟨hs, hm, _, _, hb⟩ := signed_pair_bound f hf
  by_contra! h
  have hn : sparsity f ≤ 17 := by omega
  have hc : (sparsity f).choose 2 ≤ 136 :=
    (Nat.choose_le_choose 2 hn).trans_eq (by decide)
  have hprod := sign_product_le _ _ (hs.trans_le hn)
  omega

end SignedPairs

section SymbolicWitness

private abbrev Bit := ZMod 2
private abbrev Quad := Bit × Bit
private abbrev Coordinates := Quad × Quad × Quad × Bit

/-- Three binary pairs and the last binary coordinate of the cube. -/
private def cubeChart : Coordinates ≃ V where
  toFun p := ![p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2]
  invFun v := ((v 0, v 1), (v 2, v 3), (v 4, v 5), v 6)
  left_inv := by rintro ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, ⟨c₀, c₁⟩, e⟩; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

@[simp] private theorem cubeChart_zero : cubeChart 0 = 0 := by
  funext i
  fin_cases i <;> rfl

private def pairing (x a : Quad) : Bit := x.1 * a.1 + x.2 * a.2

/-- Multiplication in the basis `1, t` with `t² = 1 + t` over the binary field. -/
private def quadMul (a b : Quad) : Quad :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)

/-- The coefficient vector in `b` of the linear form `pairing z (quadMul a b)`. -/
private def adjoint (z a : Quad) : Quad :=
  (z.1 * a.1 + z.2 * a.2, z.2 * a.1 + (z.1 + z.2) * a.2)

private theorem pairing_mul (z a b : Quad) :
    pairing z (quadMul a b) = pairing (adjoint z a) b := by
  simp only [pairing, quadMul, adjoint]
  ring

private theorem pairing_add_left (x y a : Quad) :
    pairing (x + y) a = pairing x a + pairing y a := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

private theorem bit_add_self (b : Bit) : b + b = 0 := by
  fin_cases b <;> decide

private theorem quad_add_eq_zero (x y : Quad) : x + y = 0 ↔ x = y := by
  have hy : y + y = 0 := Prod.ext (bit_add_self _) (bit_add_self _)
  constructor
  · intro h
    calc
      x = (x + y) + y := by rw [add_assoc, hy, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact hy

@[simp] private theorem adjoint_zero (a : Quad) : adjoint 0 a = 0 := by
  simp [adjoint]

/-- The adjugate of the two-by-two matrix defining `adjoint z` in characteristic two. -/
private def adjugate (z y : Quad) : Quad :=
  ((z.1 + z.2) * y.1 + z.2 * y.2, z.2 * y.1 + z.1 * y.2)

private def determinant (z : Quad) : Bit := z.1 * (z.1 + z.2) + z.2 * z.2

private theorem determinant_eq_one {z : Quad} (hz : z ≠ 0) : determinant z = 1 := by
  obtain ⟨z₀, z₁⟩ := z
  fin_cases z₀ <;> fin_cases z₁ <;> first | exact (hz rfl).elim | decide

private theorem adjugate_adjoint (z a : Quad) :
    adjugate z (adjoint z a) = (determinant z * a.1, determinant z * a.2) := by
  have h (x y : Bit) : x + y + y = x := by rw [add_assoc, bit_add_self, add_zero]
  apply Prod.ext
  · change (z.1 + z.2) * (z.1 * a.1 + z.2 * a.2) +
        z.2 * (z.2 * a.1 + (z.1 + z.2) * a.2) = determinant z * a.1
    calc
      _ = determinant z * a.1 + ((z.1 + z.2) * z.2 * a.2) +
          ((z.1 + z.2) * z.2 * a.2) := by unfold determinant; ring
      _ = _ := h _ _
  · change z.2 * (z.1 * a.1 + z.2 * a.2) +
        z.1 * (z.2 * a.1 + (z.1 + z.2) * a.2) = determinant z * a.2
    calc
      _ = determinant z * a.2 + (z.1 * z.2 * a.1) + (z.1 * z.2 * a.1) := by
        unfold determinant
        ring
      _ = _ := h _ _

private theorem adjoint_bijective {z : Quad} (hz : z ≠ 0) :
    Function.Bijective (adjoint z) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, rfl⟩
  intro a b hab
  simpa only [adjugate_adjoint, determinant_eq_one hz, one_mul] using
    congrArg (adjugate z) hab

private def sign (b : Bit) : K := (-1 : K) ^ b.val

@[simp] private theorem sign_zero : sign 0 = 1 := rfl

private theorem sign_ne_zero (b : Bit) : sign b ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem sign_eq_one (b : Bit) : sign b = 1 ↔ b = 0 := by
  fin_cases b
  · change sign 0 = 1 ↔ (0 : Bit) = 0
    simp
  · change sign 1 = 1 ↔ (1 : Bit) = 0
    have h : sign 1 ≠ 1 := by decide
    simp [h]

private theorem dot_chart (a b c x y z : Quad) (e d : Bit) :
    dot (cubeChart (a, b, c, e)) (cubeChart (x, y, z, d)) =
      pairing x a + pairing y b + pairing z c + e * d := by
  unfold dot
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change a.1 * x.1 + (a.2 * x.2 + (b.1 * y.1 + (b.2 * y.2 +
    (c.1 * z.1 + (c.2 * z.2 + e * d))))) = _
  unfold pairing
  ring

private def pairCharacter (x : Quad) : AddChar Quad K where
  toFun a := sign (pairing x a)
  map_zero_eq_one' := by simp [pairing]
  map_add_eq_mul' a b := by
    have h : pairing x (a + b) = pairing x a + pairing x b := by
      simp only [pairing, Prod.fst_add, Prod.snd_add]
      ring
    exact (congrArg sign h).trans (sign_add _ _)

private theorem pairCharacter_eq_zero (x : Quad) : pairCharacter x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv (a : Quad) : sign (pairing x a) = 1 := by
      change pairCharacter x a = 1
      rw [h]
      simp
    exact Prod.ext (by simpa [pairing] using (sign_eq_one _).1 (hv (1, 0)))
      (by simpa [pairing] using (sign_eq_one _).1 (hv (0, 1)))
  · rintro rfl
    ext a
    change sign (pairing 0 a) = 1
    simp [pairing]

private theorem card_quad : Fintype.card Quad = 4 := by
  simp [Quad, Bit, Fintype.card_prod]

/-- A trivial character sums to four, which equals one in the coefficient field. -/
private theorem sum_pairing (x : Quad) :
    ∑ a : Quad, sign (pairing x a) = if x = 0 then 1 else 0 := by
  classical
  change ∑ a, pairCharacter x a = _
  simp only [AddChar.sum_eq_ite, pairCharacter_eq_zero, card_quad,
    show ((4 : ℕ) : K) = 1 by decide]

private def graph : Quad × Quad ↪ V where
  toFun p := cubeChart (p.1, p.2, quadMul p.1 p.2, 0)
  inj' := by
    intro p q h
    have h' := cubeChart.injective h
    exact Prod.ext (congrArg (fun v : Coordinates => v.1) h')
      (congrArg (fun v : Coordinates => v.2.1) h')

private def coset : Quad ↪ V where
  toFun c := cubeChart (0, 0, c, 1)
  inj' := by
    intro c c' h
    exact congrArg (fun v : Coordinates => v.2.2.1) (cubeChart.injective h)

private def graphSet : Finset V := univ.map graph

private def cosetSet : Finset V := univ.map coset

private theorem witness_disjoint : Disjoint cosetSet graphSet := by
  refine Finset.disjoint_left.mpr ?_
  intro u hp hn
  obtain ⟨c, _, hc⟩ := mem_map.mp hp
  obtain ⟨p, _, hp⟩ := mem_map.mp hn
  have h := congrArg (fun v : Coordinates => v.2.2.2) (cubeChart.injective (hc.trans hp.symm))
  exact (by decide : (1 : Bit) ≠ 0) h

private def witnessCoefficients (u : V) : K :=
  (if u ∈ cosetSet then 1 else 0) - (if u ∈ graphSet then 1 else 0)

private def witness : V → K := synthesis witnessCoefficients

private theorem support_witness_card : (support witnessCoefficients).card = 20 := by
  have hs : support witnessCoefficients = cosetSet ∪ graphSet := by
    ext u
    rw [mem_support, mem_union, witnessCoefficients]
    by_cases hp : u ∈ cosetSet <;> by_cases hn : u ∈ graphSet
    · exact (Finset.disjoint_left.mp witness_disjoint hp hn).elim
    · simp [hp, hn]
    · simp [hp, hn]
    · simp [hp, hn]
  rw [hs, card_union_of_disjoint witness_disjoint]
  simp [cosetSet, graphSet, Fintype.card_prod]

private theorem witness_sum (v : V) :
    witness v = (∑ c : Quad, chi (coset c) v) - ∑ p : Quad × Quad, chi (graph p) v := by
  unfold witness synthesis witnessCoefficients
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  rw [filter_mem_eq_of_subset (subset_univ cosetSet),
    filter_mem_eq_of_subset (subset_univ graphSet)]
  simp only [cosetSet, graphSet, sum_map]

private theorem coset_sum (x y z : Quad) (d : Bit) :
    (∑ c : Quad, chi (coset c) (cubeChart (x, y, z, d))) =
      if z = 0 then sign d else 0 := by
  have h (c : Quad) :
      chi (coset c) (cubeChart (x, y, z, d)) = sign d * sign (pairing z c) := by
    change sign (dot (cubeChart (0, 0, c, 1)) (cubeChart (x, y, z, d))) = _
    rw [dot_chart]
    simp [pairing, sign, sign_add, mul_comm]
  simp_rw [h]
  rw [← mul_sum, sum_pairing]
  split_ifs <;> simp

/-- The inner sum over the second graph coordinate enforces the adjoint equation. -/
private theorem graph_sum (x y z : Quad) (d : Bit) :
    (∑ p : Quad × Quad, chi (graph p) (cubeChart (x, y, z, d))) =
      ∑ a : Quad, if adjoint z a = y then sign (pairing x a) else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have h (b : Quad) :
      chi (graph (a, b)) (cubeChart (x, y, z, d)) =
        sign (pairing x a) * sign (pairing (y + adjoint z a) b) := by
    change sign (dot (cubeChart (a, b, quadMul a b, 0)) (cubeChart (x, y, z, d))) = _
    rw [dot_chart, zero_mul, add_zero, pairing_mul, pairing_add_left, add_assoc]
    exact sign_add _ _
  simp_rw [h]
  rw [← mul_sum, sum_pairing]
  have he : y + adjoint z a = 0 ↔ adjoint z a = y :=
    (quad_add_eq_zero _ _).trans eq_comm
  simp only [he, mul_ite, mul_one, mul_zero]

private theorem witness_unique_zero : UniqueZero witness := by
  classical
  intro v
  obtain ⟨⟨x, y, z, d⟩, rfl⟩ := cubeChart.surjective v
  rw [witness_sum, coset_sum, graph_sum, ← cubeChart_zero, cubeChart.injective.eq_iff]
  by_cases hz : z = 0
  · -- At zero third coordinate the graph contributes only when both other pairs vanish.
    subst z
    by_cases hy : y = 0
    · subst y
      simp only [ite_true, adjoint_zero, sum_pairing]
      by_cases hx : x = 0
      · subst x
        simp [sub_eq_zero, sign_eq_one]
      · simp [hx, sign_ne_zero]
    · have hy' : (0 : Quad) ≠ y := Ne.symm hy
      simp [hy, hy', sign_ne_zero]
  · -- Invertibility leaves one graph term, and the coset sum vanishes.
    obtain ⟨a₀, ha₀⟩ := (adjoint_bijective hz).2 y
    have h (a : Quad) : adjoint z a = y ↔ a = a₀ := by
      rw [← ha₀]
      exact (adjoint_bijective hz).1.eq_iff
    simp_rw [h]
    simp [hz, sign_ne_zero]

private theorem witness_sparsity : sparsity witness = 20 := by
  unfold sparsity witness
  rw [fourier_synthesis]
  exact support_witness_card

end SymbolicWitness

/-- The minimum includes frequency zero and ranges over all functions on the full cube. -/
theorem nu_seven :
    IsLeast {n : ℕ | ∃ f : (Fin 7 → ZMod 2) → ZMod 3, UniqueZero f ∧ sparsity f = n} 20 := by
  refine ⟨⟨witness, witness_unique_zero, witness_sparsity⟩, ?_⟩
  rintro n ⟨f, hf, rfl⟩
  exact sparsity_lower_bound f hf

end LiuSeven

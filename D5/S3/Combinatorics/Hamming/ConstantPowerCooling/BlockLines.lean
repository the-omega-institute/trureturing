/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Affine block intersections count labeled lines with multiplicity. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts

/-! Exterior incidence from Research 23, comment 7914807111. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

abbrev Offsets := Fin 7 → Fin 7 → Finset (Fin 7)

def outputs (u : Fin 7) (B : Finset (Fin 7)) := B.image fun i => u + i

def overlap (S : Slopes) (B : Offsets) (x y r t : Fin 7) : ℕ :=
  ∑ a, (outputs (S x a * r) (B x a) ∩ outputs (S y a * t) (B y a)).card

def model (S : Slopes) (B : Offsets) : Prop :=
  (∀ x a, S x a ≠ 0) ∧ ∀ x a, (B x a).card = weight x a

private theorem count_matches (u v : Fin 7) (A B : Finset (Fin 7)) :
    (∑ p ∈ A ×ˢ B, if u + p.1 = v + p.2 then 1 else (0 : ℕ)) =
      (outputs u A ∩ outputs v B).card := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_bij (fun p _ => u + p.1)
  · intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,a,rfl⟩,mem_image.mpr ⟨_,b,e.symm⟩⟩
  · intro p hp q hq e
    exact Prod.ext (add_left_cancel e) (add_left_cancel
      (((mem_filter.mp hp).2.symm.trans e).trans (mem_filter.mp hq).2))
  · intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    obtain ⟨i,hi,ei⟩ := mem_image.mp a
    obtain ⟨j,hj,ej⟩ := mem_image.mp b
    exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ei.trans ej.symm⟩,ei⟩

private theorem line (u v r t i j : Fin 7) (nv : v ≠ 0) :
    ratio u v * r + ratio (i - j) v = t ↔ u * r + i = v * t + j := by
  have dist : ∀ a b c d : Fin 7, ratio a b * c + ratio d b = ratio (a * c + d) b := by
    decide +kernel
  have inv : ∀ a b c : Fin 7, b ≠ 0 → (ratio a b = c ↔ a = b * c) := by decide +kernel
  rw [dist,inv _ _ _ nv,← add_sub_assoc,sub_eq_iff_eq_add]

def labeled (S : Slopes) (B : Offsets) (x y : Fin 7) : Prop :=
  ∃ s b : Labels,
    (∀ r t, (∑ i, if s i * r + b i = t then 1 else (0 : ℕ)) = overlap S B x y r t) ∧
    ∀ m, mass s m = ∑ a : Fin 7,
      if ratio (S x a) (S y a) = m then weight x a * weight y a else 0

private theorem construct (S : Slopes) (B : Offsets) (h : model S B)
    (x y : Fin 7) (ne : x ≠ y) : labeled S B x y := by
  let P := fun a => B x a ×ˢ B y a
  let L := univ.sigma P
  have size (a) : (P a).card = weight x a * weight y a := by
    unfold P
    rw [card_product,h.2,h.2]
  have n : L.card = 14 := by
    unfold L
    rw [card_sigma]
    simp_rw [size]
    exact (by decide +kernel : ∀ i j : Fin 7, i ≠ j →
      (∑ a, weight i a * weight j a) = 14) x y ne
  let e : Fin 14 ≃ ↥L := (Fintype.equivFinOfCardEq (α := ↥L) (by rw [Fintype.card_coe,n])).symm
  have reindex (f : (Σ _ : Fin 7, Fin 7 × Fin 7) → ℕ) :
      (∑ i : Fin 14, f (e i).val) = ∑ a, ∑ p ∈ P a, f ⟨a,p⟩ := by
    rw [Equiv.sum_comp e (fun z => f z.val)]
    change (∑ i ∈ L.attach, f i.val) = _
    rw [Finset.sum_attach L f]
    exact sum_sigma _ _ _
  let slope := fun a => ratio (S x a) (S y a)
  let intercept := fun (a : Fin 7) (p : Fin 7 × Fin 7) => ratio (p.1 - p.2) (S y a)
  refine ⟨fun i => slope (e i).val.1,fun i => intercept (e i).val.1 (e i).val.2,?_,?_⟩
  · intro r t
    rw [reindex (fun z => if slope z.1 * r + intercept z.1 z.2 = t then 1 else 0)]
    apply sum_congr rfl
    intro a _
    refine Eq.trans ?_ (count_matches (S x a * r) (S y a * t) (B x a) (B y a))
    apply sum_congr rfl
    intro p _
    exact if_congr (line _ _ _ _ _ _ (h.1 y a)) rfl rfl
  · intro m
    unfold mass
    rw [reindex (fun z => if slope z.1 = m then 1 else 0)]
    apply sum_congr rfl
    intro a _
    by_cases q : slope a = m <;> simp [q,size,← show slope a = ratio (S x a) (S y a) from rfl]

theorem block_lines (x y : Fin 7) (ne : x ≠ y) :
    (∑ a, weight x a * weight y a) = 14 ∧
    ∀ S B, model S B → labeled S B x y ∧
      ((∀ i j, i ≠ j → ∀ r t, overlap S B i j r t = 2) → covers S ∧ signedProducts S) := by
  refine ⟨?_,?_⟩
  · exact (by decide +kernel : ∀ i j : Fin 7, i ≠ j →
      (∑ a, weight i a * weight j a) = 14) x y ne
  intro S B h
  refine ⟨construct S B h x y ne,?_⟩
  intro two
  have c : covers S := by
    refine ⟨h.1,?_⟩
    intro i j ij
    obtain ⟨s,b,e,m⟩ := construct S B h i j ij
    exact ⟨s,b,fun r t => (e r t).trans (two i j ij r t),m⟩
  exact ⟨c,(signed_products S x _ c rfl).2⟩

end AffineCover
end CPECCBridge.Biplane

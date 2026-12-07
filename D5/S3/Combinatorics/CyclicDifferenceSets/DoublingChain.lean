/- GID: D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CyclicDifferenceSets/DoublingChain
   mirror-E: none(waiver:symbolic-cyclic-difference-proof)
   anchors: []
   utility: none
   digest: Parity and collision counts give the doubling translate and the four-mark obstruction. -/

import D5.S3.ArithUnits.CyclicPlaneTwelveMultiplierObstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# Doubling in a perfect difference set

The first two moments and parity of the counts of `2x - y` give the
even-order multiplier and the odd-order obstruction.
-/

open scoped BigOperators

namespace D5.S3.Combinatorics.CyclicDifferenceSets

/-- Each nonzero residue occurs exactly once as an ordered difference. -/
def Perfect {G : Type*} [AddGroup G] (D : Finset G) : Prop :=
  ∀ z ≠ 0, ∃! ab : G × G, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z

section Counts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {D : Finset G}

omit [Fintype G] [DecidableEq G] in
private theorem difference_unique (hD : Perfect D)
    {a b c d : G} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hne : a ≠ b) (h : a - b = c - d) : a = c ∧ b = d := by
  obtain ⟨w, hw, hu⟩ := hD (a - b) (sub_ne_zero.mpr hne)
  have he : (a, b) = (c, d) :=
    (hu (a, b) ⟨ha, hb, rfl⟩).trans (hu (c, d) ⟨hc, hd, h.symm⟩).symm
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- First coordinates of the representations of `z = 2 • x - y`. -/
def fiber (D : Finset G) (z : G) : Finset G :=
  D.filter (fun x => (2 : ℕ) • x - z ∈ D)

omit [Fintype G] in
private theorem mem_fiber {z x : G} :
    x ∈ fiber D z ↔ x ∈ D ∧ (2 : ℕ) • x - z ∈ D :=
  Finset.mem_filter

omit [Fintype G] in
private theorem fiber_at_member (hD : Perfect D) {z : G} (hz : z ∈ D) :
    fiber D z = {z} := by
  ext x
  rw [mem_fiber, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hne
    have h : x - z = ((2 : ℕ) • x - z) - x := by abel
    exact hne (difference_unique hD hx hz hy hx hne h).2.symm
  · rintro rfl
    exact ⟨hz, by simpa [two_nsmul] using hz⟩

private theorem card_offDiag (hD : Perfect D) :
    D.offDiag.card = Fintype.card G - 1 := by
  have h : D.offDiag.card = ((Finset.univ : Finset G).erase 0).card := by
    apply Finset.card_bij (fun ab _ => ab.1 - ab.2)
    · intro ab hab
      exact Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hab).2.2, Finset.mem_univ _⟩
    · intro ab hab cd hcd he
      obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hab
      obtain ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp hcd
      obtain ⟨h₁, h₂⟩ := difference_unique hD ha hb hc hd hn he
      exact Prod.ext h₁ h₂
    · intro z hz
      obtain ⟨ab, ⟨ha, hb, he⟩, _⟩ := hD z (Finset.mem_erase.mp hz).1
      exact ⟨ab, Finset.mem_offDiag.mpr ⟨ha, hb, sub_ne_zero.mp
        (he ▸ (Finset.mem_erase.mp hz).1)⟩, he⟩
  simpa using h

theorem card_of_order (hD : Perfect D) {q : ℕ} (hq : 1 ≤ q)
    (hG : Fintype.card G = q * q + q + 1) : D.card = q + 1 := by
  have hn := card_offDiag hD
  rw [Finset.offDiag_card, hG] at hn
  have hk : 1 ≤ D.card := by
    by_contra! hk
    have : D.card = 0 := by omega
    simp only [this, Nat.zero_mul, Nat.sub_zero, Nat.add_sub_cancel] at hn
    have hpos : 0 < q * q + q := Nat.add_pos_right _ (by omega)
    omega
  have he : D.card * (D.card - 1) = (q + 1) * q := by
    rw [Nat.add_sub_cancel] at hn
    rw [Nat.mul_sub_one, hn]
    ring
  rcases lt_trichotomy D.card (q + 1) with hl | heq | hg
  · have hlt := Nat.mul_lt_mul_of_lt_of_le hl (show D.card - 1 ≤ q by omega)
    have hlt' : D.card * (D.card - 1) < (q + 1) * q :=
      calc
        D.card * (D.card - 1) ≤ D.card * q := Nat.mul_le_mul_left _ (by omega)
        _ < (q + 1) * q := Nat.mul_lt_mul_of_pos_right hl (by omega)
    omega
  · exact heq
  · have hgt : (q + 1) * q < D.card * (D.card - 1) :=
      calc
        (q + 1) * q < D.card * q := Nat.mul_lt_mul_of_pos_right hg (by omega)
        _ ≤ D.card * (D.card - 1) := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem sum_fiber_card (D : Finset G) :
    ∑ z : G, (fiber D z).card = D.card * D.card := by
  let g : G × G → G := fun ab => (2 : ℕ) • ab.1 - ab.2
  have hf (z : G) :
      ({ab ∈ D ×ˢ D | g ab = z} : Finset (G × G)).card = (fiber D z).card := by
    apply Finset.card_bij (fun ab _ => ab.1)
    · intro ab hab
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
      change (2 : ℕ) • ab.1 - ab.2 = z at he
      have hy : (2 : ℕ) • ab.1 - z = ab.2 := by rw [← he]; abel
      exact mem_fiber.mpr ⟨ha, hy ▸ hb⟩
    · intro ab hab cd hcd he
      have h₁ := (Finset.mem_filter.mp hab).2
      have h₂ := (Finset.mem_filter.mp hcd).2
      change (2 : ℕ) • ab.1 - ab.2 = z at h₁
      change (2 : ℕ) • cd.1 - cd.2 = z at h₂
      exact Prod.ext he (by rw [he] at h₁; exact sub_right_injective (h₁.trans h₂.symm))
    · intro x hx
      obtain ⟨hm, hn⟩ := mem_fiber.mp hx
      exact ⟨(x, (2 : ℕ) • x - z),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hn⟩, by dsimp [g]; abel⟩, rfl⟩
  simpa only [hf, Finset.mem_univ, Finset.filter_true, Finset.card_product] using
    Finset.sum_card_fiberwise_eq_card_filter (D ×ˢ D) Finset.univ g

private theorem sum_fiber_offDiag_card (hD : Perfect D)
    (hdbl : Function.Injective (fun x : G => (2 : ℕ) • x)) :
    ∑ z : G, ((fiber D z).offDiag).card = D.offDiag.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun t _ => t.2)
  · intro t ht
    obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp ht).2
    exact Finset.mem_offDiag.mpr ⟨(mem_fiber.mp ha).1, (mem_fiber.mp hb).1, hn⟩
  · rintro ⟨z, a, b⟩ ht ⟨w, c, d⟩ hu he
    change (a, b) = (c, d) at he
    cases he
    obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp ht).2
    obtain ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
    have heq : (2 : ℕ) • a - z - ((2 : ℕ) • b - z) =
        (2 : ℕ) • a - w - ((2 : ℕ) • b - w) := by abel
    have hne : (2 : ℕ) • a - z ≠ (2 : ℕ) • b - z :=
      fun he => hn (hdbl (sub_left_injective he))
    have h := (difference_unique hD (mem_fiber.mp ha).2 (mem_fiber.mp hb).2
      (mem_fiber.mp hc).2 (mem_fiber.mp hd).2 hne heq).1
    exact congrArg (fun u => (⟨u, (a, b)⟩ : Σ _ : G, G × G)) (sub_right_injective h)
  · intro ab hab
    obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hab
    have hne : (2 : ℕ) • ab.1 - (2 : ℕ) • ab.2 ≠ 0 := by
      simpa [sub_eq_zero] using fun h => hn (hdbl h)
    obtain ⟨cd, ⟨hc, hd, he⟩, _⟩ := hD _ hne
    let z := (2 : ℕ) • ab.1 - cd.1
    have h₁ : (2 : ℕ) • ab.1 - z = cd.1 := by dsimp [z]; abel
    have h₂ : (2 : ℕ) • ab.2 - z = cd.2 := by
      dsimp [z]
      calc
        _ = cd.1 - ((2 : ℕ) • ab.1 - (2 : ℕ) • ab.2) := by abel
        _ = cd.2 := by rw [← he]; abel
    refine ⟨⟨z, ab⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Finset.mem_offDiag.mpr ⟨mem_fiber.mpr ⟨ha, h₁ ▸ hc⟩,
      mem_fiber.mpr ⟨hb, h₂ ▸ hd⟩, hn⟩

omit [Fintype G] in
/-- The fixed points of the difference-representation involution are the fiber. -/
private theorem card_fiber_mod_two (hD : Perfect D) {z : G} (hz : z ∉ D) :
    (fiber D z).card % 2 = D.card % 2 := by
  classical
  have hnonzero (x : D) : z - x.val ≠ 0 :=
    sub_ne_zero.mpr (fun h => hz (h ▸ x.property))
  let choosePair (x : D) := (hD (z - x.val) (hnonzero x)).exists.choose
  have hpair (x : D) : (choosePair x).1 ∈ D ∧ (choosePair x).2 ∈ D ∧
      (choosePair x).1 - (choosePair x).2 = z - x.val :=
    (hD _ (hnonzero x)).exists.choose_spec
  let f : Function.End D := fun x => ⟨(choosePair x).1, (hpair x).1⟩
  have hne (x : D) : (choosePair x).1 ≠ (choosePair x).2 := by
    rw [← sub_ne_zero, (hpair x).2.2, sub_ne_zero]
    exact fun h => hz (h ▸ x.property)
  have hinv (x : D) : f (f x) = x := by
    have he : x.val - (choosePair x).2 = z - (f x).val := by
      change x.val - (choosePair x).2 = z - (choosePair x).1
      rw [← sub_add_cancel z x.val, ← (hpair x).2.2]
      abel
    exact Subtype.ext (difference_unique hD (hpair (f x)).1 (hpair (f x)).2.1
      x.property (hpair x).2.1 (hne (f x)) ((hpair (f x)).2.2.trans he.symm)).1
  have hiff (x : D) : x.val ∈ fiber D z ↔ f x = x := by
    rw [mem_fiber]
    constructor
    · rintro ⟨_, hm⟩
      have he : x.val - ((2 : ℕ) • x.val - z) = z - x.val := by abel
      exact Subtype.ext (difference_unique hD (hpair x).1 (hpair x).2.1
        x.property hm (hne x) ((hpair x).2.2.trans he.symm)).1
    · intro hf
      have he : (choosePair x).1 = x.val := congrArg Subtype.val hf
      have hsub := (hpair x).2.2
      rw [he] at hsub
      have heq : (choosePair x).2 = (2 : ℕ) • x.val - z := by
        rw [← sub_add_cancel z x.val, ← hsub]
        abel
      exact ⟨x.property, heq ▸ (hpair x).2.1⟩
  let e : Function.fixedPoints f ≃ (fiber D z : Finset G) :=
    { toFun := fun x => ⟨x.val.val, (hiff x.val).mpr x.property⟩
      invFun := fun x =>
        let y : D := ⟨x.val, (mem_fiber.mp x.property).1⟩
        ⟨y, (hiff y).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    funext x
    exact hinv x
  have h := Equiv.Perm.card_fixedPoints_modEq hpow
  rw [Fintype.card_congr e, Fintype.card_coe, Fintype.card_coe] at h
  exact h.symm

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem offDiag_card_eq_mul (s : Finset G) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- In the odd-order case every residue has at most two representations. -/
private theorem card_fiber_le_two (hD : Perfect D) (hcard : D.card % 2 = 0)
    (hdbl : Function.Injective (fun x : G => (2 : ℕ) • x)) (z : G) :
    (fiber D z).card ≤ 2 := by
  classical
  let c : G → ℕ := fun w => (fiber D w).card
  let member : G → ℕ := fun w => if w ∈ D then 1 else 0
  have hmem (w : G) (hw : w ∈ D) : c w = 1 := by
    simp [c, fiber_at_member hD hw]
  have heven (w : G) (hw : w ∉ D) : c w % 2 = 0 :=
    (card_fiber_mod_two hD hw).trans hcard
  have hbase (w : G) : member w ≤ c w := by
    by_cases hw : w ∈ D
    · simp [member, hw, hmem w hw]
    · simp [member, hw]
  have hmember : ∑ w : G, member w = D.card := by
    simp [member]
  have hsum : ∑ w : G, (c w - member w) = D.offDiag.card := by
    have hadd : ∑ w : G, (c w - member w) + ∑ w : G, member w = ∑ w : G, c w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => Nat.sub_add_cancel (hbase w))
    rw [hmember, sum_fiber_card D] at hadd
    rw [Finset.offDiag_card]
    omega
  have hcmp (w : G) : c w - member w ≤ c w * (c w - 1) := by
    by_cases hw : w ∈ D
    · simp [member, hw, hmem w hw]
    · rw [show member w = 0 by simp [member, hw], Nat.sub_zero]
      by_cases hcz : c w = 0
      · simp [hcz]
      · calc
          c w = c w * 1 := by simp
          _ ≤ c w * (c w - 1) := Nat.mul_le_mul_left _ (by have := heven w hw; omega)
  have hmoment : ∑ w : G, c w * (c w - 1) = D.offDiag.card := by
    simpa only [c, offDiag_card_eq_mul] using sum_fiber_offDiag_card hD hdbl
  have heq := (Finset.sum_eq_sum_iff_of_le (fun w _ => hcmp w)).mp
    (hsum.trans hmoment.symm) z (Finset.mem_univ _)
  by_cases hz : z ∈ D
  · simp [fiber_at_member hD hz]
  · change c z ≤ 2
    rw [show member z = 0 by simp [member, hz], Nat.sub_zero] at heq
    by_contra! h
    have hlt : c z * 1 < c z * (c z - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [Nat.mul_one, ← heq] at hlt
    omega

private theorem even_fiber_population (hD : Perfect D) (hcard : D.card % 2 = 1)
    (hk : 1 < D.card)
    (hdbl : Function.Injective (fun x : G => (2 : ℕ) • x)) :
    (∀ z : G, (fiber D z).card = 1 ∨ (fiber D z).card = D.card) ∧
      ∃! s : G, (fiber D s).card = D.card := by
  classical
  let c : G → ℕ := fun z => (fiber D z).card
  let k := D.card
  have hpos (z : G) : 1 ≤ c z := by
    by_cases hz : z ∈ D
    · simp [c, fiber_at_member hD hz]
    · have := (card_fiber_mod_two hD hz).trans hcard
      change c z % 2 = 1 at this
      omega
  have hbound (z : G) : c z ≤ k := Finset.card_filter_le _ _
  have hoff := card_offDiag hD
  rw [Finset.offDiag_card] at hoff
  change k * k - k = Fintype.card G - 1 at hoff
  have hcardG : 1 ≤ Fintype.card G := Fintype.card_pos
  have hsum : ∑ z : G, (c z - 1) = k - 1 := by
    have hadd : ∑ z : G, (c z - 1) + ∑ _z : G, 1 = ∑ z : G, c z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z _ => Nat.sub_add_cancel (hpos z))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one,
      c, sum_fiber_card D] at hadd
    change (∑ z : G, (c z - 1)) + Fintype.card G = k * k at hadd
    have hmul : k ≤ k * k := by
      simpa using (Nat.mul_le_mul_left k (show 1 ≤ k by exact Nat.le_of_lt hk))
    have hv : Fintype.card G = k * k - k + 1 := by omega
    rw [hv] at hadd
    omega
  have hmoment : ∑ z : G, c z * (c z - 1) = k * (k - 1) := by
    simpa only [c, offDiag_card_eq_mul] using sum_fiber_offDiag_card hD hdbl
  have hcmp (z : G) : c z * (c z - 1) ≤ k * (c z - 1) :=
    Nat.mul_le_mul_right _ (hbound z)
  have heqsum : ∑ z : G, c z * (c z - 1) = ∑ z : G, k * (c z - 1) := by
    rw [← Finset.mul_sum, hsum, hmoment]
  have cases_card (z : G) : c z = 1 ∨ c z = k := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun w _ => hcmp w)).mp
      heqsum z (Finset.mem_univ _)
    by_cases hcz : c z = 1
    · exact Or.inl hcz
    · exact Or.inr (Nat.eq_of_mul_eq_mul_right (by have := hpos z; omega) h)
  refine ⟨cases_card, ?_⟩
  let full := (Finset.univ : Finset G).filter (fun z => c z = k)
  have hfull : ∑ z : G, (c z - 1) = full.card * (k - 1) := by
    calc
      _ = ∑ z ∈ full, (k - 1) := by
        dsimp [full]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        rcases cases_card z with h | h
        · have hk' : 1 ≠ k := by omega
          simp [h, hk']
        · simp [h]
      _ = _ := by simp [smul_eq_mul]
  rw [hsum] at hfull
  have hc : full.card = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k - 1 by omega)
    simpa using hfull.symm
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc
  have hiff (z : G) : c z = k ↔ z = s := by
    have hz : z ∈ full ↔ c z = k := by simp [full]
    rw [← hz, hs, Finset.mem_singleton]
  exact ⟨s, (hiff s).mpr rfl, fun z hz => (hiff z).mp hz⟩

/-- For an odd-sized perfect difference set of size at least two, there is
a unique shift `s` such that doubling sends `D` onto `D + s`. -/
private theorem existsUnique_double_shift (hD : Perfect D) (hcard : D.card % 2 = 1)
    (hk : 1 < D.card)
    (hdbl : Function.Injective (fun x : G => (2 : ℕ) • x)) :
    ∃! s : G, D.image (fun x => (2 : ℕ) • x - s) = D := by
  obtain ⟨_, s, hs, hu⟩ := even_fiber_population hD hcard hk hdbl
  have hiff (z : G) :
      (fiber D z).card = D.card ↔ D.image (fun x => (2 : ℕ) • x - z) = D := by
    rw [fiber, Finset.card_filter_eq_iff]
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact h x hx
      · rw [Finset.card_image_of_injective _ (fun x y he => hdbl (sub_left_injective he))]
    · intro h x hx
      rw [← h]
      exact Finset.mem_image_of_mem _ hx
  exact ⟨s, (hiff s).mp hs, fun z hz => hu z ((hiff z).mpr hz)⟩

end Counts

section Cyclic

/-- The number of elements in the cyclic group of a projective plane of order `q`. -/
def modulus (q : ℕ) : ℕ := q * q + q + 1

instance (q : ℕ) : NeZero (modulus q) := ⟨by unfold modulus; omega⟩

/-- The cyclic residues used for a perfect difference set of order `q`. -/
abbrev Residue (q : ℕ) := ZMod (modulus q)

private theorem card_cyclic {q : ℕ} (hq : 2 ≤ q) {D : Finset (Residue q)}
    (hD : Perfect D) : D.card = q + 1 :=
  card_of_order hD (by omega) (ZMod.card _)

private theorem double_injective (q : ℕ) :
    Function.Injective (fun x : Residue q => (2 : ℕ) • x) := by
  have hodd : Odd (modulus q) := by
    rw [Nat.odd_iff]
    unfold modulus
    rw [Nat.add_mod, Nat.add_mod (q * q) q, Nat.mul_mod]
    have h : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  have hu : IsUnit (2 : Residue q) := (ZMod.isUnit_iff_coprime 2 _).mpr hodd.coprime_two_left
  intro x y he
  simpa only [two_nsmul, two_mul] using
    hu.mul_right_inj.mp (show (2 : Residue q) * x = 2 * y by
      simpa only [two_nsmul, two_mul] using he)

theorem existsUnique_double_shift_cyclic {q : ℕ} (hq : 2 ≤ q) (he : Even q)
    {D : Finset (Residue q)} (hD : Perfect D) :
    ∃! s : Residue q, D.image (fun x => 2 * x - s) = D := by
  have hc := card_cyclic hq hD
  have hodd : D.card % 2 = 1 := by
    obtain ⟨j, hj⟩ := he
    omega
  simpa only [two_nsmul, two_mul] using
    existsUnique_double_shift hD hodd (by omega) (double_injective q)

/-- The four marks must be distinct as residues. -/
def FourMarks {q : ℕ} (D : Finset (Residue q)) : Prop :=
  ({1, 2, 4, 8} : Finset (Residue q)).card = 4 ∧
    (1 : Residue q) ∈ D ∧ (2 : Residue q) ∈ D ∧
    (4 : Residue q) ∈ D ∧ (8 : Residue q) ∈ D

/-- Some affine map with unit multiplier sends a perfect difference set to one containing
the four marked residues. -/
def AffineContains {q : ℕ} (D : Finset (Residue q)) : Prop :=
  ∃ u : (Residue q)ˣ, ∃ t : Residue q, FourMarks (D.image fun x => (u : Residue q) * x + t)

private theorem fiber_zero_ge_three {q : ℕ} {D : Finset (Residue q)}
    (hm : FourMarks D) : 3 ≤ (fiber D 0).card := by
  obtain ⟨hc, h1, h2, h4, h8⟩ := hm
  have hsmall : ({1, 2, 4} : Finset (Residue q)).card = 3 := by
    have h := Finset.card_insert_le (s := ({1, 2, 4} : Finset (Residue q))) 8
    rw [show insert (8 : Residue q) {1, 2, 4} = ({1, 2, 4, 8} : Finset (Residue q)) by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto, hc] at h
    have hle : ({1, 2, 4} : Finset (Residue q)).card ≤ 3 := calc
      _ ≤ ({2, 4} : Finset (Residue q)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({4} : Finset (Residue q)).card + 1) + 1 :=
        Nat.succ_le_succ (Finset.card_insert_le _ _)
      _ = 3 := by simp
    omega
  rw [← hsmall]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_fiber.mpr ⟨h1, by simpa [two_nsmul] using h2⟩
  · exact mem_fiber.mpr ⟨h2, by simpa only [sub_zero, two_nsmul, show (2 + 2 : Residue q) = 4 by ring] using h4⟩
  · exact mem_fiber.mpr ⟨h4, by simpa only [sub_zero, two_nsmul, show (4 + 4 : Residue q) = 8 by ring] using h8⟩

private theorem double_closed_of_fourMarks {q : ℕ} (hq : 2 ≤ q) (he : Even q)
    {D : Finset (Residue q)} (hD : Perfect D) (hm : FourMarks D) :
    ∀ x ∈ D, 2 * x ∈ D := by
  have hc := card_cyclic hq hD
  have hodd : D.card % 2 = 1 := by obtain ⟨j, hj⟩ := he; omega
  have hlarge := fiber_zero_ge_three hm
  have hcases := (even_fiber_population hD hodd (by omega) (double_injective q)).1 0
  have hfull := hcases.resolve_left (by omega)
  intro x hx
  have hf := (Finset.card_filter_eq_iff.mp hfull) x hx
  simpa only [sub_zero, two_nsmul, two_mul] using hf

private theorem orbit_subset {R : Type*} [Monoid R] [DecidableEq R] {D : Finset R} (b : R)
    (hclosed : ∀ x ∈ D, b * x ∈ D) (hone : 1 ∈ D) (n : ℕ) :
    (Finset.range n).image (fun j => b ^ j) ⊆ D := by
  have hpow (j : ℕ) : b ^ j ∈ D := by
    induction j with
    | zero => simpa using hone
    | succ j ih => simpa only [pow_succ'] using hclosed _ ih
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact hpow j

/-- Direct obstruction for every odd order and for the even orders below eight. -/
private theorem necessary_of_fourMarks {q : ℕ} (hq : 2 ≤ q)
    {D : Finset (Residue q)} (hD : Perfect D) (hm : FourMarks D) :
    Even q ∧ 8 ≤ q := by
  have hc := card_cyclic hq hD
  have hqeven : Even q := by
    by_contra h
    have hDcard : D.card % 2 = 0 := by
      rw [Nat.even_iff] at h
      omega
    have htwo := card_fiber_le_two hD hDcard (double_injective q) 0
    have hlarge := fiber_zero_ge_three hm
    omega
  refine ⟨hqeven, ?_⟩
  by_contra! hlt
  have hcases : q = 2 ∨ q = 4 ∨ q = 6 := by
    rw [Nat.even_iff] at hqeven
    omega
  rcases hcases with rfl | rfl | rfl
  · exact ((by decide : ({1, 2, 4, 8} : Finset (Residue 2)).card ≠ 4) hm.1).elim
  · have hsub := orbit_subset 2 (double_closed_of_fourMarks hq hqeven hD hm) hm.2.1 6
    have hcard := Finset.card_le_card hsub
    have horbit : ((Finset.range 6).image fun j => (2 : Residue 4) ^ j).card = 6 := by
      decide
    rw [horbit] at hcard
    omega
  · have hsub := orbit_subset 2 (double_closed_of_fourMarks hq hqeven hD hm) hm.2.1 8
    have hcard := Finset.card_le_card hsub
    have horbit : ((Finset.range 8).image fun j => (2 : Residue 6) ^ j).card = 8 := by
      decide
    rw [horbit] at hcard
    omega


/-- Perfection is preserved by every affine map with unit multiplier. -/
theorem perfect_affine_image {q : ℕ} {D : Finset (Residue q)}
    (hD : Perfect D) (u : (Residue q)ˣ) (t : Residue q) :
    Perfect (D.image fun x => (u : Residue q) * x + t) := by
  intro z hz
  let g : Residue q → Residue q := fun x => (u : Residue q) * x + t
  have hne : (↑u⁻¹ : Residue q) * z ≠ 0 :=
    fun h => hz ((u⁻¹).isUnit.mul_right_inj.mp (by simpa only [mul_zero] using h))
  obtain ⟨ab, ⟨ha, hb, hab⟩, hu⟩ := hD _ hne
  have hdiff (x y : Residue q) : g x - g y = (u : Residue q) * (x - y) := by
    dsimp [g]
    ring
  refine ⟨(g ab.1, g ab.2), ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · rw [hdiff, hab, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨c, d⟩ ⟨hc, hd, he⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show c ∈ D.image g from hc)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (show d ∈ D.image g from hd)
    change g x - g y = z at he
    rw [hdiff] at he
    have hxy : x - y = (↑u⁻¹ : Residue q) * z := by
      rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
    exact congrArg (fun xy : Residue q × Residue q => (g xy.1, g xy.2))
      (hu (x, y) ⟨hx, hy, hxy⟩)

theorem necessary_of_affineContains {q : ℕ} (hq : 2 ≤ q)
    {D : Finset (Residue q)} (hD : Perfect D) (hm : AffineContains D) :
    Even q ∧ 8 ≤ q := by
  obtain ⟨u, t, h⟩ := hm
  exact necessary_of_fourMarks hq (perfect_affine_image hD u t) h

private theorem marks_distinct {q : ℕ} (hq : 8 ≤ q) :
    ({1, 2, 4, 8} : Finset (Residue q)).card = 4 := by
  have hm : 8 < modulus q := by unfold modulus; omega
  have hne (a b : ℕ) (ha : a ≤ 8) (hb : b ≤ 8) (h : a ≠ b) :
      (a : Residue q) ≠ b := by
    intro he
    apply h
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show a < modulus q by omega),
      Nat.mod_eq_of_lt (show b < modulus q by omega)] using hv
  have h12 : (1 : Residue q) ≠ 2 := hne 1 2 (by decide) (by decide) (by decide)
  have h14 : (1 : Residue q) ≠ 4 := hne 1 4 (by decide) (by decide) (by decide)
  have h18 : (1 : Residue q) ≠ 8 := hne 1 8 (by decide) (by decide) (by decide)
  have h24 : (2 : Residue q) ≠ 4 := hne 2 4 (by decide) (by decide) (by decide)
  have h28 : (2 : Residue q) ≠ 8 := hne 2 8 (by decide) (by decide) (by decide)
  have h48 : (4 : Residue q) ≠ 8 := hne 4 8 (by decide) (by decide) (by decide)
  simp [Finset.card_insert_of_notMem, h12, h14, h18, h24, h28, h48]

/-- If the doubling-invariant translate contains a unit, rescale its orbit. -/
theorem affineContains_of_unit_in_double_shift {q : ℕ} (hq : 8 ≤ q)
    {D : Finset (Residue q)} {s d : Residue q}
    (hs : D.image (fun x => 2 * x - s) = D)
    (hd : d + s ∈ D) (hu : IsUnit d) :
    AffineContains D := by
  obtain ⟨u, rfl⟩ := hu
  have hnext {x : Residue q} (hx : x + s ∈ D) : 2 * x + s ∈ D := by
    have h := Finset.mem_image_of_mem (fun y : Residue q => 2 * y - s) hx
    rw [hs] at h
    convert h using 1
    ring
  have h2 := hnext hd
  have h4 : 4 * (u : Residue q) + s ∈ D := by
    convert hnext h2 using 1
    ring
  have h8 : 8 * (u : Residue q) + s ∈ D := by
    convert hnext h4 using 1
    ring
  refine ⟨u⁻¹, -((↑u⁻¹ : Residue q) * s), marks_distinct hq, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Finset.mem_image.mpr
  · refine ⟨(u : Residue q) + s, hd, ?_⟩
    rw [mul_add, add_neg_cancel_right, Units.inv_mul]
  · refine ⟨2 * (u : Residue q) + s, h2, ?_⟩
    rw [mul_add, add_neg_cancel_right, mul_left_comm, Units.inv_mul, mul_one]
  · refine ⟨4 * (u : Residue q) + s, h4, ?_⟩
    rw [mul_add, add_neg_cancel_right, mul_left_comm, Units.inv_mul, mul_one]
  · refine ⟨8 * (u : Residue q) + s, h8, ?_⟩
    rw [mul_add, add_neg_cancel_right, mul_left_comm, Units.inv_mul, mul_one]

/-- Translating by the negative multiplier shift makes doubling preserve membership. -/
theorem double_closed_translate {q : ℕ} {D : Finset (Residue q)} {s : Residue q}
    (hs : D.image (fun x => 2 * x - s) = D) :
    ∀ x ∈ D.image (fun y => y - s), 2 * x ∈ D.image (fun y => y - s) := by
  have hrel : D.image (fun x => 2 * x) = D.image (fun x => x + s) := by
    calc
      _ = (D.image (fun x => 2 * x - s)).image (fun x => x + s) := by
        simp [Finset.image_image, Function.comp_def]
      _ = _ := by rw [hs]
  have himage (g : Residue q → Residue q) (A : Finset (Residue q)) :
      @Finset.image _ _ (Classical.decEq _) g A = A.image g := by
    ext z
    simp only [Finset.mem_image]
  have hclosed :=
    D5.S3.ArithUnits.CyclicPlaneTwelveMultiplierObstruction.affine_multiplier_conjugacy
      D 2 s s (two_mul s) (by simpa only [himage] using hrel)
  simp only [himage] at hclosed
  intro x hx
  rw [← hclosed]
  exact Finset.mem_image_of_mem _ hx

/-- If the modulus is a prime power, every perfect difference set contains a unit. -/
theorem has_unit_of_modulus_prime_power {q p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hmod : modulus q = p ^ m) {D : Finset (Residue q)}
    (hD : Perfect D) : ∃ d ∈ D, IsUnit d := by
  by_contra! hn
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ modulus q := by rw [hmod]; exact dvd_pow_self _ (by omega)
  let f : Residue q →+* ZMod p := ZMod.castHom hdiv _
  have hzero (x : Residue q) (hx : x ∈ D) : f x = 0 := by
    have hnc : ¬ x.val.Coprime (modulus q) :=
      fun hc => hn x hx (by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    have hpx : p ∣ x.val := by
      by_contra h
      exact hnc ((congrArg (Nat.Coprime x.val) hmod).mpr (hp.coprime_pow_of_not_dvd h))
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hpx
  have hone : (1 : Residue q) ≠ 0 := fun h => one_ne_zero ((map_one f).symm.trans
    ((congrArg f h).trans (map_zero f)))
  obtain ⟨ab, ⟨ha, hb, hab⟩, _⟩ := hD 1 hone
  have he := congrArg f hab
  rw [map_sub, hzero _ ha, hzero _ hb, map_one, sub_self] at he
  exact zero_ne_one he

/-- The normalized perfect difference set at order sixteen contains a unit. -/
theorem has_unit_order_16 {D : Finset (Residue 16)} (hD : Perfect D)
    (hclosed : ∀ x ∈ D, 2 * x ∈ D) : ∃ x ∈ D, IsUnit x := by
  by_contra! hnu
  let f : Residue 16 →+* ZMod 13 := ZMod.castHom (by decide : 13 ∣ modulus 16) _
  have hnondiv (x : Residue 16) (hx : x ∈ D) : 13 ∣ x.val := by
    by_contra hd
    have hnc : ¬ x.val.Coprime 273 :=
      fun hc => hnu x hx (by
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
        exact hc)
    have hpow (j : ℕ) : (2 : Residue 16)^j * x ∈ D := by
      induction j with
      | zero => simpa using hx
      | succ j ih => simpa only [pow_succ', mul_assoc] using hclosed _ ih
    have hdiv : 3 ∣ x.val ∨ 7 ∣ x.val := by
      by_contra! h
      have h₃ := (Nat.prime_three.coprime_iff_not_dvd.mpr h.1).symm
      have h₇ := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h.2).symm
      have h₁₃ := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hd).symm
      exact hnc (show x.val.Coprime (3 * (7 * 13)) from h₃.mul_right (h₇.mul_right h₁₃))
    have hfx : f x ≠ 0 := by
      intro he
      apply hd
      rwa [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at he
    have hne (j : ℕ) (hj : (2 : ZMod 13)^0 ≠ 2^j) :
        (2 : Residue 16)^0 * x ≠ 2^j * x := by
      intro he
      have h := congrArg f he
      simp only [map_mul, map_pow, map_ofNat] at h
      have : Fact (Nat.Prime 13) := ⟨by decide⟩
      exact hj (mul_right_cancel₀ hfx h)
    rcases hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hz : (91 : Residue 16) * x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
        rw [show (91 : Residue 16) * 3 = 0 by decide, zero_mul]
      have he : (2 : Residue 16)^0 * x - 2^9 * x = 2^3 * x - 2^6 * x := by
        linear_combination (-5 : Residue 16) * hz
      exact hne 3 (by decide)
        (difference_unique hD (hpow 0) (hpow 9) (hpow 3) (hpow 6) (hne 9 (by decide)) he).1
    · have hz : (39 : Residue 16) * x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
        rw [show (39 : Residue 16) * 7 = 0 by decide, zero_mul]
      have he : (2 : Residue 16)^0 * x - 2^10 * x = 2^1 * x - 2^7 * x := by
        linear_combination (-23 : Residue 16) * hz
      exact hne 1 (by decide)
        (difference_unique hD (hpow 0) (hpow 10) (hpow 1) (hpow 7) (hne 10 (by decide)) he).1
  have hzero (x : Residue 16) (hx : x ∈ D) : f x = 0 := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hnondiv x hx
  obtain ⟨ab, ⟨ha, hb, hab⟩, _⟩ := hD 1 (by decide)
  have he := congrArg f hab
  rw [map_sub, hzero _ ha, hzero _ hb, map_one, sub_self] at he
  exact (by decide : (0 : ZMod 13) ≠ 1) he

end Cyclic
end D5.S3.Combinatorics.CyclicDifferenceSets

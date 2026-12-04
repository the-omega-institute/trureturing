/- GID: D5/S3/Combinatorics/IntegerTilings/PowerEven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/PowerEven
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Exclude even-cardinality tiles of powers of two of size at least four. -/
import D5.S3.Combinatorics.IntegerTilings.PowerSignatures

namespace BKT

open Finset Function BKTCyclic
open D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)
open scoped BigOperators

private theorem indexed_dilate {N : ℕ} [NeZero N] {S : Finset ℤ} {B : Finset (ZMod N)}
    (hB : Bijective fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2)
    (u : (ZMod N)ˣ) : Bijective fun x : S × B => (u : ZMod N) * ((x.1 : ℤ) : ZMod N) + x.2 := by
  let red (a : ℤ) := (a : ZMod N)
  have ⟨hi, hf⟩ := (indexed_iff_factors_image red).mp hB
  let e : S ≃ S.image red := Equiv.ofBijective
    (fun a => ⟨red a, mem_image_of_mem red a.property⟩)
    ⟨fun a b he => Subtype.ext (hi a.property b.property (congrArg Subtype.val he)), by
      intro a
      obtain ⟨t, ht, he⟩ := mem_image.mp a.property
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩⟩
  exact (hf.unit_dilate u).comp (e.prodCongr (Equiv.refl B)).bijective

private theorem isolated_shift {G A : Type*} [AddCommGroup G] {B : Finset G}
    {a a' : A → G} (i : A)
    (h : Bijective fun x : A × B => a x.1 + x.2)
    (h' : Bijective fun x : A × B => a' x.1 + x.2)
    (same : ∀ j ≠ i, a j = a' j) (z : G) :
    z - a i ∈ B ↔ z - a' i ∈ B := by
  have forward {f g : A → G}
      (hf : Injective fun x : A × B => f x.1 + x.2)
      (hg : Surjective fun x : A × B => g x.1 + x.2)
      (he : ∀ j ≠ i, f j = g j) (hz : z - f i ∈ B) : z - g i ∈ B := by
    obtain ⟨⟨j, b⟩, hj⟩ := hg z
    change g j + (b : G) = z at hj
    have hji : j = i := by
      by_contra hne
      have eq := hf (a₁ := (j, b)) (a₂ := (i, ⟨_, hz⟩)) (by
        change f j + (b : G) = f i + (z - f i)
        rw [he j hne, hj, add_comm (f i), sub_add_cancel])
      exact hne (congrArg Prod.fst eq)
    subst j
    rw [← hj, add_sub_cancel_left]
    exact b.property
  exact ⟨forward h.1 h'.2 same, forward h'.1 h.2 (fun j hn => (same j hn).symm)⟩

private theorem shrink_period {E : Finset ℕ} {m q : ℕ} (hm : m ∈ E)
    (hmin : ∀ i ∈ E, m ≤ i) (hq : q ≠ 0)
    {B : Finset (ZMod (2 ^ (m + 2) * q))}
    (hB : Bijective fun x : powers E × B =>
      ((x.1 : ℤ) : ZMod (2 ^ (m + 2) * q)) + x.2) :
    ∃ C : Finset (ZMod (2 ^ (m + 1) * q)), Bijective fun x : powers E × C =>
      ((x.1 : ℤ) : ZMod (2 ^ (m + 1) * q)) + x.2 := by
  let N := 2 ^ (m + 2) * q
  let D := 2 ^ (m + 1) * q
  have hN : N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hq
  have hD : D ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hq
  let : NeZero N := ⟨hN⟩
  let : NeZero D := ⟨hD⟩
  have hND : N = 2 * D := by dsimp [N, D]; rw [pow_succ']; ac_rfl
  let uNat := 1 + 2 * q
  have hcop : uNat.Coprime N := by
    change Nat.Coprime (1 + 2 * q) (2 ^ (m + 2) * q)
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    · rw [mul_comm 2 q, Nat.coprime_add_mul_left_left]
      simp
  let u := ZMod.unitOfCoprime uNat hcop
  let a : powers E → ZMod N := fun a => ((a : ℤ) : ZMod N)
  let a' (x : powers E) : ZMod N := (u : ZMod N) * a x
  let i : powers E := ⟨power m, mem_image_of_mem power hm⟩
  have evalPower (j : ℕ) : ((power j : ℤ) : ZMod N) = (2 : ZMod N) ^ j := by simp [power]
  have du (j : ℕ) : (u : ZMod N) * ((power j : ℤ) : ZMod N) =
      ((power j : ℤ) : ZMod N) + ((2 * q * 2 ^ j : ℕ) : ZMod N) := by
    rw [ZMod.coe_unitOfCoprime, evalPower]
    simp [uNat, add_mul, mul_assoc]
  have moved : a' i = a i + (D : ZMod N) := by
    change (u : ZMod N) * ((power m : ℤ) : ZMod N) = _
    rw [du]
    congr 2
    dsimp [D]
    rw [pow_succ]
    ac_rfl
  have same (j : powers E) (hj : j ≠ i) : a j = a' j := by
    obtain ⟨r, hr, he⟩ := mem_image.mp j.property
    have hgt : m < r := lt_of_le_of_ne (hmin r hr) fun hrm =>
      hj (Subtype.ext (by simpa [i, ← hrm] using he.symm))
    have ht : N ∣ 2 * q * 2 ^ r := by
      have hd : 2 ^ (m + 1) ∣ (2 : ℕ) ^ r := pow_dvd_pow 2 hgt
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      rw [hc, hND]
      dsimp [D]
      ac_rfl
    change (j.val : ZMod N) = (u : ZMod N) * (j.val : ZMod N)
    rw [← he, du, (ZMod.natCast_eq_zero_iff _ _).mpr ht, add_zero]
  have hdil : Bijective fun x : powers E × B => a' x.1 + x.2 := indexed_dilate hB u
  have per : Periodic (fun z : ℤ => (z : ZMod N) ∈ B) (D : ℤ) := by
    intro z
    apply propext
    have h := isolated_shift i hB hdil same ((z : ZMod N) + (D : ZMod N) + a i)
    rw [moved] at h
    change ((z + (D : ℤ) : ℤ) : ZMod N) ∈ B ↔ (z : ZMod N) ∈ B
    rw [Int.cast_add, Int.cast_natCast]
    rw [show (z : ZMod N) + (D : ZMod N) + a i - (a i + (D : ZMod N)) =
      (z : ZMod N) by abel, add_sub_cancel_right] at h
    exact h
  obtain ⟨C, _, hC⟩ := factorization_of_periodic_complement per (pullback_complement hB)
  exact ⟨C, hC⟩


private theorem projected_count {A C G K : Type*} [Fintype A] [Fintype C] [Fintype G]
    [Fintype K] [DecidableEq G] [AddGroup G] (a : A → G) (b : C → G)
    (e : A × C ≃ G × K) (he : ∀ x, (e x).1 = a x.1 + b x.2) (z : G) :
    (∑ x : A, ∑ y : C, if b y = -a x + z then 1 else 0) = Fintype.card K := by
  calc
    _ = ∑ x : A × C, if (e x).1 = z then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      simp only [he, eq_neg_add_iff_add_eq]
    _ = ∑ x : G × K, if x.1 = z then 1 else 0 :=
      e.sum_comp (fun x : G × K => if x.1 = z then (1 : ℕ) else 0)
    _ = Fintype.card K := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x : G, if x = z then Fintype.card K else 0 := by
          apply sum_congr rfl
          intro x _
          by_cases hx : x = z <;> simp [hx]
        _ = _ := by simp

private theorem period_with_small_height {E : Finset ℕ} {m : ℕ} (hm : m ∈ E)
    (hmin : ∀ i ∈ E, m ≤ i) (ht : Tiles (powers E)) :
    ∃ (h q : ℕ), h ≤ m + 1 ∧ q ≠ 0 ∧ ¬2 ∣ q ∧
      ∃ B : Finset (ZMod (2 ^ h * q)),
        Bijective fun x : powers E × B => ((x.1 : ℤ) : ZMod (2 ^ h * q)) + x.2 := by
  classical
  let valid (N : ℕ) := 0 < N ∧ ∃ B : Finset (ZMod N),
    Bijective fun x : powers E × B => ((x.1 : ℤ) : ZMod N) + x.2
  have hex : ∃ N, valid N := (tiles_iff_cyclic_factorization _).mp ht
  let N := Nat.find hex
  have ⟨hN, B, hB⟩ := Nat.find_spec hex
  let h := N.factorization 2
  let q := ordCompl[2] N
  have hq := (Nat.ordCompl_pos 2 (show N ≠ 0 from hN.ne')).ne'
  have hheight : h ≤ m + 1 := by
    by_contra! hh
    obtain ⟨r, hr⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hN.ne').mpr
      (show m + 2 ≤ N.factorization 2 from hh)
    change N = 2 ^ (m + 2) * r at hr
    have hr0 : r ≠ 0 := by
      intro hz
      apply Nat.ne_of_gt (show 0 < N from hN)
      simpa [hz] using hr
    have hs : 2 ^ (m + 1) * r < N := by
      rw [hr, show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) from pow_succ' 2 (m + 1),
        mul_assoc, two_mul]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero hr0))
    have hC : ∃ C : Finset (ZMod (2 ^ (m + 1) * r)),
        Bijective fun x : powers E × C => ((x.1 : ℤ) : ZMod (2 ^ (m + 1) * r)) + x.2 := by
      have hfac : ∃ B : Finset (ZMod N),
          Bijective fun x : powers E × B => ((x.1 : ℤ) : ZMod N) + x.2 := ⟨B, hB⟩
      rw [hr] at hfac
      obtain ⟨B', hB'⟩ := hfac
      exact shrink_period hm hmin hr0 hB'
    exact Nat.find_min hex hs ⟨Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero hr0), hC⟩
  refine ⟨h, q, hheight, hq, Nat.not_dvd_ordCompl Nat.prime_two hN.ne', ?_⟩
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact ⟨B, hB⟩

/-- A powers-of-two tile with more than two points has odd cardinality. -/
theorem power_tiles_not_even {E : Finset ℕ} (hk : 3 ≤ E.card) (heven : E.card % 2 = 0) :
    ¬ Tiles (powers E) := by
  classical
  intro ht
  have hne : E.Nonempty := card_pos.mp (by omega)
  let m := E.min' hne
  have hm : m ∈ E := min'_mem _ _
  have hmin (i : ℕ) (hi : i ∈ E) : m ≤ i := min'_le _ _ hi
  obtain ⟨h, q, hhm, hq, hodd, B, hB⟩ := period_with_small_height hm hmin ht
  let : NeZero (2 ^ h) := ⟨pow_ne_zero _ (by decide)⟩
  let : NeZero q := ⟨hq⟩
  let c := ZMod.chineseRemainder
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left h)
  let e := (Equiv.ofBijective _ hB).trans c.toEquiv
  let a (x : powers E) : ZMod (2 ^ h) := (x.val : ZMod (2 ^ h))
  let b (y : B) : ZMod (2 ^ h) := (c y.val).1
  let w (z : ZMod (2 ^ h)) : ℕ := ∑ y : B, if b y = z then 1 else 0
  have ea (t : ℤ) : (c (t : ZMod (2 ^ h * q))).1 = (t : ZMod (2 ^ h)) := by
    rw [map_intCast]
    rfl
  have he (x : powers E × B) : (e x).1 = a x.1 + b x.2 := by
    change (c (((x.1 : ℤ) : ZMod (2 ^ h * q)) + x.2.val)).1 = _
    rw [map_add, Prod.fst_add, ea]
  have equation (z : ZMod (2 ^ h)) : (∑ x : powers E, w (-a x + z)) = q := by
    simpa only [ZMod.card] using projected_count a b e he z
  let i : powers E := ⟨power m, mem_image_of_mem power hm⟩
  have vanish {x : powers E} (hx : x ≠ i) : a x = 0 := by
    obtain ⟨j, hj, heq⟩ := mem_image.mp x.property
    have hlt : m < j := lt_of_le_of_ne (hmin j hj) fun h =>
      hx (Subtype.ext (by simpa [i, ← h] using heq.symm))
    change (x.val : ZMod (2 ^ h)) = 0
    rw [← heq]
    have hd := pow_dvd_pow (2 : ℕ) (hhm.trans hlt)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa [power] using hz
  have decomposed (z : ZMod (2 ^ h)) :
      w (-a i + z) + (E.card - 1) * w z = q := by
    have eq := equation z
    rw [← add_sum_erase _ _ (mem_univ i)] at eq
    have hsum : ∑ x ∈ univ.erase i, w (-a x + z) =
        (E.card - 1) * w z := by
      rw [show (∑ x ∈ univ.erase i, w (-a x + z)) = ∑ _x ∈ univ.erase i, w z from
        sum_congr rfl fun x hx => by rw [vanish (mem_erase.mp hx).1, neg_zero, zero_add]]
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, powers_card]
      rfl
    rwa [hsum] at eq
  have hi : a i + a i = 0 := by
    change ((power m : ℤ) : ZMod (2 ^ h)) + ((power m : ℤ) : ZMod (2 ^ h)) = 0
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow (2 : ℕ) hhm)
    simpa [pow_succ', two_mul, power] using hz
  have h₀ := decomposed 0
  have h₁ := decomposed (-a i)
  rw [add_zero] at h₀
  rw [← neg_add, hi, neg_zero] at h₁
  have heq : w (-a i) = w 0 := by
    have hcoeff : 1 < E.card - 1 := by omega
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt <;> nlinarith
  rw [heq, add_comm, ← Nat.succ_mul] at h₀
  have hc : (E.card - 1).succ = E.card := by omega
  rw [hc] at h₀
  exact hodd (h₀ ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero heven) (w 0))

end BKT

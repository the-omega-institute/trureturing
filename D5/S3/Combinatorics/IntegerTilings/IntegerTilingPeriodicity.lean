/- GID: D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Relate integer tilings to finite cyclic factorizations with supported periods. -/
import D5.S3.Combinatorics.IntegerTilings.PrimeSupportPeriodReduction
import D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile
import Mathlib.Algebra.Ring.Periodic

/-!
# Periodicity of finite integer tilings

The membership pattern of the complement across a finite interval determines the
next and previous entries by uniqueness of tiling. This is the finite-pattern
proof of the periodicity in Coven–Meyerowitz, Lemma 1.2. The passage to and from
cyclic factorizations is the equivalence (1)–(2) of their Lemma 1.3.
-/

namespace BKTCyclic

open Function
open D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)

/-- If the membership of every candidate except `s` agrees at two sites, then
the membership at the candidate corresponding to `s` agrees as well. -/
private theorem mem_sub_iff_of_agree_other {S : Finset ℤ} {T : Set ℤ}
    (ht : ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ x - s ∈ T) ∧
      ∀ u : ℤ, (u ∈ S ∧ x - u ∈ T) → u = s)
    {s x y : ℤ} (hs : s ∈ S)
    (h : ∀ a ∈ S, a ≠ s → (x - a ∈ T ↔ y - a ∈ T)) :
    x - s ∈ T ↔ y - s ∈ T := by
  have transfer (x y : ℤ)
      (h : ∀ a ∈ S, a ≠ s → (x - a ∈ T ↔ y - a ∈ T))
      (hx : x - s ∈ T) : y - s ∈ T := by
    obtain ⟨a, ha, _⟩ := ht y
    obtain ⟨b, _, hub⟩ := ht x
    have hab : a = s := by
      by_contra hne
      exact hne ((hub a ⟨ha.1, (h a ha.1 hne).mpr ha.2⟩).trans (hub s ⟨hs, hx⟩).symm)
    exact hab ▸ ha.2
  exact ⟨transfer x y h, transfer y x (fun a ha hne => (h a ha hne).symm)⟩

/-- Every complement of a finite integer tile is periodic. -/
theorem periodic_complement {S : Finset ℤ} {T : Set ℤ}
    (ht : ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ x - s ∈ T) ∧
      ∀ u : ℤ, (u ∈ S ∧ x - u ∈ T) → u = s) :
    ∃ N : ℕ, 0 < N ∧ Periodic (fun z : ℤ => z ∈ T) (N : ℤ) := by
  classical
  obtain ⟨s, hs, _⟩ := ht 0
  have hn : S.Nonempty := ⟨s, hs.1⟩
  let lo := S.min' hn
  let hi := S.max' hn
  have hlo : lo ∈ S := Finset.min'_mem _ _
  have hhi : hi ∈ S := Finset.max'_mem _ _
  have lower (a : ℤ) (ha : a ∈ S) : lo ≤ a := S.min'_le _ ha
  have upper (a : ℤ) (ha : a ∈ S) : a ≤ hi := S.le_max' _ ha
  have hle : lo ≤ hi := lower hi hhi
  let w := (hi - lo + 1).toNat
  have hw : (w : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
  let pattern (x : ℤ) (i : Fin w) : Bool := decide (x + (i.val : ℤ) ∈ T)
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite pattern
  obtain ⟨l, r, hlt, hlr⟩ : ∃ l r, l < r ∧ pattern l = pattern r := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, hxy⟩
    · exact ⟨y, x, h, hxy.symm⟩
  let k := r - l
  let agree (x : ℤ) : Prop := ∀ t : ℤ, x ≤ t → t < x + w → (t ∈ T ↔ t + k ∈ T)
  have initial : agree l := by
    intro t hlt' htw
    let i : Fin w := ⟨(t - l).toNat, by omega⟩
    have hi' : (i.val : ℤ) = t - l := Int.toNat_of_nonneg (by omega)
    have hp : decide (l + (i.val : ℤ) ∈ T) = decide (r + (i.val : ℤ) ∈ T) :=
      congrFun hlr i
    rw [hi', show l + (t - l) = t by omega, show r + (t - l) = t + k by dsimp [k]; omega]
      at hp
    by_cases h : t ∈ T <;> simpa [h, eq_comm] using hp
  have forward (x : ℤ) (hx : agree x) : agree (x + 1) := by
    intro t hxt htw
    by_cases ht' : t < x + w
    · exact hx t (by omega) ht'
    · have ht'' : t = x + w := by omega
      have he : t + lo - lo ∈ T ↔ t + lo + k - lo ∈ T := by
        apply mem_sub_iff_of_agree_other ht hlo
        intro a ha hane
        have hla := lower a ha
        have hha := upper a ha
        simpa only [add_sub_right_comm (t + lo) k a] using
          hx (t + lo - a) (by omega) (by omega)
      simpa only [add_sub_cancel_right, add_right_comm t lo k] using he
  have backward (x : ℤ) (hx : agree x) : agree (x - 1) := by
    intro t hxt htw
    by_cases ht' : x ≤ t
    · exact hx t ht' (by omega)
    · have ht'' : t = x - 1 := by omega
      have he : t + hi - hi ∈ T ↔ t + hi + k - hi ∈ T := by
        apply mem_sub_iff_of_agree_other ht hhi
        intro a ha hane
        have hla := lower a ha
        have hha := upper a ha
        simpa only [add_sub_right_comm (t + hi) k a] using
          hx (t + hi - a) (by omega) (by omega)
      simpa only [add_sub_cancel_right, add_right_comm t hi k] using he
  have all (z : ℤ) : agree (l + z) := by
    induction z using Int.induction_on with
    | zero => simpa using initial
    | succ i ih => simpa only [← add_assoc] using forward _ ih
    | pred i ih => simpa only [← add_sub_assoc] using backward _ ih
  have hk : 0 < k := sub_pos.mpr hlt
  refine ⟨k.toNat, by omega, ?_⟩
  intro t
  have ht' : agree t := by
    simpa only [show l + (t - l) = t by omega] using all (t - l)
  rw [Int.toNat_of_nonneg hk.le]
  exact propext (ht' t le_rfl (by omega)).symm

/-- Reduce a periodic integer tiling to a cyclic factorization using the original
tile elements as indices. Membership in the cyclic complement recovers membership
in the original complement. -/
theorem factorization_of_periodic_complement {S : Finset ℤ} {T : Set ℤ} {N : ℕ}
    [NeZero N] (hper : Periodic (fun z : ℤ => z ∈ T) (N : ℤ))
    (ht : ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ x - s ∈ T) ∧
      ∀ u : ℤ, (u ∈ S ∧ x - u ∈ T) → u = s) :
    ∃ B : Finset (ZMod N), (∀ t : ℤ, (t : ZMod N) ∈ B ↔ t ∈ T) ∧
      Bijective (fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) := by
  classical
  have congruent {x y : ℤ} (h : (x : ZMod N) = (y : ZMod N)) : y ∈ T ↔ x ∈ T := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y N).mp h
    have he : y = x + k * (N : ℤ) := by rw [mul_comm k]; omega
    rw [he]
    exact Iff.of_eq (hper.int_mul k x)
  let B : Finset (ZMod N) := Finset.univ.filter fun b => (ZMod.cast b : ℤ) ∈ T
  have hB (t : ℤ) : (t : ZMod N) ∈ B ↔ t ∈ T := by
    simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using
      (congruent (ZMod.intCast_zmod_cast (t : ZMod N))).symm
  refine ⟨B, hB, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hsum
    change ((a : ℤ) : ZMod N) + (b : ZMod N) = ((a' : ℤ) : ZMod N) + b' at hsum
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (((a : ℤ) : ZMod N) + (b : ZMod N))
    have hmem {u : S} {c : B} (huc : (x : ZMod N) = ((u : ℤ) : ZMod N) + c) :
        x - (u : ℤ) ∈ T := by
      apply (hB _).mp
      rw [Int.cast_sub, huc, add_sub_cancel_left]
      exact c.property
    obtain ⟨s, _, hu⟩ := ht x
    have ha := hu a ⟨a.property, hmem (c := b) hx⟩
    have ha' := hu a' ⟨a'.property, hmem (c := b') (hx.trans hsum)⟩
    have he : a = a' := Subtype.ext (ha.trans ha'.symm)
    subst a'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hsum))
  · intro z
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨a, ha, _⟩ := ht x
    refine ⟨(⟨a, ha.1⟩, ⟨((x - a : ℤ) : ZMod N), (hB _).mpr ha.2⟩), ?_⟩
    change (a : ZMod N) + ((x - a : ℤ) : ZMod N) = (x : ZMod N)
    rw [Int.cast_sub, add_sub_cancel]

/-- Pull a cyclic complement back along integer reduction to obtain a tiling of
the integers. The bijection distinguishes all original tile elements. -/
theorem tiles_of_cyclic_factorization {S : Finset ℤ} {N : ℕ} {B : Finset (ZMod N)}
    (h : Bijective fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) : Tiles S := by
  refine ⟨{t | (t : ZMod N) ∈ B}, ?_⟩
  intro x
  obtain ⟨⟨a, b⟩, hab⟩ := h.2 (x : ZMod N)
  change ((a : ℤ) : ZMod N) + (b : ZMod N) = (x : ZMod N) at hab
  refine ⟨a, ⟨a.property, ?_⟩, ?_⟩
  · change ((x - a : ℤ) : ZMod N) ∈ B
    rw [Int.cast_sub, ← hab, add_sub_cancel_left]
    exact b.property
  · rintro u ⟨hu, ht⟩
    change ((x - u : ℤ) : ZMod N) ∈ B at ht
    have he := h.1 (a₁ := (⟨u, hu⟩, ⟨_, ht⟩)) (a₂ := (a, b)) (by
      change (u : ZMod N) + ((x - u : ℤ) : ZMod N) = ((a : ℤ) : ZMod N) + b
      rw [Int.cast_sub, add_sub_cancel, hab])
    exact congrArg (fun x : S × B => (x.1 : ℤ)) he

/-- Integer tiling by a finite set is equivalent to a finite cyclic factorization
at some positive modulus. -/
theorem tiles_iff_cyclic_factorization (S : Finset ℤ) :
    Tiles S ↔ ∃ N : ℕ, 0 < N ∧
      ∃ B : Finset (ZMod N), Bijective (fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨N, hN, hper⟩ := periodic_complement hT
    let : NeZero N := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨B, _, hB⟩ := factorization_of_periodic_complement hper hT
    exact ⟨N, hN, B, hB⟩
  · rintro ⟨N, _, B, hB⟩
    exact tiles_of_cyclic_factorization hB

/-- A finite integer tile admits a cyclic factorization whose period has exactly
the prime divisors of the tile cardinality, with injective reduction of the tile. -/
theorem Tiles.exists_prime_support_factorization {S : Finset ℤ} (h : Tiles S) :
    ∃ N : ℕ, 0 < N ∧ (∀ q : ℕ, q.Prime → (q ∣ N ↔ q ∣ S.card)) ∧
      Set.InjOn (fun s : ℤ => (s : ZMod N)) (S : Set ℤ) ∧
      ∃ B : Finset (ZMod N), Bijective (fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) := by
  obtain ⟨M, hM, B, hB⟩ := (tiles_iff_cyclic_factorization S).mp h
  obtain ⟨N, hN, _, hsupport, C, hC⟩ := exists_prime_support_period (fun s : S => (s : ℤ)) M hM B hB
  have hi := injective_left_of_bijective_add (f := fun s : S => ((s : ℤ) : ZMod N))
    (g := fun c : C => (c : ZMod N)) hC
  refine ⟨N, hN, by simpa using hsupport, ?_, C, hC⟩
  intro s hs t ht he
  exact congrArg Subtype.val (hi (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) he)

end BKTCyclic

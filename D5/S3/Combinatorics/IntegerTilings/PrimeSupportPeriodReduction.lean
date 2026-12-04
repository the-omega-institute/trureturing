/- GID: D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Remove period prime factors outside the cardinality support of a finite tile. -/
import D5.S3.Combinatorics.IntegerTilings.CyclicDivisorExclusion

/-!
# Prime support reduction of cyclic tiling periods

The dilation and restriction argument is Coven–Meyerowitz, Lemma 2.3
(arXiv:math/9802122). The dilation step is Tijdeman's Theorem 1,
as cited in Coven–Meyerowitz, Lemma 2.2.
-/

namespace BKTCyclic

open Function

/-- Multiplication by `p` on representatives defines an additive map into the larger modulus. -/
def mulResidueHom (p d : ℕ) : ZMod d →+ ZMod (p * d) :=
  ZMod.lift d ⟨(AddMonoidHom.mulLeft (p : ZMod (p * d))).comp (Int.castAddHom _), by
    change (p : ZMod (p * d)) * ((d : ℤ) : ZMod (p * d)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

@[simp] theorem mulResidueHom_intCast (p d : ℕ) (k : ℤ) :
    mulResidueHom p d (k : ZMod d) = (p : ZMod (p * d)) * (k : ZMod (p * d)) := by
  rw [mulResidueHom, ZMod.lift_coe]
  rfl

theorem mulResidueHom_injective {p d : ℕ} (hp : p ≠ 0) :
    Injective (mulResidueHom p d) := by
  apply (ZMod.lift_injective d).mpr
  intro k hk
  change (p : ZMod (p * d)) * (k : ZMod (p * d)) = 0 at hk
  rw [← Int.cast_natCast p, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k d).mpr
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp) hk)

/-- Restrict a scaled addition bijection to the image of an injective additive homomorphism. -/
private theorem restrict_bijective_add
    {G H α : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype H]
    (e : H →+ G) (he : Injective e) (f : α → H) (B : Finset G)
    (h : Bijective fun x : α × B => e (f x.1) + (x.2 : G)) :
    ∃ C : Finset H, (∀ c, c ∈ C ↔ e c ∈ B) ∧
      Bijective (fun x : α × C => f x.1 + (x.2 : H)) := by
  classical
  let C : Finset H := Finset.univ.filter fun c => e c ∈ B
  have hc (c : H) : c ∈ C ↔ e c ∈ B := by simp [C]
  let incl : C → B := fun c => ⟨e c, (hc c).mp c.property⟩
  refine ⟨C, hc, ?_, ?_⟩
  · rintro ⟨a, c⟩ ⟨a', c'⟩ hac
    change f a + (c : H) = f a' + (c' : H) at hac
    have hh := h.1 (a₁ := (a, incl c)) (a₂ := (a', incl c')) (by
      change e (f a) + e c = e (f a') + e c'
      simpa only [map_add] using congrArg e hac)
    exact Prod.ext (congrArg (Prod.fst : α × B → α) hh)
      (Subtype.ext (he (congrArg (fun z : α × B => (z.2 : G)) hh)))
  · intro z
    obtain ⟨⟨a, b⟩, hb⟩ := h.2 (e z)
    have hb' : e (z - f a) = (b : G) := by
      rw [map_sub, ← hb]
      change e (f a) + (b : G) - e (f a) = b
      abel
    exact ⟨(a, ⟨z - f a, (hc _).mpr (hb' ▸ b.property)⟩), by
      change f a + (z - f a) = z
      abel⟩

/-- Remove a prime factor of the period while keeping the original integer tile indices.
The new complement is exactly the inverse image of the old complement under multiplication
by `p`. -/
theorem remove_prime_indexed {α : Type*} [Fintype α] (f : α → ℤ)
    {p d : ℕ} [NeZero d] (hp : p.Prime) (hcard : ¬ p ∣ Fintype.card α)
    {B : Finset (ZMod (p * d))}
    (h : Bijective fun x : α × B => (f x.1 : ZMod (p * d)) + x.2) :
    ∃ C : Finset (ZMod d), (∀ c, c ∈ C ↔ mulResidueHom p d c ∈ B) ∧
      Bijective (fun x : α × C => (f x.1 : ZMod d) + x.2) := by
  let : NeZero (p * d) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne d)⟩
  apply restrict_bijective_add _ (mulResidueHom_injective hp.ne_zero)
    (fun a => (f a : ZMod d)) B
  simpa only [mulResidueHom_intCast, nsmul_eq_mul] using
    (bijective_prime_nsmul_add (fun a => (f a : ZMod (p * d)))
      (fun b : B => (b : ZMod (p * d))) hp hcard h)

/-- A bijective addition map makes the first coordinate injective. -/
theorem injective_left_of_bijective_add {G α β : Type*} [AddZeroClass G]
    {f : α → G} {g : β → G} (h : Bijective fun x : α × β => f x.1 + g x.2) :
    Injective f := by
  obtain ⟨⟨_, b⟩, _⟩ := h.2 0
  intro a a' ha
  exact congrArg Prod.fst (h.1 (a₁ := (a, b)) (a₂ := (a', b)) (by simp only [ha]))

/-- An indexed factorization is a factorization of the image with injectivity
on the original finite set. -/
theorem indexed_iff_factors_image {X : Type*} {N : ℕ} {A : Finset X} {B : Finset (ZMod N)}
    (f : X → ZMod N) :
    (Bijective fun x : A × B => f x.1 + x.2) ↔
      Set.InjOn f (A : Set X) ∧ Factors (A.image f) B := by
  have transfer (hi : Set.InjOn f (A : Set X)) :
      (Bijective fun x : A × B => f x.1 + x.2) ↔ Factors (A.image f) B := by
    let equiv : A ≃ A.image f := Equiv.ofBijective
      (fun a => ⟨f a, Finset.mem_image_of_mem _ a.property⟩)
      ⟨fun a a' he => Subtype.ext (hi a.property a'.property (congrArg Subtype.val he)), by
        intro a
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp a.property
        exact ⟨⟨u, hu⟩, Subtype.ext he⟩⟩
    exact Bijective.of_comp_iff (fun x : A.image f × B => (x.1 : ZMod N) + (x.2 : ZMod N))
      (equiv.prodCongr (Equiv.refl B)).bijective
  constructor
  · intro h
    have hi := injective_left_of_bijective_add (f := fun a : A => f a)
      (g := fun b : B => (b : ZMod N)) h
    have hinj : Set.InjOn f (A : Set X) := fun a ha a' ha' haa =>
      congrArg Subtype.val (hi (a₁ := ⟨a, ha⟩) (a₂ := ⟨a', ha'⟩) haa)
    exact ⟨hinj, (transfer hinj).mp h⟩
  · rintro ⟨hinj, h⟩
    exact (transfer hinj).mpr h

/-- Iterate prime removal to a divisor of the starting period whose prime factors
are exactly those of the number of tile indices. -/
theorem exists_prime_support_period {α : Type*} [Fintype α] (f : α → ℤ)
    (M : ℕ) (hM : 0 < M) (B : Finset (ZMod M))
    (h : Bijective fun x : α × B => (f x.1 : ZMod M) + x.2) :
    ∃ d : ℕ, 0 < d ∧ d ∣ M ∧
      (∀ q : ℕ, q.Prime → (q ∣ d ↔ q ∣ Fintype.card α)) ∧
      ∃ C : Finset (ZMod d), Bijective (fun x : α × C => (f x.1 : ZMod d) + x.2) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hs : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ ¬ p ∣ Fintype.card α
    · obtain ⟨p, hp, hpM, hpa⟩ := hs
      let d := M / p
      have hdvd : p * d = M := Nat.mul_div_cancel' hpM
      have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hM hpM) hp.pos
      have hlt : d < M := Nat.div_lt_self hM hp.one_lt
      have hdM : d ∣ M := ⟨p, by rw [← hdvd, Nat.mul_comm]⟩
      have hlarge : ∃ B' : Finset (ZMod (p * d)),
          Bijective (fun x : α × B' => (f x.1 : ZMod (p * d)) + x.2) := by
        rw [hdvd]
        exact ⟨B, h⟩
      obtain ⟨B', hB'⟩ := hlarge
      let : NeZero d := ⟨Nat.ne_of_gt hd⟩
      obtain ⟨C, _, hC⟩ := remove_prime_indexed f hp hpa hB'
      obtain ⟨n, hn, hnd, hsupport, W, hW⟩ := ih d hlt hd C hC
      exact ⟨n, hn, dvd_trans hnd hdM, hsupport, W, hW⟩
    · let : NeZero M := ⟨Nat.ne_of_gt hM⟩
      have hc : Fintype.card α * B.card = M := by
        simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
          Fintype.card_congr (Equiv.ofBijective _ h)
      refine ⟨M, hM, dvd_rfl, ?_, B, h⟩
      intro q hq
      exact ⟨fun hqM => by by_contra hqa; exact hs ⟨q, hq, hqM, hqa⟩,
        fun hqa => hc ▸ hqa.mul_right B.card⟩

end BKTCyclic

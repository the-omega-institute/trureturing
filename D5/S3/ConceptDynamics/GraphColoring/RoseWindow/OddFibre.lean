/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/OddFibre
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Rozman

open D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination (IsCover)

variable {U V : Type*}

/-- Graph automorphisms with the composition convention of `Equiv.Perm`. -/
def Aut (G : SimpleGraph U) : Subgroup (Equiv.Perm U) where
  carrier := {g | ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm

theorem aut_adj {G : SimpleGraph U} (g : Aut G) (x y : U) :
    G.Adj (g.val x) (g.val y) ↔ G.Adj x y := g.prop x y

/-- Automorphisms that permute the fibres of the given vertex map. -/
def FibreAut (G : SimpleGraph U) (p : U → V) : Subgroup (Aut G) where
  carrier := {g | ∀ x y, p (g.val x) = p (g.val y) ↔ p x = p y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b.val x) (b.val y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha ((a⁻¹).val x) ((a⁻¹).val y)).symm

section
variable {G : SimpleGraph U} {Q : SimpleGraph V} {p : U → V} {t : ℕ}

private noncomputable def down (hp : Function.Surjective p) (g : FibreAut G p) (y : V) : V :=
  p (g.val.val (Classical.choose (hp y)))

private theorem down_apply (hp : Function.Surjective p) (g : FibreAut G p) (x : U) :
    down hp g (p x) = p (g.val.val x) :=
  (g.prop _ _).mpr (Classical.choose_spec (hp (p x)))

private noncomputable def downPerm (hp : Function.Surjective p) (g : FibreAut G p) :
    Equiv.Perm V where
  toFun := down hp g
  invFun := down hp g⁻¹
  left_inv := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    rw [down_apply, down_apply]
    simp
  right_inv := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    rw [down_apply, down_apply]
    simp

/-- Descent of fibre-permuting automorphisms along a graph cover. -/
noncomputable def descend (h : IsCover G Q p t) : FibreAut G p →* Aut Q where
  toFun g := ⟨downPerm h.1 g, by
    have preserves (a : FibreAut G p) {y z : V} (hyz : Q.Adj y z) :
        Q.Adj (down h.1 a y) (down h.1 a z) := by
      obtain ⟨x, rfl⟩ := h.1 y
      obtain ⟨w, hxw, rfl⟩ := (h.2.1 x).2.2 hyz
      rw [down_apply, down_apply]
      exact (h.2.1 _).1 ((aut_adj a.val x w).mpr hxw)
    intro y z
    constructor
    · intro hyz
      have hh := preserves g⁻¹ hyz
      change Q.Adj ((downPerm h.1 g).symm ((downPerm h.1 g) y))
        ((downPerm h.1 g).symm ((downPerm h.1 g) z)) at hh
      simpa only [Equiv.symm_apply_apply] using hh
    · exact preserves g⟩
  map_one' := by
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := h.1 y
    exact down_apply h.1 1 x
  map_mul' g k := by
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := h.1 y
    change down h.1 (g * k) (p x) = down h.1 g (down h.1 k (p x))
    rw [down_apply, down_apply, down_apply]
    rfl

@[simp] theorem descend_apply (h : IsCover G Q p t) (g : FibreAut G p) (x : U) :
    (descend h g).val (p x) = p (g.val.val x) := down_apply h.1 g x

theorem mem_deck_iff (h : IsCover G Q p t) (g : FibreAut G p) :
    g ∈ (descend h).ker ↔ ∀ x, p (g.val.val x) = p x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro eq x
    rw [← descend_apply h g x, eq]
    rfl
  · intro eq
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := h.1 y
    exact (descend_apply h g x).trans (eq x)

/-- For a connected cover, a deck permutation is determined by its value at one vertex. -/
theorem deck_eq_of_apply_eq (h : IsCover G Q p t) (hc : G.Connected)
    (g k : (descend h).ker) {x : U} (hx : g.val.val.val x = k.val.val.val x) : g = k := by
  have step {a b : U} (hab : G.Adj a b)
      (ha : g.val.val.val a = k.val.val.val a) : g.val.val.val b = k.val.val.val b := by
    apply (h.2.1 (g.val.val.val a)).2.1
    · exact (aut_adj g.val.val a b).mpr hab
    · rw [ha]
      exact (aut_adj k.val.val a b).mpr hab
    · rw [(mem_deck_iff h g.val).mp g.prop b, (mem_deck_iff h k.val).mp k.prop b]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext y
  obtain ⟨w⟩ := hc.preconnected x y
  induction w with
  | nil => exact hx
  | cons hab _ ih => exact ih (step hab hx)

/-- A fixed-point-free square-one deck-compatible permutation has a fixed-point-free
    image over an odd-fold cover. -/
theorem descend_fixedPointFree_iff (h : IsCover G Q p t) (ht : Odd t)
    (g : FibreAut G p) (hg : g ^ 2 = 1) :
    (∀ y, (descend h g).val y ≠ y) ↔ ∀ x, g.val.val x ≠ x := by
  constructor
  · intro hg' x hx
    exact hg' (p x) ((descend_apply h g x).trans (congrArg p hx))
  · intro hg' y hy
    have maps (x : {x : U // p x = y}) : p (g.val.val x.val) = y := by
      rw [← descend_apply h g x.val, x.prop, hy]
    have twice (x : U) : g.val.val (g.val.val x) = x := by
      have eq := congrArg (fun z : FibreAut G p => z.val.val x) hg
      change g.val.val (g.val.val x) = x at eq
      exact eq
    let e : Equiv.Perm {x : U // p x = y} :=
      ⟨fun x => ⟨_, maps x⟩, fun x => ⟨_, maps x⟩,
        fun x => Subtype.ext (twice x), fun x => Subtype.ext (twice x)⟩
    have he : e ^ 2 = 1 := by
      ext x
      exact twice x.val
    classical
    have : Finite {x : U // p x = y} := Nat.finite_of_card_ne_zero (by rw [h.2.2]; obtain ⟨k, hk⟩ := ht; omega)
    let := Fintype.ofFinite {x : U // p x = y}
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hodd : ¬ 2 ∣ Fintype.card {x : U // p x = y} := by
      rw [← Nat.card_eq_fintype_card, h.2.2]
      obtain ⟨k, hk⟩ := ht
      omega
    obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) hodd (by simpa using he)
    exact hg' x.val (congrArg Subtype.val hx)
end

section GroupLifting

variable {A B : Type*} [Group A] [Group B] {π : A →* B} {t : ℕ}

private theorem kernel_pow (hc : Nat.card π.ker = t) {c : A} (hh : c ∈ π.ker) : c ^ t = 1 := by
  have he := pow_card_eq_one' (x := (⟨c, hh⟩ : π.ker))
  rw [hc] at he
  exact congrArg Subtype.val he

/-- Square-one elements with equal images are conjugate by an element of an odd kernel. -/
theorem conjugate_by_kernel (hc : Nat.card π.ker = t) (ho : Odd t)
    {a b : A} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (he : π a = π b) :
    ∃ e ∈ π.ker, e * a * e⁻¹ = b := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hb)
  let c := b * a
  have hck : c ∈ π.ker := by
    rw [MonoidHom.mem_ker, show c = b * a from rfl, map_mul, ← he, ← pow_two, ← map_pow, ha, map_one]
  have hct := kernel_pow hc hck
  obtain ⟨k, hk⟩ := ho
  let e := c ^ (k + 1)
  have he2 : e * e = c := by
    rw [show e * e = c ^ ((k + 1) + (k + 1)) from (pow_add ..).symm,
      show (k + 1) + (k + 1) = t + 1 by omega, pow_succ, hct, one_mul]
  have hac : (a * c) = c⁻¹ * a := by simp [c, ai, bi, mul_assoc]
  have hae : a * e = e⁻¹ * a := by
    simpa [SemiconjBy, e, inv_pow] using (show SemiconjBy a c c⁻¹ from hac).pow_right (k + 1)
  have hae' : a * e⁻¹ = e * a := by
    calc
      a * e⁻¹ = e * (e⁻¹ * a) * e⁻¹ := by group
      _ = e * a := by rw [← hae]; group
  refine ⟨e, Subgroup.pow_mem _ hck _, ?_⟩
  rw [mul_assoc, hae', ← mul_assoc, he2]
  simp [c, mul_assoc, ← pow_two, ha]

/-- A conjugator in the target lifts if it lies in the image. -/
theorem conjugate_of_image_conjugate (hc : Nat.card π.ker = t) (ho : Odd t)
    {a b k : A} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (he : π k * π a * (π k)⁻¹ = π b) : ∃ e : A, e * a * e⁻¹ = b := by
  have hs : (k * a * k⁻¹) ^ 2 = 1 := by
    rw [pow_two, show k * a * k⁻¹ * (k * a * k⁻¹) = k * (a ^ 2) * k⁻¹ by
      rw [pow_two]; group, ha]
    simp
  obtain ⟨e, _, he'⟩ := conjugate_by_kernel hc ho hs hb (by simpa using he)
  refine ⟨e * k, ?_⟩
  calc
    (e * k) * a * (e * k)⁻¹ = e * (k * a * k⁻¹) * e⁻¹ := by group
    _ = b := he'
end GroupLifting
end Rozman

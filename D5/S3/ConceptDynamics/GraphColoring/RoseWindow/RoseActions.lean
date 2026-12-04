/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseActions
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseCover
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Rozman

open D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination (IsCover)

theorem portAction {n : ℕ} {a s : ZMod n} (e : Equiv.Perm (Vertex n))
    (h : ∀ x i, ∃ j, e (port a s x i) = port a s (e x) j)
    (hi : ∀ x i, ∃ j, e.symm (port a s x i) = port a s (e.symm x) j) :
    e ∈ Aut (rose a s) := by
  intro x y
  constructor
  · rintro ⟨hne, i, hi'⟩
    obtain ⟨j, hj⟩ := hi (e x) i
    refine ⟨fun he => hne (congrArg e he), j, ?_⟩
    rw [hi', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hj
    exact hj.symm
  · rintro ⟨hne, i, rfl⟩
    obtain ⟨j, hj⟩ := h x i
    exact ⟨fun he => hne (e.injective he), j, hj.symm⟩

def rotation {n : ℕ} {a s : ZMod n} (k : ZMod n) : Aut (rose a s) :=
  let turn (c : ZMod n) (x : Vertex n) : Vertex n := (x.1, x.2 + c)
  let e : Equiv.Perm (Vertex n) := ⟨turn k, turn (-k),
      by intro x; simp [turn], by intro x; simp [turn]⟩
  have turnPort (c : ZMod n) (x : Vertex n) (i : Fin 4) :
      turn c (port a s x i) = port a s (turn c x) i := by
    rcases x with ⟨b, x⟩
    cases b <;> fin_cases i <;> simp [turn, port] <;> ring
  ⟨e, portAction e (fun x i => ⟨i, turnPort k x i⟩) (fun x i => ⟨i, turnPort (-k) x i⟩)⟩

@[simp] theorem rotation_apply {n : ℕ} {a s : ZMod n} (k : ZMod n) (x : Vertex n) :
    (rotation (a := a) (s := s) k).val x = (x.1, x.2 + k) := rfl

def fibreRotation {t : ℕ} {a s : ZMod (N t)} (k : ZMod (N t)) :
    FibreAut (rose a s) (project (t := t)) := ⟨rotation k, by
  rintro ⟨b, x⟩ ⟨c, y⟩
  simp [project]⟩

theorem fibreRotation_pow {t : ℕ} {a s : ZMod (N t)} (k : ZMod (N t)) (j : ℕ) :
    (fibreRotation (a := a) (s := s) k) ^ j = fibreRotation ((j : ZMod (N t)) * k) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change x = (x.1, x.2 + 0)
    simp
  | succ j ih =>
    rw [pow_succ, ih]
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (x.1, x.2 + k + ↑j * k) = (x.1, x.2 + (↑(j + 1) : ZMod (N t)) * k)
    simp only [Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
    ring

section Deck
variable {t : ℕ} [NeZero t] {a s : ZMod (N t)}
    (ha : index24 t a = 16) (hs : index24 t s = 19)

noncomputable def roseDescent : FibreAut (rose a s) (project (t := t)) →* Aut (rose (16 : ZMod 24) 19) :=
  descend (project_isCover ha hs)

theorem rotation24_mem_ker : fibreRotation (a := a) (s := s) 24 ∈ (roseDescent ha hs).ker := by
  apply (mem_deck_iff (project_isCover ha hs) _).mpr
  intro x
  change (x.1, index24 t (x.2 + 24)) = (x.1, index24 t x.2)
  rw [map_add, map_ofNat, show (24 : ZMod 24) = 0 by decide, add_zero]

theorem rose_deck_eq_zpowers :
    (roseDescent ha hs).ker = Subgroup.zpowers (fibreRotation 24) := by
  apply le_antisymm _ (Subgroup.zpowers_le.mpr (rotation24_mem_ker ha hs))
  intro g hg
  let x : Vertex (N t) := (false, 0)
  let v := g.val.val x
  have hp := (mem_deck_iff (project_isCover ha hs) g).mp hg x
  change (v.1, index24 t v.2) = (false, index24 t 0) at hp
  have hv : v.2.val % 24 = 0 := by
    have he := congrArg (fun y : Vertex 24 => y.2.val) hp
    simpa only [index24_val, map_zero, ZMod.val_zero] using he
  let j := v.2.val / 24
  have hj : 24 * j = v.2.val := by omega
  have hmem : fibreRotation (a := a) (s := s) 24 ^ j ∈ (roseDescent ha hs).ker :=
    (roseDescent ha hs).ker.pow_mem (rotation24_mem_ker ha hs) _
  have he : (⟨g, hg⟩ : (roseDescent ha hs).ker) = ⟨_, hmem⟩ := by
    apply deck_eq_of_apply_eq (project_isCover ha hs) (rose_connected a s) (x := x)
    change v = ((fibreRotation (a := a) (s := s) 24 ^ j).val.val x)
    rw [fibreRotation_pow]
    change v = (false, 0 + ((j : ZMod (N t)) * 24))
    refine Prod.ext (show v.1 = false from congrArg Prod.fst hp) ?_
    rw [zero_add, mul_comm, ← (show ((24 : ℕ) : ZMod (N t)) = (24 : ZMod (N t)) by rfl),
        ← Nat.cast_mul, hj, ZMod.natCast_zmod_val]
  rw [show g = fibreRotation 24 ^ j from congrArg Subtype.val he]
  exact Subgroup.npow_mem_zpowers _ _

omit [NeZero t] in
theorem rotation24_order : orderOf (fibreRotation (t := t) (a := a) (s := s) 24) = t := by
  have calcDvd (k : ℕ) (h : fibreRotation (t := t) (a := a) (s := s) 24 ^ k = 1) :
      t ∣ k := by
    rw [fibreRotation_pow] at h
    have hk := congrArg (fun g : FibreAut (rose a s) project => (g.val.val (false, 0)).2) h
    change (0 : ZMod (N t)) + ↑k * 24 = 0 at hk
    rw [zero_add, ← (show ((24 : ℕ) : ZMod (N t)) = (24 : ZMod (N t)) by rfl), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hk
    apply Nat.dvd_of_mul_dvd_mul_right (k := 24) (by decide)
    simpa [N, mul_comm] using hk
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [fibreRotation_pow, mul_comm, ← (show ((24 : ℕ) : ZMod (N t)) = (24 : ZMod (N t)) by rfl),
      ← Nat.cast_mul, show 24 * t = N t from rfl, ZMod.natCast_self]
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (x.1, x.2 + 0) = x
    simp
  · exact calcDvd _ (pow_orderOf_eq_one _)

theorem rose_deck_card : Nat.card (roseDescent ha hs).ker = t := by
  rw [rose_deck_eq_zpowers, Nat.card_zpowers, rotation24_order]

end Deck
end Rozman

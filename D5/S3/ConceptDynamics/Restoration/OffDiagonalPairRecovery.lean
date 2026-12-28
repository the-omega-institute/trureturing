/- GID: D5/S3/ConceptDynamics/Restoration/OffDiagonalPairRecovery
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Restoration/OffDiagonalPairRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Characterize two distinct uniquely recoverable labels for ordered pairs of distinct positions. -/

import Mathlib.Data.Set.Pairwise.Basic

/-! An observation of the second label can recover two different first labels
only when the admissible first positions are exactly two singleton fibers. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery

universe u v

variable {U : Type u} {L : Type v}

/-- The first position must lie in the designated set. The second can be anywhere
in the carrier, provided it is distinct from the first and carries an allowed label. -/
def Legal (D : Set U) (g : U → L) (forbidden : L) (y z : U) : Prop :=
  y ∈ D ∧ y ≠ z ∧ g z ≠ forbidden

/-- The first label under `f` is globally constant on legal pairs, and the
observed second label under `g` determines the first label under `g`. -/
def Recoverable (D : Set U) (f g : U → L) (forbidden : L) (y z : U) : Prop :=
  Legal D g forbidden y z ∧ ∀ y' z', Legal D g forbidden y' z' →
    f y' = f y ∧ (g z' = g z → g y' = g y)

/-- The two permitted first positions have one common label under `f` and
distinct allowed labels under `g`, each occurring only once in the carrier. -/
def PairStructure (D : Set U) (f g : U → L) (forbidden : L) (r s : U) : Prop :=
  D = {r, s} ∧ f r = f s ∧ g r ≠ g s ∧
    g r ≠ forbidden ∧ g s ≠ forbidden ∧
    (∀ a, g a = g r → a = r) ∧ (∀ a, g a = g s → a = s)

private theorem exchange {D : Set U} {f g : U → L} {forbidden : L} {r z s w : U}
    (h : Recoverable D f g forbidden r z) (h' : Recoverable D f g forbidden s w)
    (hne : g r ≠ g s) : z = s := by
  by_contra hz
  exact hne ((h.2 s z ⟨h'.1.1, Ne.symm hz, h.1.2.2⟩).2 rfl).symm

private theorem singleton_partner {D : Set U} {f g : U → L} {forbidden : L} {r s : U}
    (h : Recoverable D f g forbidden r s) (hs : s ∈ D) (hne : g r ≠ g s) :
    ∀ x, g x = g s → x = s := by
  intro x hx
  by_contra hn
  have hl : Legal D g forbidden s x := ⟨hs, Ne.symm hn, hx ▸ h.1.2.2⟩
  exact hne ((h.2 s x hl).2 hx).symm

private theorem recover_from_structure {D : Set U} {f g : U → L}
    {forbidden : L} {r s : U} (h : PairStructure D f g forbidden r s) :
    Recoverable D f g forbidden r s := by
  obtain ⟨rfl, hf, hg, _, hs, _, hsingle⟩ := h
  refine ⟨⟨by simp, fun h => hg (congrArg g h), hs⟩, ?_⟩
  intro y z hl
  have hy : y = r ∨ y = s := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hl.1
  constructor
  · rcases hy with rfl | rfl
    · rfl
    · exact hf.symm
  · intro hz
    obtain rfl := hsingle z hz
    exact congrArg g (hy.resolve_right hl.2.1)

private theorem reverse_structure {D : Set U} {f g : U → L}
    {forbidden : L} {r s : U} (h : PairStructure D f g forbidden r s) :
    PairStructure D f g forbidden s r := by
  obtain ⟨hD, hf, hg, hr, hs, hfr, hfs⟩ := h
  exact ⟨by rw [hD, Set.pair_comm], hf.symm, hg.symm, hs, hr, hfs, hfr⟩

private theorem recoverable_pairs {D : Set U} {f g : U → L}
    {forbidden : L} {r s : U} (h : PairStructure D f g forbidden r s) (y z : U) :
    Recoverable D f g forbidden y z ↔ (y = r ∧ z = s) ∨ (y = s ∧ z = r) := by
  have hrs := recover_from_structure h
  have hsr := recover_from_structure (reverse_structure h)
  constructor
  · intro hyz
    have hy := hyz.1.1
    rw [h.1] at hy
    rcases (show y = r ∨ y = s by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy)
      with rfl | rfl
    · exact Or.inl ⟨rfl, exchange hyz hsr h.2.2.1⟩
    · exact Or.inr ⟨rfl, exchange hyz hrs h.2.2.1.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hrs
    · exact hsr

/-- Two recoverable pairs with different first labels under `g` are precisely
the two opposite orderings of the two-point configuration. In that case no
other pair is recoverable. -/
theorem two_readouts_iff (D : Set U) (f g : U → L) (forbidden : L) (r z s w : U) :
    (Recoverable D f g forbidden r z ∧ Recoverable D f g forbidden s w ∧ g r ≠ g s) ↔
      (PairStructure D f g forbidden r s ∧ z = s ∧ w = r ∧
        ∀ y x, Recoverable D f g forbidden y x ↔
          (y = r ∧ x = s) ∨ (y = s ∧ x = r)) := by
  classical
  constructor
  · rintro ⟨hr, hs, hne⟩
    have hz := exchange hr hs hne
    have hw := exchange hs hr hne.symm
    subst z
    subst w
    have hD : D = {r, s} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases hxr : x = r
        · exact Or.inl hxr
        · right
          by_contra hxs
          have er := (hr.2 x s ⟨hx, hxs, hr.1.2.2⟩).2 rfl
          have es := (hs.2 x r ⟨hx, hxr, hs.1.2.2⟩).2 rfl
          exact hne (er.symm.trans es)
      · rintro (rfl | rfl)
        · exact hr.1.1
        · exact hs.1.1
    have hp : PairStructure D f g forbidden r s :=
      ⟨hD, (hs.2 r s hr.1).1, hne, hs.1.2.2, hr.1.2.2,
        singleton_partner hs hr.1.1 hne.symm, singleton_partner hr hs.1.1 hne⟩
    exact ⟨hp, rfl, rfl, recoverable_pairs hp⟩
  · rintro ⟨h, rfl, rfl, _⟩
    exact ⟨recover_from_structure h, recover_from_structure (reverse_structure h), h.2.2.1⟩

end D5.S3.ConceptDynamics.Restoration.OffDiagonalPairRecovery

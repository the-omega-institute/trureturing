/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFive
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFive
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: An 18-member Ulam anticode outside every two-free-symbol cylinder and radius-one ball. -/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sublists

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin

/-!
The witness is the small example of Sun, Zhao and Ge (arXiv:2612.40620v1).
The two exclusions specialize their lifted-ball condition to `|C| + 2r = 2`
(trureturing #47924).
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFive

abbrev Word := List (Fin 5)

/-- The identity in one-line notation. A valid word is a `List.Perm` of this word. -/
def anchor : Word := List.finRange 5

/-- An ordered common subsequence of exactly `k` letters. -/
def HasCommonSubsequence (k : ℕ) (p q : Word) : Prop :=
  ∃ s ∈ p.sublistsLen k, s ∈ q.sublistsLen k

instance (k : ℕ) (p q : Word) : Decidable (HasCommonSubsequence k p q) := by
  unfold HasCommonSubsequence
  infer_instance

/-- Every ordered triple of distinct symbols is absent from some member. -/
def NoCylinder (F : Finset Word) : Prop :=
  ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ∃ w ∈ F, [a, b, c] ∉ w.sublistsLen 3

instance (F : Finset Word) : Decidable (NoCylinder F) := by
  apply decidable_of_iff
    (∀ a ∈ List.finRange 5, ∀ b ∈ List.finRange 5, ∀ c ∈ List.finRange 5,
      a ≠ b → a ≠ c → b ≠ c → ∃ w ∈ F, [a, b, c] ∉ w.sublistsLen 3)
  constructor
  · intro h a b c
    exact h a (List.mem_finRange a) b (List.mem_finRange b) c (List.mem_finRange c)
  · intro h a _ b _ c _
    exact h a b c

/-- Every permutation center has a member at Ulam distance greater than one. -/
def NoRadiusOneBall (F : Finset Word) : Prop :=
  ∀ center : Word, center.Perm anchor → ∃ w ∈ F, ¬ HasCommonSubsequence 4 center w

instance (F : Finset Word) : Decidable (NoRadiusOneBall F) :=
  decidable_of_iff
    (∀ center ∈ anchor.permutations', ∃ w ∈ F, ¬ HasCommonSubsequence 4 center w)
    (by
      constructor
      · intro h center hcenter
        exact h center ((List.mem_permutations').2 hcenter)
      · intro h center hcenter
        exact h center ((List.mem_permutations').1 hcenter))

/-- A family of permutations of Ulam diameter at most two outside both kinds of container. -/
def Admissible (F : Finset Word) : Prop :=
  (∀ w ∈ F, w.Perm anchor) ∧
    (∀ p ∈ F, ∀ q ∈ F, HasCommonSubsequence 3 p q) ∧
    NoCylinder F ∧ NoRadiusOneBall F

instance (F : Finset Word) : Decidable (Admissible F) := by
  unfold Admissible
  infer_instance

/-- The paper's family with `a,b,c,x,y` encoded as `0,1,2,3,4`.
Each row fixes the first two symbols. The remaining symbol other than
`x,y` goes just before `x`, between `x` and `y`, or after `y`. -/
def paperFamily : Finset Word :=
  ([
    [0, 1, 2, 3, 4], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2],
    [0, 2, 1, 3, 4], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1],
    [1, 0, 2, 3, 4], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2],
    [1, 2, 0, 3, 4], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0],
    [2, 0, 1, 3, 4], [2, 0, 3, 1, 4], [2, 0, 3, 4, 1],
    [2, 1, 0, 3, 4], [2, 1, 3, 0, 4], [2, 1, 3, 4, 0]
  ] : List Word).toFinset

/-- The explicit paper construction has eighteen distinct members and is admissible. -/
theorem result : paperFamily.card = 18 ∧ Admissible paperFamily := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Common relabelling maps the symbols in each word without moving positions. -/
def relabel (e : Equiv.Perm (Fin 5)) : Word ↪ Word :=
  ⟨List.map e, e.injective.list_map⟩

private theorem mem_sublistsLen_relabel (e : Equiv.Perm (Fin 5)) (u w : Word) (k : ℕ) :
    u.map e ∈ (w.map e).sublistsLen k ↔ u ∈ w.sublistsLen k := by
  simp only [List.mem_sublistsLen, List.length_map]
  constructor
  · rintro ⟨h, hk⟩
    obtain ⟨v, hv, huv⟩ := List.sublist_map_iff.mp h
    have heq : u = v := (relabel e).injective huv
    subst v
    exact ⟨hv, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨h.map e, hk⟩

private theorem common_relabel (e : Equiv.Perm (Fin 5)) {k : ℕ} {p q : Word}
    (h : HasCommonSubsequence k p q) : HasCommonSubsequence k (p.map e) (q.map e) := by
  obtain ⟨u, hp, hq⟩ := h
  exact ⟨u.map e, (mem_sublistsLen_relabel e u p k).2 hp,
    (mem_sublistsLen_relabel e u q k).2 hq⟩

/-- Every admissible family has an identity-containing relabelling of the same size. -/
theorem exists_anchored_relabel {F : Finset Word} (hF : Admissible F) :
    ∃ e : Equiv.Perm (Fin 5),
      let G := F.map (relabel e)
      anchor ∈ G ∧ G.card = F.card ∧ Admissible G := by
  obtain ⟨hWords, hPair, hCylinder, hBall⟩ := hF
  obtain ⟨w, hw, _⟩ := hBall anchor (List.Perm.refl anchor)
  have hwPerm := hWords w hw
  have hlen : w.length = 5 := hwPerm.length_eq.trans List.length_finRange
  let readWord : Fin w.length ≃ Fin 5 :=
    List.Nodup.getEquivOfForallMemList w
      (hwPerm.nodup_iff.mpr (List.nodup_finRange 5))
      (fun a => hwPerm.mem_iff.mpr (List.mem_finRange a))
  let e : Equiv.Perm (Fin 5) := readWord.symm.trans (finCongr hlen)
  have hAnchor : w.map e = anchor := by
    unfold anchor
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_finRange] using hlen
    · intro i hi hj
      have hiw : i < w.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map, List.getElem_finRange]
      change finCongr hlen (readWord.symm (readWord ⟨i, hiw⟩)) =
        Fin.cast List.length_finRange ⟨i, hj⟩
      rw [Equiv.symm_apply_apply]
      exact Fin.ext rfl
  refine ⟨e, ?_⟩
  refine ⟨Finset.mem_map.mpr ⟨w, hw, hAnchor⟩, Finset.card_map _, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hmap⟩ := Finset.mem_map.mp hp
    rw [← hmap]
    exact ((hWords q hq).map e).trans (Equiv.Perm.map_finRange_perm e)
  · intro p hp q hq
    obtain ⟨p', hp', hmapP⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', hmapQ⟩ := Finset.mem_map.mp hq
    rw [← hmapP, ← hmapQ]
    exact common_relabel e (hPair p' hp' q' hq')
  · intro a b c hab hac hbc
    obtain ⟨p, hp, hmiss⟩ :=
      hCylinder (e.symm a) (e.symm b) (e.symm c)
        (fun heq => hab (e.symm.injective heq))
        (fun heq => hac (e.symm.injective heq))
        (fun heq => hbc (e.symm.injective heq))
    refine ⟨p.map e, Finset.mem_map_of_mem (relabel e) hp, ?_⟩
    intro hmem
    apply hmiss
    apply (mem_sublistsLen_relabel e [e.symm a, e.symm b, e.symm c] p 3).1
    simpa only [List.map_cons, List.map_nil, Equiv.apply_symm_apply] using hmem
  · intro center hcenter
    have hPerm : (center.map e.symm).Perm anchor :=
      (hcenter.map e.symm).trans (Equiv.Perm.map_finRange_perm e.symm)
    obtain ⟨p, hp, hfar⟩ := hBall (center.map e.symm) hPerm
    refine ⟨p.map e, Finset.mem_map_of_mem (relabel e) hp, ?_⟩
    intro h
    exact hfar (by simpa only [List.map_map, Equiv.symm_comp_self, List.map_id]
      using common_relabel e.symm h)

end D5.S0.Certificates.Combinatorics.UlamAnticodeFive

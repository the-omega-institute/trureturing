/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Group action laws and the unique-representative consumer for trureturing #47924. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveClassification

import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# trureturing #47924

The certificate's `image` acts on permutation families by simultaneous
position reversal and value relabelling. This module proves its action laws,
the word-level relabelling identity, and the final uniqueness consumer. The
bridge from an anchored certificate target to an orbit representative remains
an explicit premise for the independent representative seat.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction

open D5.S0.Certificates.Combinatorics.UlamAnticodeFive
open D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate
open D5.S0.Certificates.Combinatorics.UlamAnticodeFiveClassification

private def position (rev : Bool) : Permutation :=
  if rev then Fin.revPerm else Equiv.refl Symbol

private def act (labels : Permutation) (rev : Bool) (p : Permutation) : Permutation :=
  ((position rev).trans p).trans labels

private theorem image_eq (labels : Permutation) (rev : Bool) (F : Family) :
    image labels rev F = F.image (act labels rev) := by
  unfold image
  apply Finset.image_congr
  intro p _
  cases rev <;> simp [position, act]

private theorem position_trans (r s : Bool) :
    (position s).trans (position r) = position (Bool.xor r s) := by
  have hRev : (Fin.revPerm : Permutation).trans Fin.revPerm = Equiv.refl Symbol := by
    simpa only [Fin.revPerm_symm] using Equiv.symm_trans_self (Fin.revPerm : Permutation)
  cases r <;> cases s <;> simp [position, Bool.xor, hRev]

private theorem act_comp (first second : Permutation) (r s : Bool) (p : Permutation) :
    act second s (act first r p) = act (first.trans second) (Bool.xor r s) p := by
  apply Equiv.ext
  intro x
  have hpos := congrArg (fun e : Permutation => e x) (position_trans r s)
  change position r (position s x) = position (Bool.xor r s) x at hpos
  change second (first (p (position r (position s x)))) =
    second (first (p (position (Bool.xor r s) x)))
  rw [hpos]

theorem image_id (F : Family) : image (Equiv.refl Symbol) false F = F := by
  rw [image_eq]
  calc
    _ = F.image id := by
      apply Finset.image_congr
      intro p _
      apply Equiv.ext
      intro x
      rfl
    _ = F := Finset.image_id

/-- Applying `first` and then `second` uses `first.trans second`.
The position orientation is the XOR of the two Boolean flags. -/
theorem image_comp (first second : Permutation) (r s : Bool) (F : Family) :
    image second s (image first r F) =
      image (first.trans second) (Bool.xor r s) F := by
  simp only [image_eq, Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact act_comp first second r s p

/-- Simultaneous position reversal commutes with a common value relabelling. -/
theorem image_reverse_relabel (labels : Permutation) (rev : Bool) (F : Family) :
    image (Equiv.refl Symbol) rev (image labels false F) =
      image labels false (image (Equiv.refl Symbol) rev F) := by
  simp only [image_comp, Equiv.trans_refl, Equiv.refl_trans,
    Bool.false_xor, Bool.xor_false]

theorem image_inverse (labels : Permutation) (rev : Bool) (F : Family) :
    image labels.symm rev (image labels rev F) = F := by
  rw [image_comp, Equiv.self_trans_symm, Bool.xor_self, image_id]

theorem image_inverse_right (labels : Permutation) (rev : Bool) (F : Family) :
    image labels rev (image labels.symm rev F) = F := by
  simpa only [Equiv.symm_symm] using image_inverse labels.symm rev F

theorem image_card (labels : Permutation) (rev : Bool) (F : Family) :
    (image labels rev F).card = F.card := by
  have hForward : (image labels rev F).card ≤ F.card := by
    rw [image_eq]
    exact Finset.card_image_le
  have hBackward :
      (image labels.symm rev (image labels rev F)).card ≤
        (image labels rev F).card := by
    rw [image_eq labels.symm rev]
    exact Finset.card_image_le
  rw [image_inverse] at hBackward
  exact Nat.le_antisymm hForward hBackward

theorem sameOrbit_refl (F : Family) : SameOrbit F F :=
  ⟨Equiv.refl Symbol, false, image_id F⟩

theorem sameOrbit_symm {F G : Family} (h : SameOrbit F G) : SameOrbit G F := by
  obtain ⟨labels, rev, hImage⟩ := h
  exact ⟨labels.symm, rev, by rw [← hImage, image_inverse]⟩

theorem sameOrbit_trans {F G H : Family}
    (hFG : SameOrbit F G) (hGH : SameOrbit G H) : SameOrbit F H := by
  obtain ⟨first, r, hFirst⟩ := hFG
  obtain ⟨second, s, hSecond⟩ := hGH
  refine ⟨first.trans second, Bool.xor r s, ?_⟩
  calc
    _ = image second s (image first r F) :=
      (image_comp first second r s F).symm
    _ = image second s G := congrArg (image second s) hFirst
    _ = H := hSecond

theorem wordFamily_relabel (labels : Permutation) (F : Family) :
    (image labels false F).map wordEmbedding =
      (F.map wordEmbedding).map (relabel labels) := by
  simp only [Finset.map_eq_image, image, Finset.image_image]
  apply Finset.image_congr
  intro p _
  change word (p.trans labels) = (word p).map (fun a : Symbol => labels a)
  exact List.ofFn_comp' (fun i : Symbol => p i) (fun a : Symbol => labels a)

/-- The independent representative seat discharges this bridge from the
actual anchored rank target to an orbit of one of the three representatives. -/
def TargetOrbitBridge : Prop :=
  ∀ {F : Family} {labels : Permutation},
    anchoredRankFamily ((F.map wordEmbedding).map (relabel labels)) ∈ targets →
      ∃ i : Fin 3, SameOrbit F (representative i)

theorem exists_orbit_of_maximum (hBinding : WordBinding)
    (hBridge : TargetOrbitBridge) {F : Family}
    (hF : Admissible F) (hSize : F.card = 18) :
    ∃ i : Fin 3, SameOrbit F (representative i) := by
  obtain ⟨_, labels, hTarget⟩ :=
    anchored_target_of_admissible hBinding hF (Nat.le_of_eq hSize.symm)
  exact hBridge hTarget

def RepresentativeSeparation : Prop :=
  ∀ (i j : Fin 3), i < j → ∀ (labels : Permutation) (rev : Bool),
    image labels rev (representative i) ≠ representative j

theorem unique_representative_of_maximum (hBinding : WordBinding)
    (hBridge : TargetOrbitBridge) (hSeparate : RepresentativeSeparation)
    {F : Family} (hF : Admissible F) (hSize : F.card = 18) :
    ∃! i : Fin 3, SameOrbit F (representative i) := by
  obtain ⟨i, hi⟩ := exists_orbit_of_maximum hBinding hBridge hF hSize
  refine ⟨i, hi, ?_⟩
  intro j hj
  rcases lt_trichotomy j i with hji | hji | hij
  · obtain ⟨labels, rev, hImage⟩ :=
      sameOrbit_trans (sameOrbit_symm hj) hi
    exact (hSeparate j i hji labels rev hImage).elim
  · exact hji
  · obtain ⟨labels, rev, hImage⟩ :=
      sameOrbit_trans (sameOrbit_symm hi) hj
    exact (hSeparate i j hij labels rev hImage).elim

/-- Consume the upper certificate, three attained representatives, the target
bridge, and ordered-pair separation to obtain the complete `Result`. -/
theorem result_of_orbit_bridge (hBinding : WordBinding)
    (hBridge : TargetOrbitBridge)
    (hAttain : ∀ i : Fin 3,
      Admissible (representative i) ∧ (representative i).card = 18)
    (hSeparate : RepresentativeSeparation) : Result := by
  refine ⟨upper_bound hBinding, hAttain, ?_⟩
  intro F hF hSize
  exact unique_representative_of_maximum hBinding hBridge hSeparate hF hSize

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction

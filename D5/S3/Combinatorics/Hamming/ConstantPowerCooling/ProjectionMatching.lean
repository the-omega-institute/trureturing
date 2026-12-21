/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectionMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectionMatching
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Glue cyclic coordinates along a matching. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors

/-! Simultaneous projection coordinates from Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

abbrev Chart := Equiv.Perm (Fin 7)
abbrev Factor := Fin 7 → Fin 7 → Bool
abbrev Block := Fin 7 × Fin 7

def realizes (f : Chart) (A : Factor) : Prop :=
  ∃ d : Fin 7, d ≠ 0 ∧ ∀ x y, x ≠ y → A x y = stepEdge d (f x) (f y)

def complementary (A B C : Factor) : Prop :=
  ∀ x y, x ≠ y → once (A x y) (B x y) (C x y) = true

set_option maxHeartbeats 6000000 in
private theorem completeChart (A B C : Factor) (f : Chart)
    (h : complementary A B C) (ha : realizes f A) (hb : realizes f B) :
    realizes f C := by
  obtain ⟨a,na,ea⟩ := ha
  obtain ⟨b,nb,eb⟩ := hb
  have hit := h (f.symm 0) (f.symm a) (f.symm.injective.ne (Ne.symm na))
  rw [ea _ _ (f.symm.injective.ne (Ne.symm na)),
    eb _ _ (f.symm.injective.ne (Ne.symm na)), f.apply_symm_apply, f.apply_symm_apply] at hit
  have extStep : ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → ∀ u : Bool,
      once (stepEdge i 0 i) (stepEdge j 0 i) u = true →
        let k := if stepEdge j 0 (2*i) then 4*i else 2*i
        k ≠ 0 ∧ classes i j k := by
    unfold classes
    decide +kernel
  let c := if stepEdge b 0 (2*a) then 4*a else 2*a
  have aux : c ≠ 0 ∧ classes a b c := extStep a b na nb _ hit
  have nc := aux.1
  have t := (tiles_classification 1 2 3 (by unfold tiles; decide +kernel)).2.1 a b c aux.2
  refine ⟨c,nc,fun x y xy => ?_⟩
  have z := h x y xy
  rw [ea x y xy, eb x y xy] at z
  exact (by decide : ∀ p q r s : Bool, once p q r = true → once p q s = true →
    r = s) _ _ _ _ z (t _ _ (f.injective.ne xy))

def incompatible (S : Finset Block) (p : Block → Fin 7) (A : Block → Factor) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, p i = p j → ∀ f, realizes f (A i) → realizes f (A j) → i = j

def matchingOn (S : Finset Block) : Prop :=
  Set.InjOn Prod.fst (↑S : Set Block) ∧ Set.InjOn Prod.snd (↑S : Set Block)

private theorem glue (S : Finset Block) (p : Block → Fin 7)
    (h : Set.InjOn p (↑S : Set Block)) (u : ↥S → Chart) :
    ∃ F : Fin 7 → Chart, ∀ i : ↥S, F (p i.val) = u i := by
  classical
  let q : ↥S → Fin 7 := fun i => p i.val
  have inj : Function.Injective q := fun i j e => Subtype.ext (h i.property j.property e)
  exact ⟨Function.extend q u (fun _ => Equiv.refl _),
    fun i => inj.extend_apply u (fun _ => Equiv.refl _) i⟩

def capacity : Prop :=
  ∀ (S : Finset Block) (A B : Block → Factor) (P : Block → Chart → Chart → Prop),
    incompatible S Prod.fst A → incompatible S Prod.snd B →
    (∀ i ∈ S, ∃ f g, realizes f (A i) ∧ realizes g (B i) ∧ P i f g) →
    ((∃ F G : Fin 7 → Chart, ∀ i ∈ S,
      realizes (F i.1) (A i) ∧ realizes (G i.2) (B i) ∧ P i (F i.1) (G i.2)) ↔
      matchingOn S ∧ S.card ≤ 7)

private theorem bound : capacity := by
  intro S A B P ha hb localCharts
  constructor
  · rintro ⟨F,G,h⟩
    have left : Set.InjOn Prod.fst (↑S : Set Block) := by
      intro i hi j hj e
      exact ha i hi j hj e (F i.1) (h i hi).1 (by rw [e]; exact (h j hj).1)
    have right : Set.InjOn Prod.snd (↑S : Set Block) := by
      intro i hi j hj e
      exact hb i hi j hj e (G i.2) (h i hi).2.1 (by rw [e]; exact (h j hj).2.1)
    refine ⟨⟨left,right⟩,?_⟩
    rw [← Finset.card_image_of_injOn left]
    simpa using (Finset.card_le_univ (S.image Prod.fst))
  · rintro ⟨⟨l,r⟩,_⟩
    choose f g h using fun i : ↥S => localCharts i.val i.property
    obtain ⟨F,u⟩ := glue S Prod.fst l f
    obtain ⟨G,v⟩ := glue S Prod.snd r g
    refine ⟨F,G,fun i hi => ?_⟩
    rw [show F i.1 = f ⟨i,hi⟩ from u ⟨i,hi⟩, show G i.2 = g ⟨i,hi⟩ from v ⟨i,hi⟩]
    exact h ⟨i,hi⟩

theorem projection_matching (A B C : Factor) (f : Chart)
    (h : complementary A B C) (ha : realizes f A) (hb : realizes f B) :
    realizes f C ∧ capacity :=
  ⟨completeChart A B C f h ha hb, bound⟩

end AffineCover
end CPECCBridge.Biplane

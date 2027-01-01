/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Distributional certificates imply finite mixed-arity cut inequalities. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Farkas



/-! Distributional multicontraction certificates imply finite mixed-arity cut inequalities. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

public structure Graph (K A V E : Type) [Zero K] [LE K] where
  b : A → V
  l : E → V
  r : E → V
  w : E → K
  hw : ∀ e, 0 ≤ w e

public def δ {C : Type} (x y : C) : K := if x = y then 0 else 1

public theorem delta_nonneg {C : Type} (x y : C) : 0 ≤ (δ x y : K) := by
  unfold δ
  positivity

variable (g : Graph K A V E) {C : Type} [Fintype C] [Nonempty C]

public def cut (c : V → C) : K := ∑ e, g.w e * δ (c (g.l e)) (c (g.r e))

public def opt (B : A → C) : V → C :=
  if h : ∃ c : V → C, ∀ a, c (g.b a) = B a then
    (exists_min_image (univ.filter fun c : V → C => ∀ a, c (g.b a) = B a) (cut g)
      (by obtain ⟨c, hc⟩ := h; exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)).choose
  else Classical.arbitrary _

public def S (B : A → C) := cut g (opt g B)

omit [IsStrictOrderedRing K] in
public theorem minimum (hb : Function.Injective g.b) (B : A → C) :
    (∀ a, opt g B (g.b a) = B a) ∧
      ∀ c : V → C, (∀ a, c (g.b a) = B a) → S g B ≤ cut g c := by
  have h : ∃ c : V → C, ∀ a, c (g.b a) = B a :=
    ⟨Function.extend g.b B (Classical.arbitrary _), fun a => hb.extend_apply _ _ _⟩
  unfold S opt
  rw [dite_eq_left h]
  generalize_proofs hp
  have q := hp.choose_spec
  exact ⟨(mem_filter.mp q.1).2, fun c hc => q.2 c (mem_filter.mpr ⟨mem_univ _, hc⟩)⟩

public structure Spec (K A : Type) {I J : Type} (X : I → Type) (Y : J → Type)
    [Zero K] [LE K] where
  x : A → ∀ i, X i
  y : A → ∀ j, Y j
  α : I → K
  β : J → K
  ha : ∀ i, 0 ≤ α i
  hb : ∀ j, 0 ≤ β j

public abbrev Cube (X : I → Type) := ∀ i, X i
variable (s : Spec K A X Y)
public def dist (u v : Cube X) := ∑ i, s.α i * δ (u i) (v i)

omit [Fintype A] [Fintype J] [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)] in
public theorem dist_nonneg (u v : Cube X) : 0 ≤ dist s u v :=
  sum_nonneg fun i _ => mul_nonneg (s.ha i) (delta_nonneg _ _)

public def Holds :=
  (∑ j, s.β j * S g (fun a => s.y a j)) ≤ ∑ i, s.α i * S g (fun a => s.x a i)
public def Valid := ∀ {W F : Type} [Fintype W] [Fintype F] (G : Graph K A W F),
  Function.Injective G.b → Holds G s

public abbrev Part (j : J) := {p : Cube X → Y j // ∀ a, p (s.x a) = s.y a j}
public instance (priority := 2000) partFintype (j : J) : Fintype (Part s j) :=
  Fintype.ofFinite _
public abbrev Law := ∀ j, Part s j → K
public def sep (m : Law s) (j : J) (u v : Cube X) :=
  ∑ p : Part s j, m j p * δ (p.val u) (p.val v)
public def IsDistributionalMulticontractionMap (m : Law s) :=
  (∀ j p, 0 ≤ m j p) ∧ (∀ j, ∑ p, m j p = 1) ∧
  ∀ u v, ∑ j, s.β j * sep s m j u v ≤ dist s u v

public def atom {T : Type} (x y : T) : K := if x = y then 1 else 0

public theorem atom_nonneg {T : Type} (x y : T) : 0 ≤ (atom x y : K) := by
  unfold atom; split <;> simp

omit [IsStrictOrderedRing K] [LinearOrder K] in
public theorem atom_sum {T : Type} [Fintype T] (x : T) (f : T → K) :
    ∑ y, atom x y * f y = f x := by simp [atom, ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
public theorem atom_average {Z : Type} [Fintype Z] (a b : Z) (f : Z → K) :
    ∑ z, ((atom a z + atom b z) / 2) * f z = (f a + f b) / 2 := by
  simp only [div_mul_eq_mul_div, add_mul]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, atom_sum]

omit [Fintype J] [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    [IsStrictOrderedRing K] [Fintype A] [Fintype V] [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] in
public theorem exchange (f : V → Cube X) :
    ∑ i, s.α i * cut g (fun v => f v i) = ∑ e, g.w e * dist s (f (g.l e)) (f (g.r e)) :=
  RealContractionMaps.weighted_sum_exchange s.α g.w
    (fun i e => δ (f (g.l e) i) (f (g.r e) i))

public theorem distributional_mcm_sound {m : Law s} (h : IsDistributionalMulticontractionMap s m) :
    Valid s := by
  intro W F _ _ G hb
  let f := fun v i => opt G (fun a => s.x a i) v
  have bd (a : A) : f (G.b a) = s.x a := funext fun _ => (minimum G hb _).1 a
  have bound (j : J) : S G (fun a => s.y a j) ≤
      ∑ e, G.w e * sep s m j (f (G.l e)) (f (G.r e)) := by
    calc
      _ = ∑ p, m j p * S G (fun a => s.y a j) := by rw [← sum_mul, h.2.1, one_mul]
      _ ≤ ∑ p : Part s j, m j p * cut G (fun v => p.val (f v)) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          ((minimum G hb _).2 _ fun a => by rw [bd, p.property]) (h.1 _ _)
      _ = _ := RealContractionMaps.weighted_sum_exchange (m j) G.w
        (fun p e => δ (p.val (f (G.l e))) (p.val (f (G.r e))))
  unfold Holds
  calc
    _ ≤ ∑ j, s.β j * ∑ e, G.w e * sep s m j (f (G.l e)) (f (G.r e)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (s.hb j)
    _ = ∑ e, G.w e * ∑ j, s.β j * sep s m j (f (G.l e)) (f (G.r e)) :=
      RealContractionMaps.weighted_sum_exchange s.β G.w
        (fun j e => sep s m j (f (G.l e)) (f (G.r e)))
    _ ≤ ∑ e, G.w e * dist s (f (G.l e)) (f (G.r e)) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h.2.2 _ _) (G.hw e)
    _ = _ := (exchange G s f).symm

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps

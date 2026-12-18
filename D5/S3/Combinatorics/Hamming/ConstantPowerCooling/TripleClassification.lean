/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ten triples covering each pair twice are unique up to relabelling. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SixRowObstruction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype

/-! Triple classification from Research 23, comment 7828031837. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

/-- Lexicographic pairs of the five nonzero labels. -/
def tripleEdges : Fin 10 → Fin 6 × Fin 6 :=
  ![(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def linkDegrees (x : Fin 10 → ℕ) : Prop :=
  x 0 + x 1 + x 2 + x 3 = 2 ∧
  x 0 + x 4 + x 5 + x 6 = 2 ∧
  x 1 + x 4 + x 7 + x 8 = 2 ∧
  x 2 + x 5 + x 7 + x 9 = 2 ∧
  x 3 + x 6 + x 8 + x 9 = 2

/-- x counts triples containing zero and the indexed edge, y their complements.
The last ten equations count pairs not containing zero. -/
def tripleBalance (x y : Fin 10 → ℕ) : Prop :=
  (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3) + (x 4 + y 4) + (x 5 + y 5) + (x 6 + y 6) + (x 7 + y 7) + (x 8 + y 8) + (x 9 + y 9) = 10 ∧
  linkDegrees x ∧
  x 0 + y 7 + y 8 + y 9 = 2 ∧
  x 1 + y 5 + y 6 + y 9 = 2 ∧
  x 2 + y 4 + y 6 + y 8 = 2 ∧
  x 3 + y 4 + y 5 + y 7 = 2 ∧
  x 4 + y 2 + y 3 + y 9 = 2 ∧
  x 5 + y 1 + y 3 + y 8 = 2 ∧
  x 6 + y 1 + y 2 + y 7 = 2 ∧
  x 7 + y 0 + y 3 + y 6 = 2 ∧
  x 8 + y 0 + y 2 + y 5 = 2 ∧
  x 9 + y 0 + y 1 + y 4 = 2

set_option maxHeartbeats 3000000 in
-- Normalize ten cuts with nine pair equations each.
theorem complementary_triples (x y : Fin 10 → ℕ) (h : tripleBalance x y) :
    ∀ i, x i + y i = 1 := by
  rcases h with ⟨total,⟨h0,h1,h2,h3,h4⟩,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  -- The nine crossing pairs count each mixed triple twice.
  have c0 : x 0 + y 0 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h2) h3) h4) h6) h7) h8) h9) h10) h11
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c1 : x 1 + y 1 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1) h3) h4) h5) h7) h8) h9) h12) h13
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c2 : x 2 + y 2 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1) h2) h4) h5) h6) h8) h10) h12) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c3 : x 3 + y 3 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1) h2) h3) h5) h6) h7) h11) h13) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c4 : x 4 + y 4 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h3) h4) h5) h6) h10) h11) h12) h13
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c5 : x 5 + y 5 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h2) h4) h5) h7) h9) h11) h12) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c6 : x 6 + y 6 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h2) h3) h5) h8) h9) h10) h13) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c7 : x 7 + y 7 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h1) h4) h6) h7) h9) h10) h13) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c8 : x 8 + y 8 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h1) h3) h6) h8) h9) h11) h12) h14
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  have c9 : x 9 + y 9 = 1 := by
    have cross := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h0) h1) h2) h7) h8) h10) h11) h12) h13
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    omega
  simp only [Fin.forall_fin_succ]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,fun i => Fin.elim0 i⟩

private def relabel : Fin 12 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,5,4],
    ![0,1,2,4,5,3],
    ![0,1,2,3,4,5],
    ![0,1,2,5,4,3],
    ![0,1,3,4,5,2],
    ![0,1,3,5,4,2],
    ![0,1,2,4,3,5],
    ![0,1,2,5,3,4],
    ![0,1,3,4,2,5],
    ![0,1,4,5,3,2],
    ![0,1,3,5,2,4],
    ![0,1,4,5,2,3]]

/-- Count columns of the relabelled pattern with exactly the specified support. -/
def tripleFrequency (f : Fin 6 → Fin 6) (i : Fin 10) (side : Bool) : ℕ :=
  ((List.range 10).filter fun j =>
    (List.finRange 6).all fun a =>
      let e := tripleEdges i
      let inside := f a == 0 || f a == e.1 || f a == e.2
      (sixRows[a.val]?.getD 0).testBit (55 - j) == (inside == side)).length

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
-- Check the 1024 binary links against the twelve relabellings.
private theorem binary_links :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 2,
      let x : Fin 10 → ℕ := ![a0.val,a1.val,a2.val,a3.val,a4.val,a5.val,a6.val,a7.val,a8.val,a9.val]
      (x 0 + x 1 + x 2 + x 3 = 2 ∧
       x 0 + x 4 + x 5 + x 6 = 2 ∧
       x 1 + x 4 + x 7 + x 8 = 2 ∧
       x 2 + x 5 + x 7 + x 9 = 2 ∧
       x 3 + x 6 + x 8 + x 9 = 2) →
      ∃ k : Fin 12, ∀ i, x i = tripleFrequency (relabel k) i true := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem table_check : ∀ k : Fin 12,
    (∀ i j, relabel k i = relabel k j → i = j) ∧
    (∀ j, ∃ i, relabel k i = j) ∧
    ∀ i, tripleFrequency (relabel k) i true + tripleFrequency (relabel k) i false = 1 := by
  decide +kernel

theorem triple_classification (x y : Fin 10 → ℕ) (h : tripleBalance x y) :
    ∃ f : Fin 6 → Fin 6, Function.Bijective f ∧
      ∀ i, x i = tripleFrequency f i true ∧ y i = tripleFrequency f i false := by
  have comp := complementary_triples x y h
  let b (i : Fin 10) : Fin 2 := ⟨x i, by have := comp i; omega⟩
  obtain ⟨k,hk⟩ := binary_links (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) h.2.1
  obtain ⟨inj,surj,counts⟩ := table_check k
  refine ⟨relabel k, ⟨fun _ _ => inj _ _,surj⟩, ?_⟩
  have matchX : ∀ i, x i = tripleFrequency (relabel k) i true := by
    simp only [Fin.forall_fin_succ] at hk ⊢
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,_⟩ := hk
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,fun i => Fin.elim0 i⟩
  intro i
  exact ⟨matchX i, Nat.add_left_cancel ((congrArg (fun n => n + y i) (matchX i).symm).trans
    ((comp i).trans (counts i).symm))⟩

end CPECCBridge.Biplane

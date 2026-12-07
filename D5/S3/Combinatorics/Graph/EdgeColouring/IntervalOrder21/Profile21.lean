/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.noColoring35; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.comparison_diff
   digest: Every order-21 span-35 coloring satisfies the normalized integer potential inequalities. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Ring.Int

set_option autoImplicit false

namespace IntervalOrder21

abbrev Idx := Fin 22
def atIndex (i : Nat) : Idx := Fin.ofNat 22 i
def interior : List Idx := (List.range' 1 20).map atIndex
def left (x : Idx) (b : Nat) : Idx := atIndex (x.val - b)
def right (x : Idx) (b : Nat) : Idx := atIndex (x.val + b)
def step (b : Nat) : Nat := max 1 b
def demand (b : Nat) : Int := if b = 0 then 2 else b

/-- The integer inequalities for all cuts and all overlapping windows. -/
structure Profile (z : Fin 22 → Int) (b : Fin 22 → Nat) : Prop where
  concave : ∀ x ∈ interior, 2 * z x - z (left x 1) - z (right x 1) ≤ 2
  triangular : ∀ x ∈ interior,
    2 * z x - z (left x (step (b x))) - z (right x (step (b x))) ≥ demand (b x)
  adjacent : ∀ x ∈ interior, b x ≤ b (left x 1) + 1 ∧ b (left x 1) ≤ b x + 1 ∧
    b x ≤ b (right x 1) + 1 ∧ b (right x 1) ≤ b x + 1
  window : ∀ x ∈ interior, ∀ y ∈ interior, x.val ≤ y.val →
    y.val - x.val < b x + b y →
    z x - z (left x 1) + z y - z (right y 1) ≥
      2 * ((y.val - x.val : Nat) + 1 : Int) -
      min 20 ((y.val - x.val : Nat) + b x + b y - 1 : Nat)

/-- The comparison table scaled by 63. -/
def comparison (x : Nat) : Int :=
  ([0,148,233,297,340,352,405,441,428,432,389,389,432,428,441,405,352,340,297,233,148,0] : List Int)[x]?.getD 0

/-- Scalar endpoint normalization and the width bounds. -/
def InitialBounds (H : Int) (z : Fin 22 → Int) (b : Fin 22 → Nat) : Prop :=
  ∀ x : Fin 22,
    (if x.val = 0 then z x = 0 else if x.val = 1 then z x = 2 else
      if x.val = 20 then z x = 45-H else if x.val = 21 then z x = 42-H else
      (comparison x.val + 3 * (x.val : Int) * (42-H) + 62) / 63 ≤ z x ∧
        z x ≤ 2 * (x.val : Int) - (x.val : Int) * ((x.val : Int)-1) + 35 * ((x.val : Int)-1)) ∧
      b x ≤ min x.val (21-x.val)


open IntervalColoring Finset
open scoped BigOperators

private theorem comparison_diff (x b : Nat) (hx : x ≤ 21) (hb : b ≤ x) (hr : x+b ≤ 21) :
    2*comparison x - comparison (x-b) - comparison (x+b) ≤ 63*(b : Int) := by
  have check : ∀ x : Fin 22, ∀ b : Fin 11,
      b.val ≤ x.val → x.val+b.val ≤ 21 →
      2*comparison x.val - comparison (x.val-b.val) - comparison (x.val+b.val) ≤ 63*(b.val : Int) := by decide
  exact check ⟨x, by omega⟩ ⟨b, by omega⟩ hb hr

private lemma interior_bounds {x : Idx} (hx : x ∈ interior) :
    0 < x.val ∧ x.val < 21 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range'_1.mp hi
  simp [atIndex]
  omega

private lemma index_val (i : Nat) (hi : i < 22) : (atIndex i).val = i := by
  simp [atIndex, Nat.mod_eq_of_lt hi]

private lemma zero_sum {span : Nat} (c : Fin span → Nat) (x : Nat) (hz : ∀ t, c t ≠ x) :
    ∑ t, weight x 1 (c t) = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have h := hz t
  unfold weight
  omega

theorem normalized_profile (G : Coloring 21 35) :
    ∃ H : Int, ∃ z : Fin 22 → Int, ∃ b : Fin 22 → Nat,
      (50 ≤ H ∧ H ≤ 55) ∧ InitialBounds H z b ∧ Profile z b := by
  obtain ⟨c,b,p⟩ := G.exists_refined_cut_profile
  let C := potential c
  let H := C 21
  let z (x : Fin 22) := 2*(x.val : Int)-C x.val
  let w (x : Fin 22) := b x.val
  have cutProfile : IsCutProfile 21 c := by
    refine ⟨p.coords, ?_⟩
    intro x hx hx'
    by_cases hb : b x = 0
    · exact Or.inl (p.zero x hx hx' hb)
    · exact Or.inr ⟨b x, by omega, (p.widths x (by omega)).1,
        (p.widths x (by omega)).2, p.capacity x hx hx' (by omega)⟩
  have pointwise := comparison_pointwise_bound (k := 3) (V := comparison)
    (by decide) (by decide) cutProfile (by decide) (by decide)
    (fun x b hx hb hr => by simpa using comparison_diff x b hx hb hr)
  have ends := potential_endpoints (by decide : 2 ≤ 21) p.coords
  have h0 : C 0 = 0 := ends.1
  have h1 : C 1 = 0 := ends.2.1
  have h20 : C 20 = H-5 := by
    have h := ends.2.2
    change C 21 - C 20 = 5 at h
    dsimp [H]
    omega
  have hleft := pointwise 1 (by decide)
  have hright := pointwise 20 (by decide)
  change (148 : Int) ≤ 3*(1*C 21-21*C 1) at hleft
  change (148 : Int) ≤ 3*(20*C 21-21*C 20) at hright
  have HH : 50 ≤ H ∧ H ≤ 55 := by
    have heq : H = C 21 := rfl
    omega
  refine ⟨H,z,w,HH,?_,?_⟩
  · intro x
    have hx := x.isLt
    have hw := p.widths x.val (by omega)
    refine ⟨?_, by dsimp [w]; omega⟩
    by_cases he0 : x.val = 0
    · simp [he0,z,h0]
    by_cases he1 : x.val = 1
    · simp [he1,z,h1]
    by_cases he20 : x.val = 20
    · simp [he20,z,h20]; omega
    by_cases he21 : x.val = 21
    · simp [he21,z,H]
    simp only [he0,he1,he20,he21,ite_false]
    have hp := pointwise x.val (by omega)
    have hl := potential_lower c x.val (by omega) (fun t => (p.coords t).1)
    change comparison x.val ≤ 3*((x.val : Int)*H-21*C x.val) at hp
    change (x.val : Int)*((x.val : Int)-1)-35*((x.val : Int)-1) ≤ C x.val at hl
    constructor
    · have heq : 63*z x - (comparison x.val + 3*(x.val : Int)*(42-H)) =
        3*((x.val : Int)*H-21*C x.val)-comparison x.val := by
          unfold z; ring
      omega
    · dsimp [z]
      omega
  · refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := interior_bounds hx
      have hx₁ : (left x 1).val = x.val-1 := index_val _ (by omega)
      have hx₂ : (right x 1).val = x.val+1 := index_val _ (by omega)
      have hd := potential_diff c x.val 1 (by omega)
      have hnonneg : 0 ≤ ∑ t, weight x.val 1 (c t) := by
        apply Finset.sum_nonneg
        intro t _
        exact le_max_right _ _
      dsimp only [z]
      rw [hx₁,hx₂,Nat.cast_sub (by omega : 1 ≤ x.val),Nat.cast_add]
      push_cast
      change C (x.val-1)+C (x.val+1)-2*C x.val = _ at hd
      omega
    · intro x hx
      obtain ⟨ha,hb⟩ := interior_bounds hx
      let d := step (w x)
      have hw := p.widths x.val (by omega)
      have hstep : d ≤ x.val ∧ x.val+d ≤ 21 := by
        dsimp [d,step,w]
        omega
      have hx₁ : (left x d).val = x.val-d := index_val _ (by omega)
      have hx₂ : (right x d).val = x.val+d := index_val _ (by omega)
      have hd := potential_diff c x.val d hstep.1
      change C (x.val-d)+C (x.val+d)-2*C x.val = _ at hd
      change 2*z x-z (left x d)-z (right x d) ≥ demand (w x)
      dsimp only [z]
      rw [hx₁,hx₂,Nat.cast_sub hstep.1,Nat.cast_add]
      by_cases hz : b x.val = 0
      · have hd1 : d = 1 := by simp [d,step,w,hz]
        rw [hd1, zero_sum c x.val (p.zero x.val ha hb hz)] at hd
        rw [hd1]
        simp [demand,w,hz] at *
        omega
      · have hpos : 0 < b x.val := by omega
        have hd1 : d = b x.val := by simp [d,step,w, Nat.max_eq_right (by omega : 1 ≤ b x.val)]
        rw [hd1] at hd ⊢
        have hcap := p.capacity x.val ha hb hpos
        simp [demand,w,hz]
        have hh : (b x.val : Int) * (2*(b x.val : Int)-1) =
          2*(b x.val : Int)^2-(b x.val : Int) := by ring
        rw [hh] at hcap
        omega
    · intro x hx
      obtain ⟨ha,hb⟩ := interior_bounds hx
      have hl : (left x 1).val = x.val-1 := index_val _ (by omega)
      have hr : (right x 1).val = x.val+1 := index_val _ (by omega)
      have hp := p.adjacent (x.val-1) (by omega)
      have hq := p.adjacent x.val hb
      rw [show x.val-1+1=x.val by omega] at hp
      dsimp only [w]
      rw [hl,hr]
      omega
    · intro x hx y hy hxy hover
      obtain ⟨ha,hb⟩ := interior_bounds hx
      obtain ⟨hc,hd⟩ := interior_bounds hy
      have hl : (left x 1).val = x.val-1 := index_val _ (by omega)
      have hr : (right y 1).val = y.val+1 := index_val _ (by omega)
      have hwin := p.window x.val y.val ha hxy hd hover
      have hp := potential_window c x.val y.val ha hxy
      change C (x.val-1)-C x.val+C (y.val+1)-C y.val = _ at hp
      dsimp only [z,w]
      rw [hl,hr,Nat.cast_sub (by omega : 1 ≤ x.val),Nat.cast_add]
      omega

end IntervalOrder21

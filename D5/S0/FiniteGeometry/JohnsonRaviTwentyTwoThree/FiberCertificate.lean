/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.check
   digest: Checked joint occupancy constraints for the marked horizontal rows. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate

/-! Checked joint occupancy constraints for the marked horizontal rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open EighteenCertificate SeventeenCertificate
open Finset
open scoped BigOperators

def deficit23 (r : ℕ) : ℕ := 23*r+4*max (r-9) (2*r-27)-r*r

abbrev Occ := ℕ × ℕ × ℕ

private def cert (s r q f : ℕ) (allowed : List Occ) (a b c : Fin 28) : Bool :=
  decide (spread a.val b.val c.val ≤ f →
    let g := spread a.val b.val c.val
    let L := EighteenCertificate.tripleHorizontal s q a b c +
      M (selectProfile s q) (r - tripleResidue a b c) (f-g)
    L ≤ (s-1)*q → L+(23-s)*q+2 ≤ deficit23 r →
    (a.val,b.val,c.val) ∈ allowed)

private def check (s r q f : ℕ) (allowed : List Occ) : Bool :=
  (List.finRange 28).all fun a =>
    (List.range' a.val (min 28 (a.val+f+1)-a.val)).all fun b =>
      (List.range' b (min 28 (a.val+f+1)-b)).all fun c =>
        if hb : b < 28 then
          if hc : c < 28 then cert s r q f allowed a ⟨b,hb⟩ ⟨c,hc⟩
          else false
        else false

private theorem cert_of_check {s r q f : ℕ} {allowed : List Occ}
    (hcheck : check s r q f allowed = true) (a b c : Fin 28)
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
    (hg : spread a.val b.val c.val ≤ f) :
    let L := EighteenCertificate.tripleHorizontal s q a b c +
      M (selectProfile s q) (r - tripleResidue a b c) (f-spread a.val b.val c.val)
    L ≤ (s-1)*q → L+(23-s)*q+2 ≤ deficit23 r →
    (a.val,b.val,c.val) ∈ allowed := by
  have hca : c.val ≤ a.val+f := by unfold spread at hg; omega
  have hb : b.val ∈ List.range' a.val (min 28 (a.val+f+1)-a.val) := by
    rw [List.mem_range']
    refine ⟨b.val-a.val, ?_, by omega⟩
    have := b.isLt
    omega
  have hc : c.val ∈ List.range' b.val (min 28 (a.val+f+1)-b.val) := by
    rw [List.mem_range']
    refine ⟨c.val-b.val, ?_, by omega⟩
    have := c.isLt
    omega
  unfold check at hcheck
  have hh := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hcheck a (List.mem_finRange a)) b.val hb) c.val hc
  simp only [dite_eq_left b.isLt, dite_eq_left c.isLt, cert, decide_eq_true_eq] at hh
  exact hh hg

private theorem checked_0 : check 7 5 4 2 [(0, 0, 0), (1, 1, 3), (27, 27, 27)] = true := by decide +kernel

private theorem checked_1 : check 7 5 4 3 [(0, 0, 0), (0, 2, 3), (27, 27, 27)] = true := by decide +kernel

private theorem checked_2 : check 7 5 4 4 [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 1, 4), (27, 27, 27)] = true := by decide +kernel

private theorem checked_3 : check 7 7 5 2 [(0, 0, 0), (1, 3, 3), (27, 27, 27)] = true := by decide +kernel

private theorem checked_4 : check 7 7 5 4 [(0, 0, 0), (0, 0, 1), (0, 3, 3), (0, 3, 4), (1, 1, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_5 : check 7 7 5 5 [(0, 0, 0), (0, 2, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_6 : check 7 8 5 5 [(0, 0, 0), (0, 3, 5), (1, 1, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_7 : check 7 10 6 5 [(0, 0, 0), (0, 5, 5), (1, 3, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_8 : check 7 10 6 6 [(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)] = true := by decide +kernel

private theorem checked_9 : check 7 11 6 6 [(0, 0, 0), (0, 5, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_10 : check 7 12 6 6 [(0, 0, 0), (0, 6, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_11 : check 9 5 4 3 [(0, 0, 0), (0, 2, 3), (27, 27, 27)] = true := by decide +kernel

private theorem checked_12 : check 9 5 4 4 [(0, 0, 0), (0, 1, 4), (27, 27, 27)] = true := by decide +kernel

private theorem checked_13 : check 9 7 5 4 [(0, 0, 0), (0, 3, 4), (1, 1, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_14 : check 9 7 5 5 [(0, 0, 0), (0, 2, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_15 : check 9 8 5 5 [(0, 0, 0), (1, 1, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_16 : check 9 9 6 6 [(0, 0, 0), (1, 1, 7), (27, 27, 27)] = true := by decide +kernel

private theorem checked_17 : check 9 10 6 5 [(0, 0, 0), (0, 5, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_18 : check 9 10 6 6 [(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)] = true := by decide +kernel

private theorem checked_19 : check 9 11 6 6 [(0, 0, 0), (0, 5, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_20 : check 9 12 6 6 [(0, 0, 0), (0, 6, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_21 : check 9 13 7 7 [(0, 0, 0), (2, 2, 9), (27, 27, 27)] = true := by decide +kernel

private theorem checked_22 : check 11 5 4 4 [(0, 0, 0), (0, 1, 4), (27, 27, 27)] = true := by decide +kernel

private theorem checked_23 : check 11 6 5 5 [(0, 0, 0), (0, 1, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_24 : check 11 7 5 4 [(0, 0, 0), (1, 1, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_25 : check 11 7 5 5 [(0, 0, 0), (0, 2, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_26 : check 11 8 5 5 [(0, 0, 0), (1, 1, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_27 : check 11 9 6 6 [(0, 0, 0), (1, 1, 7), (27, 27, 27)] = true := by decide +kernel

private theorem checked_28 : check 11 10 6 5 [(0, 0, 0), (0, 5, 5), (27, 27, 27)] = true := by decide +kernel

private theorem checked_29 : check 11 10 6 6 [(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)] = true := by decide +kernel

private theorem checked_30 : check 11 10 7 7 [(0, 0, 0), (1, 1, 8), (27, 27, 27)] = true := by decide +kernel

private theorem checked_31 : check 11 11 6 6 [(0, 0, 0), (0, 5, 6), (27, 27, 27)] = true := by decide +kernel

private theorem checked_32 : check 11 11 7 7 [(0, 0, 0), (1, 2, 8), (27, 27, 27)] = true := by decide +kernel

private theorem checked_33 : check 11 11 8 8 [(0, 0, 0), (1, 1, 9), (27, 27, 27)] = true := by decide +kernel

private theorem checked_34 : check 11 12 6 6 [(0, 0, 0), (0, 6, 6), (2, 2, 8), (27, 27, 27)] = true := by decide +kernel

private theorem checked_35 : check 11 12 7 7 [(0, 0, 0), (0, 5, 7), (1, 3, 8), (27, 27, 27)] = true := by decide +kernel

private theorem checked_36 : check 11 12 8 8 [(0, 0, 0), (1, 2, 9), (27, 27, 27)] = true := by decide +kernel

private theorem checked_37 : check 11 13 7 7 [(0, 0, 0), (0, 6, 7), (2, 2, 9), (18, 24, 25), (20, 20, 27), (27, 27, 27)] = true := by decide +kernel

private theorem checked_38 : check 13 5 4 4 [(0, 0, 0), (0, 1, 4), (27, 27, 27)] = true := by decide +kernel

def rows : List (ℕ × ℕ × ℕ × ℕ × List Occ) :=
  [(7,5,4,2,[(0, 0, 0), (1, 1, 3), (27, 27, 27)]),
   (7,5,4,3,[(0, 0, 0), (0, 2, 3), (27, 27, 27)]),
   (7,5,4,4,[(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 1, 4), (27, 27, 27)]),
   (7,7,5,2,[(0, 0, 0), (1, 3, 3), (27, 27, 27)]),
   (7,7,5,4,[(0, 0, 0), (0, 0, 1), (0, 3, 3), (0, 3, 4), (1, 1, 5), (27, 27, 27)]),
   (7,7,5,5,[(0, 0, 0), (0, 2, 5), (27, 27, 27)]),
   (7,8,5,5,[(0, 0, 0), (0, 3, 5), (1, 1, 6), (27, 27, 27)]),
   (7,10,6,5,[(0, 0, 0), (0, 5, 5), (1, 3, 6), (27, 27, 27)]),
   (7,10,6,6,[(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)]),
   (7,11,6,6,[(0, 0, 0), (0, 5, 6), (27, 27, 27)]),
   (7,12,6,6,[(0, 0, 0), (0, 6, 6), (27, 27, 27)]),
   (9,5,4,3,[(0, 0, 0), (0, 2, 3), (27, 27, 27)]),
   (9,5,4,4,[(0, 0, 0), (0, 1, 4), (27, 27, 27)]),
   (9,7,5,4,[(0, 0, 0), (0, 3, 4), (1, 1, 5), (27, 27, 27)]),
   (9,7,5,5,[(0, 0, 0), (0, 2, 5), (27, 27, 27)]),
   (9,8,5,5,[(0, 0, 0), (1, 1, 6), (27, 27, 27)]),
   (9,9,6,6,[(0, 0, 0), (1, 1, 7), (27, 27, 27)]),
   (9,10,6,5,[(0, 0, 0), (0, 5, 5), (27, 27, 27)]),
   (9,10,6,6,[(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)]),
   (9,11,6,6,[(0, 0, 0), (0, 5, 6), (27, 27, 27)]),
   (9,12,6,6,[(0, 0, 0), (0, 6, 6), (27, 27, 27)]),
   (9,13,7,7,[(0, 0, 0), (2, 2, 9), (27, 27, 27)]),
   (11,5,4,4,[(0, 0, 0), (0, 1, 4), (27, 27, 27)]),
   (11,6,5,5,[(0, 0, 0), (0, 1, 5), (27, 27, 27)]),
   (11,7,5,4,[(0, 0, 0), (1, 1, 5), (27, 27, 27)]),
   (11,7,5,5,[(0, 0, 0), (0, 2, 5), (27, 27, 27)]),
   (11,8,5,5,[(0, 0, 0), (1, 1, 6), (27, 27, 27)]),
   (11,9,6,6,[(0, 0, 0), (1, 1, 7), (27, 27, 27)]),
   (11,10,6,5,[(0, 0, 0), (0, 5, 5), (27, 27, 27)]),
   (11,10,6,6,[(0, 0, 0), (0, 4, 6), (1, 2, 7), (27, 27, 27)]),
   (11,10,7,7,[(0, 0, 0), (1, 1, 8), (27, 27, 27)]),
   (11,11,6,6,[(0, 0, 0), (0, 5, 6), (27, 27, 27)]),
   (11,11,7,7,[(0, 0, 0), (1, 2, 8), (27, 27, 27)]),
   (11,11,8,8,[(0, 0, 0), (1, 1, 9), (27, 27, 27)]),
   (11,12,6,6,[(0, 0, 0), (0, 6, 6), (2, 2, 8), (27, 27, 27)]),
   (11,12,7,7,[(0, 0, 0), (0, 5, 7), (1, 3, 8), (27, 27, 27)]),
   (11,12,8,8,[(0, 0, 0), (1, 2, 9), (27, 27, 27)]),
   (11,13,7,7,[(0, 0, 0), (0, 6, 7), (2, 2, 9), (18, 24, 25), (20, 20, 27), (27, 27, 27)]),
   (13,5,4,4,[(0, 0, 0), (0, 1, 4), (27, 27, 27)])]

private theorem check_rows (s r q f : ℕ) (allowed : List Occ)
    (hr : (s,r,q,f,allowed) ∈ rows) (a b c : Fin 28)
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
    (hg : spread a.val b.val c.val ≤ f) :
    let L := EighteenCertificate.tripleHorizontal s q a b c +
      M (selectProfile s q) (r - tripleResidue a b c) (f-spread a.val b.val c.val)
    L ≤ (s-1)*q → L+(23-s)*q+2 ≤ deficit23 r →
    (a.val,b.val,c.val) ∈ allowed := by
  apply cert_of_check _ a b c hab hbc hg
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset EighteenCertificate
open SeventeenCertificate (tripleResidue)
open scoped BigOperators

theorem marked_from_aggregate {ι : Type*} (I : Finset ι) (a b c : ι → Fin 28)
    (s r q f H : ℕ) (allowed : List Occ)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hrow : (s,r,q,f,allowed) ∈ rows)
    (hres : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = (r : ZMod 27))
    (hspread : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hf : f ≤ 8)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ H)
    (hH : H ≤ (s-1)*q)
    (hstrict : H+(23-s)*q+2 ≤ deficit23 r)
    (j : ι) (hj : j ∈ I) (hab : (a j).val ≤ (b j).val) (hbc : (b j).val ≤ (c j).val) :
    ((a j).val,(b j).val,(c j).val) ∈ allowed := by
  classical
  obtain ⟨p, _, hp, hlocal⟩ := profile_of_shiftCount s q hs
  let g := spread (a j).val (b j).val (c j).val
  let J := I.erase j
  have hrestf : (∑ i ∈ J, spread (a i).val (b i).val (c i).val) + g = f :=
    (sum_erase_add _ _ hj).trans hspread
  have hrestr : (∑ i ∈ J, tripleResidue (a i) (b i) (c i)) =
      (r : ZMod 27) - tripleResidue (a j) (b j) (c j) :=
    eq_sub_of_add_eq ((sum_erase_add _ _ hj).trans hres)
  have hrest := M_sum_le J a b c p (by omega)
  rw [hrestr, show (∑ i ∈ J, spread (a i).val (b i).val (c i).val) = f - g by omega] at hrest
  simp only [hlocal] at hrest
  rw [← hp] at hrest
  have hsum := sum_erase_add I (fun i => tripleHorizontal s q (a i) (b i) (c i)) hj
  have hL : tripleHorizontal s q (a j) (b j) (c j) +
        M (selectProfile s q) ((r : ZMod 27) - tripleResidue (a j) (b j) (c j)) (f-g) ≤ H := by
    change (∑ i ∈ J, tripleHorizontal s q (a i) (b i) (c i)) + _ = _ at hsum
    omega
  have hg : g ≤ f := by omega
  dsimp only [g] at hL
  exact check_rows s r q f allowed hrow (a j) (b j) (c j) hab hbc hg
    (hL.trans hH) (by omega)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open EighteenCertificate
open Finset
open scoped BigOperators

private def size (x : Occ) : ℕ := x.1+x.2.1+x.2.2

private def toFin (n : ℕ) : Fin 28 := ⟨n % 28, Nat.mod_lt n (by decide)⟩

private def lower (s q : ℕ) (x : Occ) : ℕ :=
  tripleHorizontal s q (toFin x.1) (toFin x.2.1) (toFin x.2.2)

private def rowCheck : (ℕ × ℕ × ℕ × ℕ × List Occ) → Bool
  | (s,r,q,f,allowed) =>
    if r ≤ 9 then
      decide (min ((s-1)*q) (deficit23 r-2-(23-s)*q) ≤ 52) &&
      allowed.all (fun x => decide (size x = 81 ∨ 3*size x ≤ lower s q x))
    else
      decide (0 < f) && allowed.all (fun x =>
        decide (size x = 0 ∨ size x = 81 ∨
          ((size x = r ∨ r = 13 ∧ size x = 67) ∧ spread x.1 x.2.1 x.2.2 = f)))

private theorem checked : rows.all rowCheck = true := by decide +kernel

theorem large_marked_spread (s r q f : ℕ) (allowed : List Occ)
    (hrow : (s,r,q,f,allowed) ∈ rows) (hr : 9 < r) (x : Occ) (hx : x ∈ allowed) :
    0 < f ∧ (size x = 0 ∨ size x = 81 ∨
      ((size x = r ∨ r = 13 ∧ size x = 67) ∧ spread x.1 x.2.1 x.2.2 = f)) := by
  have h := List.all_eq_true.mp checked _ hrow
  simp only [rowCheck, ite_eq_right (Nat.not_le_of_lt hr), Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, of_decide_eq_true (List.all_eq_true.mp h.2 _ hx)⟩

theorem large_joint_unique {ι : Type*} (I : Finset ι) (occ : ι → Occ)
    (s r q f : ℕ) (allowed : List Occ)
    (hrow : (s,r,q,f,allowed) ∈ rows) (hr : 9 < r) (hr' : r < 14)
    (hocc : ∀ i ∈ I, occ i ∈ allowed)
    (hres : (∑ i ∈ I, (size (occ i) : ZMod 27)) = r)
    (hspread : (∑ i ∈ I, spread (occ i).1 (occ i).2.1 (occ i).2.2) = f) :
    ∃ i ∈ I, (size (occ i) = r ∨ r = 13 ∧ size (occ i) = 67) ∧
      ∀ j ∈ I, j ≠ i → size (occ j) = 0 ∨ size (occ j) = 81 := by
  classical
  obtain ⟨i, hi, hpartial⟩ : ∃ i ∈ I, ¬ (size (occ i) = 0 ∨ size (occ i) = 81) := by
    by_contra! hall
    have hz : (∑ i ∈ I, (size (occ i) : ZMod 27)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rcases hall i hi with h | h <;> rw [h] <;> decide
    have h := congrArg ZMod.val (hres.symm.trans hz)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show r < 27 by omega)] at h
    change r = 0 at h
    omega
  have h := large_marked_spread s r q f allowed hrow hr (occ i) (hocc i hi)
  have hg := h.2.resolve_left (fun he => hpartial (Or.inl he))
  have hdata := hg.resolve_left (fun he => hpartial (Or.inr he))
  refine ⟨i,hi,hdata.1,?_⟩
  intro j hj hji
  let g := fun i => spread (occ i).1 (occ i).2.1 (occ i).2.2
  have hrest := sum_erase_add I g hi
  change (∑ l ∈ I.erase i, g l) + g i = ∑ l ∈ I, g l at hrest
  have hle : g j ≤ ∑ l ∈ I.erase i, g l :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji,hj⟩)
  have hgi : g i = f := hdata.2
  change (∑ l ∈ I, g l) = f at hspread
  have hz : g j = 0 := by omega
  have hjdata := (large_marked_spread s r q f allowed hrow hr (occ j) (hocc j hj)).2
  rcases hjdata with he | he | ⟨_,he⟩
  · exact Or.inl he
  · exact Or.inr he
  · change g j = f at he
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

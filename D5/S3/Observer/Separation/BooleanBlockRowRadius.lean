/- GID: D5/S3/Observer/Separation/BooleanBlockRowRadius
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockRowRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact worst nearest-representation distance for finite Boolean block tables. -/

import D5.S3.Observer.Separation.FixedBlockBoolean
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! Row edits in a full product of Boolean block tables. -/

namespace D5.S3.Observer.Separation.BooleanBlockRowRadius

open Finset Function
open D5.S3.Observer.Separation.FixedBlockBoolean (evaluate Realized active_partition_iff)
open D5.S3.Observer.Separation.CapacitySensitiveSupport (sensitive)
open scoped BigOperators

variable {I J : Type*} {X : I → Type*}

/-- One hidden bit per block and one output bit per outer row and output coordinate. -/
structure Tables (I : Type*) (X : I → Type*) (J : Type*) where
  hidden : ∀ i, X i → Bool
  output : (I → Bool) → J → Bool

/-- The full product readout. -/
def Tables.predict (s : Tables I X J) : (∀ i, X i) → J → Bool :=
  evaluate s.hidden s.output

private def xorAt (d a : I → Bool) : I → Bool := fun i => Bool.xor (d i) (a i)

private theorem xorAt_involutive (d : I → Bool) : Involutive (xorAt d) := by
  intro a
  funext i
  change Bool.xor (d i) (Bool.xor (d i) (a i)) = a i
  cases d i <;> cases a i <;> rfl

private def relabel (s : Tables I X J) (d : I → Bool) : Tables I X J where
  hidden i x := Bool.xor (d i) (s.hidden i x)
  output a := s.output (xorAt d a)

private theorem predict_relabel (s : Tables I X J) (d : I → Bool) :
    (relabel s d).predict = s.predict := by
  funext x
  exact congrArg s.output (xorAt_involutive d (fun i => s.hidden i (x i)))

variable [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]

/-- Hamming distance between every individual row of two representations. -/
def rowDistance (s t : Tables I X J) : ℕ :=
  (∑ i, hammingDist (s.hidden i) (t.hidden i)) +
    ∑ j, hammingDist (fun a => s.output a j) (fun a => t.output a j)

/-- The base row bound before subtracting one. -/
def rowBound (X : I → Type*) (J : Type*) [Fintype J] [∀ i, Fintype (X i)] : ℕ :=
  (∑ i, Fintype.card (X i) / 2) + Fintype.card J * 2 ^ Fintype.card I

private theorem hamming_complement {K : Type*} [Fintype K] (a b : K → Bool) :
    hammingDist a b + hammingDist a (fun k => !b k) = Fintype.card K := by
  classical
  unfold hammingDist
  rw [← Finset.card_univ]
  simpa only [Bool.ne_not, not_not] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) fun k => a k ≠ b k)

private theorem hamming_eq_card {K : Type*} [Fintype K] (a b : K → Bool) :
    hammingDist a b = Fintype.card K ↔ ∀ k, a k ≠ b k := by
  classical
  rw [hammingDist, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
  simp

private theorem hamming_const_le_one {K : Type*} [Fintype K] [DecidableEq K]
    (a : K → Bool) (k : K) (b : Bool) :
    hammingDist a (Function.update a k b) ≤ 1 := by
  unfold hammingDist
  apply (Finset.card_le_card (t := {k}) ?_).trans_eq (Finset.card_singleton k)
  intro j hj
  rw [Finset.mem_singleton]
  by_contra h
  exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne h b a).symm

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem orient (s t : Tables I X J) :
    ∃ t' : Tables I X J, t'.predict = t.predict ∧
      ∀ i, hammingDist (s.hidden i) (t'.hidden i) ≤ Fintype.card (X i) / 2 := by
  let d i := decide (Fintype.card (X i) / 2 < hammingDist (s.hidden i) (t.hidden i))
  refine ⟨relabel t d, predict_relabel t d, fun i => ?_⟩
  by_cases h : Fintype.card (X i) / 2 < hammingDist (s.hidden i) (t.hidden i)
  · have hd := hamming_complement (s.hidden i) (t.hidden i)
    simp only [relabel, d, h, decide_true, Bool.true_xor]
    omega
  · simpa [relabel, d, h] using Nat.le_of_not_gt h

private theorem upper [Nonempty I] [Nonempty J] (s t : Tables I X J) :
    ∃ t' : Tables I X J, t'.predict = t.predict ∧ rowDistance s t' ≤ (Nat.pred (rowBound X J)) := by
  classical
  obtain ⟨r, hp, hh⟩ := orient s t
  let A := ∑ i, Fintype.card (X i) / 2
  let B := Fintype.card J * 2 ^ Fintype.card I
  have hB : 2 ≤ B := by
    have hi : 0 < Fintype.card I := Fintype.card_pos
    have hj : 0 < Fintype.card J := Fintype.card_pos
    have hb : 2 ^ 1 ≤ 2 ^ Fintype.card I := Nat.pow_le_pow_right (by decide) hi
    have hn := Nat.mul_le_mul_right (2 ^ Fintype.card I) hj
    change 1 * 2 ^ Fintype.card I ≤ B at hn
    rw [one_mul] at hn
    exact hb.trans hn
  have hb (q : Tables I X J) : ∑ j, hammingDist (fun a => s.output a j) (fun a => q.output a j) ≤ B := by
    calc
      _ ≤ ∑ _j : J, Fintype.card (I → Bool) :=
        Finset.sum_le_sum fun _ _ => hammingDist_le_card_fintype
      _ = B := by simp [B]
  have ha : ∑ i, hammingDist (s.hidden i) (r.hidden i) ≤ A :=
    Finset.sum_le_sum fun i _ => hh i
  by_cases hR : rowDistance s r ≤ (Nat.pred (rowBound X J))
  · exact ⟨r, hp, hR⟩
  change ¬ ((∑ i, hammingDist (s.hidden i) (r.hidden i)) +
    (∑ j, hammingDist (fun a => s.output a j) (fun a => r.output a j)) ≤ (A + B - 1)) at hR
  have hfull : ∀ a j, s.output a j ≠ r.output a j := by
    have heq : ∑ j, hammingDist (fun a => s.output a j) (fun a => r.output a j) = B := by
      have hbr := hb r
      omega
    have hcol (j : J) : hammingDist (fun a => s.output a j) (fun a => r.output a j) =
        Fintype.card (I → Bool) := by
      by_contra! hj
      have hlt := Finset.sum_lt_sum
        (fun k (_ : k ∈ (Finset.univ : Finset J)) => hammingDist_le_card_fintype
          (x := fun a => s.output a k) (y := fun a => r.output a k))
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne hammingDist_le_card_fintype hj⟩
      simp [← show Fintype.card J * 2 ^ Fintype.card I = B from rfl, heq] at hlt
    exact fun a j => (hamming_eq_card _ _).mp (hcol j) a
  by_cases hc : ∀ a : I → Bool, r.output a = r.output (fun _ => false)
  · let addr : I → Bool := fun _ => false
    let c (i : I) : Bool := decide (Fintype.card (X i) / 2 <
      hammingDist (s.hidden i) (fun _ => false))
    let q' : Tables I X J := ⟨fun i _ => c i, Function.update s.output c (r.output addr)⟩
    have hqp' : q'.predict = r.predict := by
      funext x
      exact (Function.update_self c (r.output addr) s.output).trans (hc _).symm
    have hqo' (j : J) :
        hammingDist (fun a => s.output a j) (fun a => q'.output a j) ≤ 1 := by
      have hupdate : (fun a => q'.output a j) =
          Function.update (fun a => s.output a j) c (r.output addr j) := by
        funext a
        by_cases ha : a = c <;> simp [q', ha]
      rw [hupdate]
      exact hamming_const_le_one _ _ _
    have hco' : ∑ j, hammingDist (fun a => s.output a j) (fun a => q'.output a j) ≤ Fintype.card J := by
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hqo' j)
    have hch' : ∑ i, hammingDist (s.hidden i) (q'.hidden i) ≤ A := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : Fintype.card (X i) / 2 < hammingDist (s.hidden i) (fun _ => false)
      · have hd := hamming_complement (s.hidden i) (fun _ => false)
        change _ + hammingDist (s.hidden i) (fun _ => true) = _ at hd
        simp only [q', c, hi, decide_true]
        omega
      · simpa [q', c, hi] using Nat.le_of_not_gt hi
    have hjB : Fintype.card J < B := by
      have hi : 0 < Fintype.card I := Fintype.card_pos
      have hj : 0 < Fintype.card J := Fintype.card_pos
      have hd : 2 ^ 1 ≤ 2 ^ Fintype.card I := Nat.pow_le_pow_right (by decide) hi
      dsimp [B]
      simpa using (Nat.mul_lt_mul_of_pos_left (show 1 < 2 ^ Fintype.card I by omega) hj)
    refine ⟨q', hqp'.trans hp, ?_⟩
    change (∑ i, _) + (∑ j, _) ≤ A + B - 1
    omega
  · have hn : (sensitive r.output).Nonempty := by
      by_contra! h
      have hs : sensitive r.output ⊆ ∅ := h.le
      have hd :=
        (D5.S3.Observer.Separation.CapacitySensitiveSupport.dependsOn_iff_sensitive_subset
          r.output ∅).mpr hs
      exact hc (fun a => hd (fun k hk => (Set.notMem_empty k hk).elim))
    obtain ⟨i, u, v, huv, hdiff⟩ := hn
    have hne : u ≠ v := fun h => hdiff (congrArg r.output h)
    have hcoord : v i ≠ u i := by
      intro he
      exact hne (funext fun k => if hk : k = i then hk ▸ he.symm else huv k hk)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hdiff
    let d (k : I) := decide (k = i)
    let q := relabel r d
    have hx : xorAt d u = v := by
      funext k
      by_cases h : k = i
      · subst k
        simp [xorAt, d, Bool.eq_not_of_ne hcoord]
      · simp [xorAt, d, h, huv k h]
    have hy : xorAt d v = u := by
      rw [← hx, xorAt_involutive]
    have hm₁ : s.output u j = q.output u j := by
      change s.output u j = r.output (xorAt d u) j
      rw [hx, Bool.eq_not_of_ne (hfull u j), Bool.eq_not_of_ne (Ne.symm hj)]
    have hm₂ : s.output v j = q.output v j := by
      change s.output v j = r.output (xorAt d v) j
      rw [hy, Bool.eq_not_of_ne (hfull v j), Bool.eq_not_of_ne hj]
    have hd₂ : hammingDist (fun a => s.output a j) (fun a => q.output a j) + 2 ≤
        Fintype.card (I → Bool) := by
      have hle : (Finset.univ.filter fun a => s.output a j ≠ q.output a j) ⊆
          ((Finset.univ : Finset (I → Bool)).erase u).erase v := by
        intro a ha
        obtain ⟨_, hbad⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_erase.mpr
        exact ⟨fun h => hbad (h ▸ hm₂),
          Finset.mem_erase.mpr ⟨fun h => hbad (h ▸ hm₁), Finset.mem_univ a⟩⟩
      have he := Finset.card_le_card hle
      have hv : v ∈ (Finset.univ : Finset (I → Bool)).erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ] at he
      have hv' := Finset.card_pos.mpr ⟨v, hv⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hv'
      change hammingDist (fun a => s.output a j) (fun a => q.output a j) ≤
        Fintype.card (I → Bool) - 1 - 1 at he
      change 0 < Fintype.card (I → Bool) - 1 at hv'
      omega
    have hless : (∑ k, hammingDist (fun a => s.output a k) (fun a => q.output a k)) + 2 ≤ B := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset J))
        (f := fun k => hammingDist (fun a => s.output a k) (fun a => q.output a k) +
          if k = j then 2 else 0) (g := fun _ => Fintype.card (I → Bool)) (fun k _ => by
            by_cases hk : k = j
            · subst k
              simpa using hd₂
            · simpa [hk] using
                (hammingDist_le_card_fintype (x := fun a => s.output a k) (y := fun a => q.output a k)))
      simpa [B, Finset.sum_add_distrib] using hs
    have hhalf : hammingDist (s.hidden i) (r.hidden i) = Fintype.card (X i) / 2 := by
      by_contra! hn
      have hs := Finset.sum_lt_sum
        (fun k (_ : k ∈ (Finset.univ : Finset I)) => hh k) ⟨i, Finset.mem_univ i,
          lt_of_le_of_ne (hh i) hn⟩
      have hbr := hb r
      change (∑ k, hammingDist (s.hidden k) (r.hidden k)) < A at hs
      omega
    have hqh : ∑ k, hammingDist (s.hidden k) (q.hidden k) ≤ A + 1 := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I))
        (f := fun k => hammingDist (s.hidden k) (q.hidden k))
        (g := fun k => Fintype.card (X k) / 2 + if k = i then 1 else 0) (fun k _ => by
          by_cases hk : k = i
          · subst k
            have hh' := hamming_complement (s.hidden i) (r.hidden i)
            simp only [q, relabel, d, decide_true, Bool.true_xor, ite_true]
            omega
          · simpa [q, relabel, d, hk] using hh k)
      simpa [A, Finset.sum_add_distrib] using hs
    refine ⟨q, (predict_relabel r d).trans hp, ?_⟩
    change (∑ i, _) + (∑ j, _) ≤ A + B - 1
    omega

private theorem lower [Nonempty I] [Nonempty J] (hsize : ∀ i, 2 ≤ Fintype.card (X i)) :
    ∃ s t : Tables I X J, ∀ r : Tables I X J, r.predict = t.predict →
      (Nat.pred (rowBound X J)) ≤ rowDistance s r := by
  classical
  let j₀ := Classical.arbitrary J
  let zero : I → Bool := fun _ => false
  let s : Tables I X J := ⟨fun _ _ => false, fun _ _ => false⟩
  choose U _ hU using fun i => Finset.exists_subset_card_eq
    (show Fintype.card (X i) / 2 ≤ (Finset.univ : Finset (X i)).card by rw [Finset.card_univ]; omega)
  let b (i : I) (x : X i) := decide (x ∈ U i)
  have hdist (i : I) : hammingDist (s.hidden i) (b i) = Fintype.card (X i) / 2 := by
    have he : (Finset.univ.filter fun x => s.hidden i x ≠ b i x) = U i := by
      ext x
      simp [s, b]
    rw [hammingDist, he, hU]
  have hs (i : I) : Surjective (b i) := by
    have hpos : 0 < (U i).card := by rw [hU]; specialize hsize i; omega
    have hlt : (U i).card < Fintype.card (X i) := by rw [hU]; specialize hsize i; omega
    intro y
    cases y
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ U i := by
        by_contra! h
        rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hlt
        exact (lt_irrefl _ hlt)
      exact ⟨x, by simp [b, hx]⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, by simp [b, hx]⟩
  let out (a : I → Bool) (j : J) := decide (j ≠ j₀ ∨ a ≠ zero)
  let t : Tables I X J := ⟨b, out⟩
  have hsurj : Surjective (fun x : ∀ i, X i => fun i => b i (x i)) := by
    intro a
    choose x hx using fun i => hs i (a i)
    exact ⟨x, funext hx⟩
  have hactive (i : I) : i ∈ sensitive t.predict := by
    obtain ⟨x, hx⟩ := hsurj zero
    obtain ⟨y, hy⟩ := hs i true
    let z := Function.update x i y
    refine ⟨x, z, fun k hk => (Function.update_of_ne hk _ _).symm, ?_⟩
    have hz : (fun k => b k (z k)) ≠ zero := by
      intro h
      have he := congrFun h i
      simp [z, hy, zero] at he
    intro he
    have hj := congrFun he j₀
    change out (fun k => b k (x k)) j₀ = out (fun k => b k (z k)) j₀ at hj
    simp [out, hx, hz] at hj
  refine ⟨s, t, fun r hr => ?_⟩
  have hpartition (i : I) (x y : X i) : r.hidden i x = r.hidden i y ↔ b i x = b i y := by
    have har : i ∈ sensitive (evaluate r.hidden r.output) := by
      change i ∈ sensitive r.predict
      rw [hr]
      exact hactive i
    have h₁ := active_partition_iff r.hidden r.output har x y
    have h₂ := active_partition_iff b out (hactive i) x y
    change evaluate r.hidden r.output = evaluate b out at hr
    rw [← h₁, hr, h₂]
  choose x hx using fun i => hs i false
  let d i := r.hidden i (x i)
  have hd (i : I) (y : X i) : r.hidden i y = Bool.xor (d i) (b i y) := by
    cases hb : b i y
    · have he := (hpartition i y (x i)).mpr (hb.trans (hx i).symm)
      simp [d, he]
    · have hn : r.hidden i y ≠ r.hidden i (x i) :=
        fun he => Ne.symm Bool.false_ne_true (hb.symm.trans (((hpartition i y (x i)).mp he).trans (hx i)))
      simp [d, Bool.eq_not_of_ne hn]
  have hhidden : (∑ i, Fintype.card (X i) / 2) ≤
      ∑ i, hammingDist (s.hidden i) (r.hidden i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show r.hidden i = fun y => Bool.xor (d i) (b i y) from funext (hd i)]
    cases h : d i
    · simpa [h] using (hdist i).ge
    · have hc := hamming_complement (s.hidden i) (b i)
      have hh := hdist i
      simp only [Bool.true_xor]
      omega
  have hout (a : I → Bool) : r.output (xorAt d a) = out a := by
    obtain ⟨y, hy⟩ := hsurj a
    have he := congrFun hr y
    change r.output (fun i => r.hidden i (y i)) = out (fun i => b i (y i)) at he
    simp_rw [hd] at he
    change r.output (xorAt d (fun i => b i (y i))) = out (fun i => b i (y i)) at he
    change (fun i => b i (y i)) = a at hy
    rwa [hy] at he
  have hcol (j : J) :
      hammingDist (fun a => s.output a j) (fun a => r.output a j) =
        Fintype.card (I → Bool) - if j = j₀ then 1 else 0 := by
    let e := xorAt d
    have he : Bijective e := (xorAt_involutive d).bijective
    have hcount : (Finset.univ.filter fun a => false ≠ out a j).card =
        (Finset.univ.filter fun a => s.output a j ≠ r.output a j).card := by
      apply Finset.card_bijective e he
      intro a
      simp [s, e, hout]
    unfold hammingDist
    rw [← hcount]
    by_cases hj : j = j₀
    · subst j
      have hfilter : (Finset.univ.filter fun a => false ≠ out a j₀) =
          (Finset.univ : Finset (I → Bool)).erase zero := by
        ext a
        simp [out]
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp
    · simp [out, hj]
  have houter : (∑ j, hammingDist (fun a => s.output a j) (fun a => r.output a j)) + 1 =
      Fintype.card J * 2 ^ Fintype.card I := by
    have hsum : (∑ j, hammingDist (fun a => s.output a j) (fun a => r.output a j)) +
        (∑ j : J, if j = j₀ then 1 else 0) = ∑ _j : J, Fintype.card (I → Bool) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcol]
      have hp : 0 < Fintype.card (I → Bool) := Fintype.card_pos
      split <;> omega
    simpa using hsum
  unfold rowDistance rowBound
  rw [Nat.pred_eq_sub_one]
  omega

/-- The exact uniform radius expressed by its successor, with an attaining state and target. -/
theorem sharp_radius [Nonempty I] [Nonempty J] (hsize : ∀ i, 2 ≤ Fintype.card (X i)) (k : ℕ) :
    ((∀ (s : Tables I X J) (f : Realized X (J → Bool)),
      ∃ t : Tables I X J, t.predict = f.val ∧ rowDistance s t ≤ k) ↔
      rowBound X J ≤ k + 1) ∧
    ∃ (s : Tables I X J) (f : Realized X (J → Bool)),
      ∀ t : Tables I X J, t.predict = f.val → rowBound X J ≤ rowDistance s t + 1 := by
  obtain ⟨s, t, ht⟩ := lower (J := J) hsize
  simp_rw [Nat.pred_eq_sub_one] at ht
  let f : Realized X (J → Bool) := ⟨t.predict, t.hidden, t.output, rfl⟩
  refine ⟨⟨fun h => ?_, fun hk => ?_⟩, s, f, fun r hr => ?_⟩
  · obtain ⟨r, hr, hd⟩ := h s f
    have hl := ht r hr
    omega
  · rintro s' ⟨f', b, H, h⟩
    obtain ⟨r, hr, hd⟩ := upper s' ⟨b, H⟩
    rw [Nat.pred_eq_sub_one] at hd
    exact ⟨r, hr.trans h, by omega⟩
  · have hl := ht r hr
    omega

end D5.S3.Observer.Separation.BooleanBlockRowRadius

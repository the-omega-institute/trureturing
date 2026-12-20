/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Support
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues02And03.one2_valid
   digest: Encode list supports and certify extensions of independent precolored pairs. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorSurvivorLists
import Mathlib.Data.Nat.Bitwise

/-! Encode list supports and certify extensions of independent precolored pairs. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open SikoraGraphPolynomial (graphPolynomial)
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 32768

abbrev V := Fin 15
abbrev G := representativeConflict 7
abbrev Coloring {C : Type} (L : V → Finset C) : Prop :=
  ∃ x : V → C, (∀ v, x v ∈ L v) ∧ ∀ u v, G.Adj u v → x u ≠ x v

def decode (s : Nat) : Finset V := univ.filter fun v => s.testBit v.val = true

@[simp] theorem mem_decode {s : Nat} {v : V} : v ∈ decode s ↔ s.testBit v.val = true := by
  simp [decode]

def encode (S : Finset V) : Nat := S.fold (· ||| ·) 0 fun v => 2 ^ v.val

@[simp] theorem encode_bit (S : Finset V) (i : Nat) :
    (encode S).testBit i = decide (∃ v ∈ S, (v : Nat) = i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [encode]
  | @insert v S hv ih =>
    rw [encode, Finset.fold_insert hv, ← encode, Nat.testBit_lor, ih, Nat.testBit_two_pow]
    simp [Finset.mem_insert, or_and_right, exists_or]

@[simp] theorem decode_encode (S : Finset V) : decode (encode S) = S := by
  ext v
  rw [mem_decode, encode_bit, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, he⟩ => (Fin.ext he : w = v) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

theorem encode_lt (S : Finset V) : encode S < 32768 := by
  have he : encode S % 2^15 = encode S := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 15
    · simp [hi]
    · simp [hi, show ¬ ∃ v ∈ S, (v : Nat) = i from
        fun ⟨v, _, h⟩ => hi (h ▸ v.isLt)]
  rw [← he]
  exact Nat.mod_lt _ (by decide)

theorem decode_land (a b : Nat) : decode (a &&& b) = decode a ∩ decode b := by
  ext v
  simp

theorem decode_lor (a b : Nat) : decode (a ||| b) = decode a ∪ decode b := by
  ext v
  simp

def submask (a b : Nat) : Bool := (a &&& b) == a

theorem decode_subset {a b : Nat} (h : submask a b = true) : decode a ⊆ decode b := by
  have h' : a &&& b = a := by simpa [submask] using h
  rw [← h', decode_land]
  exact inter_subset_right

theorem submask_encode (s : Nat) (S : Finset V) (hs : s < 32768) :
    submask s (encode S) = true ↔ decode s ⊆ S := by
  simp only [submask, beq_iff_eq]
  constructor
  · intro h
    have he := congrArg decode h
    rw [decode_land, decode_encode] at he
    rw [← he]
    exact inter_subset_right
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 15
    · cases hb : s.testBit i
      · simp [hb]
      · have hv := h (mem_decode.mpr hb : (⟨i, hi⟩ : V) ∈ decode s)
        have hv' : (encode S).testBit i = true := by rw [encode_bit, decide_eq_true_eq]; exact ⟨⟨i, hi⟩, hv, rfl⟩
        simp [hb, hv']
    · have hb : s.testBit i = false :=
        Nat.testBit_eq_false_of_lt (by
          exact hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ i)))
      simp [hb]

abbrev F := ZMod 1009
instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def matrixGraph {n : Nat} (m : Fin n → Nat)
    (sym : ∀ i j : Fin n, (m i).testBit j.val = true → (m j).testBit i.val = true)
    (loopless : ∀ i : Fin n, (m i).testBit i.val ≠ true) : SimpleGraph (Fin n) where
  Adj i j := (m i).testBit j.val = true
  symm.symm := sym
  loopless := ⟨loopless⟩

instance {n} (m : Fin n → Nat) (sym loopless) :
    DecidableRel (matrixGraph m sym loopless).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

def grid {n : Nat} (e : Fin n → Nat) (i : Fin n) : Finset F :=
  (Finset.range (e i + 1)).image fun k : Nat => (k : F)

theorem coefficientColoring {n : Nat} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (e : Fin n → Nat) (hcard : ∀ i, (grid e i).card = e i + 1)
    (hdeg : (orientedEdges H).card ≤ ∑ i, e i) (hcoeff : verifyCoefficient H (grid e) ≠ 0)
    (L : Fin n → Finset ℚ) (hL : ∀ i, e i < (L i).card) :
    ∃ x : Fin n → ℚ, (∀ i, x i ∈ L i) ∧ ∀ i j, H.Adj i j → x i ≠ x j := by
  let b := Finsupp.equivFunOnFinite.symm e
  have hd : b.degree = ∑ i, e i := by
    rw [Finsupp.degree_apply]
    change b.sum (fun _ k => k) = _
    exact Finsupp.sum_fintype b (fun _ k => k) (fun _ => rfl)
  rw [verifyCoefficient_eq_coeff H _ b hcard (by rwa [hd])] at hcoeff
  exact listColoring_of_zmod_coefficient 1009 H b hcoeff L hL

structure Rule where
  first : Nat
  second : Nat
  forbid : Nat
  forbidBoth : Nat
  deriving Inhabited, Repr

def Rule.fits (r : Rule) (s t : Nat) : Bool :=
  submask r.first s && submask r.second t &&
    ((s ||| t) &&& r.forbid == 0) && ((s &&& t) &&& r.forbidBoth == 0)

def Rule.Valid (r : Rule) : Prop :=
  ∀ (L : V → Finset ℚ) (c d : ℚ), (∀ v, (L v).card = 6) → c ≠ d →
    r.fits (encode (supportOfColor L c)) (encode (supportOfColor L d)) = true →
    Coloring L

private theorem erase_count {s : Finset ℚ} {c d : ℚ} (h : c ≠ d) :
    ((s.erase c).erase d).card =
      s.card - ((decide (c ∈ s)).toNat + (decide (d ∈ s)).toNat) := by
  have hd : d ∈ s.erase c ↔ d ∈ s := by simp [h.symm]
  by_cases hc : c ∈ s <;> by_cases hd' : d ∈ s
  · rw [card_erase_of_mem (hd.mpr hd'), card_erase_of_mem hc]
    simp [hc, hd', Nat.sub_sub]
  · rw [erase_eq_of_notMem (fun hx => hd' (hd.mp hx)), card_erase_of_mem hc]
    simp [hc, hd']
  · rw [card_erase_of_mem (hd.mpr hd'), erase_eq_of_notMem hc]
    simp [hc, hd']
  · rw [erase_eq_of_notMem (fun hx => hd' (hd.mp hx)), erase_eq_of_notMem hc]
    simp [hc, hd']

theorem rule_valid {n : Nat} (r : Rule) (emb : Fin n → V) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (e : Fin n → Nat)
    (hidx : Function.Injective emb)
    (himg : ∀ v, (∃ i, emb i = v) ↔ v ∉ decode r.first ∧ v ∉ decode r.second)
    (hAdj : ∀ i j, H.Adj i j ↔ G.Adj (emb i) (emb j))
    (hf : ∀ u ∈ decode r.first, ∀ v ∈ decode r.first, ¬ G.Adj u v)
    (hs : ∀ u ∈ decode r.second, ∀ v ∈ decode r.second, ¬ G.Adj u v)
    (hsep : Disjoint (decode r.first) (decode r.second))
    (hcap : ∀ i, e i ≤ 5)
    (hforbid : ∀ i, e i = 5 → emb i ∈ decode r.forbid)
    (hboth : ∀ i, e i = 4 → emb i ∈ decode r.forbidBoth)
    (hgrid : ∀ i, (grid e i).card = e i + 1)
    (hdeg : (orientedEdges H).card ≤ ∑ i, e i)
    (hcoeff : verifyCoefficient H (grid e) ≠ 0) : r.Valid := by
  classical
  intro L c d hL hcd hfit
  let S := encode (supportOfColor L c)
  let T := encode (supportOfColor L d)
  change r.fits S T = true at hfit
  simp only [Rule.fits, Bool.and_eq_true, beq_iff_eq] at hfit
  obtain ⟨⟨⟨hS, hT⟩, hF⟩, hB⟩ := hfit
  have hzero : decode 0 = ∅ := by ext v; simp
  have hF' := congrArg decode hF
  have hB' := congrArg decode hB
  simp only [decode_land, decode_lor, S, T, decode_encode, hzero] at hF' hB'
  have hmemC {v} : v ∈ supportOfColor L c ↔ c ∈ L v := by simp [supportOfColor]
  have hmemD {v} : v ∈ supportOfColor L d ↔ d ∈ L v := by simp [supportOfColor]
  have hpreC {v} (hv : v ∈ decode r.first) : c ∈ L v := by
    have h := decode_subset hS hv
    change v ∈ decode (encode (supportOfColor L c)) at h
    rwa [decode_encode, hmemC] at h
  have hpreD {v} (hv : v ∈ decode r.second) : d ∈ L v := by
    have h := decode_subset hT hv
    change v ∈ decode (encode (supportOfColor L d)) at h
    rwa [decode_encode, hmemD] at h
  obtain ⟨z, hz, hp⟩ := coefficientColoring H e hgrid hdeg hcoeff
    (fun i => ((L (emb i)).erase c).erase d) (by
      intro i
      rw [erase_count hcd, hL]
      have ha := hcap i
      by_cases hc : c ∈ L (emb i) <;> by_cases hd : d ∈ L (emb i) <;> simp [hc, hd]
      · have h4 : e i ≠ 4 := fun h => by
          have hh := mem_inter.mpr ⟨mem_inter.mpr ⟨hmemC.mpr hc, hmemD.mpr hd⟩, hboth i h⟩
          rw [hB'] at hh
          exact notMem_empty _ hh
        have h5 : e i ≠ 5 := fun h => by
          have hh := mem_inter.mpr ⟨mem_union_left (supportOfColor L d) (hmemC.mpr hc), hforbid i h⟩
          rw [hF'] at hh
          exact notMem_empty _ hh
        omega
      · have h5 : e i ≠ 5 := fun h => by
          have hh := mem_inter.mpr ⟨mem_union_left (supportOfColor L d) (hmemC.mpr hc), hforbid i h⟩
          rw [hF'] at hh
          exact notMem_empty _ hh
        omega
      · have h5 : e i ≠ 5 := fun h => by
          have hh := mem_inter.mpr ⟨mem_union_right (supportOfColor L c) (hmemD.mpr hd), hforbid i h⟩
          rw [hF'] at hh
          exact notMem_empty _ hh
        omega
      · omega)
  let x (v : V) := if hv : ∃ i, emb i = v then z hv.choose
    else if v ∈ decode r.first then c else d
  have hrem (i) : x (emb i) = z i := by
    unfold x
    have hv : ∃ j, emb j = emb i := ⟨i, rfl⟩
    rw [dite_eq_left hv]
    exact congrArg z (hidx hv.choose_spec)
  have hout {v} (h : ¬ ∃ i, emb i = v) : x v = if v ∈ decode r.first then c else d := by
    simp [x, h]
  have hright {v} (h : ¬ ∃ i, emb i = v) (hv : v ∉ decode r.first) : v ∈ decode r.second :=
    by_contradiction fun hv' => h ((himg v).mpr ⟨hv, hv'⟩)
  have hnot (i) : z i ≠ c ∧ z i ≠ d :=
    ⟨ne_of_mem_erase (mem_of_mem_erase (hz i)), ne_of_mem_erase (hz i)⟩
  refine ⟨x, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ i, emb i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [hrem]
      exact mem_of_mem_erase (mem_of_mem_erase (hz i))
    · rw [hout hv]
      split_ifs with hv'
      · exact hpreC hv'
      · exact hpreD (hright hv hv')
  · intro u v huv
    by_cases hu : ∃ i, emb i = u <;> by_cases hv : ∃ j, emb j = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [hrem, hrem]
      exact hp i j ((hAdj i j).mpr huv)
    · obtain ⟨i, rfl⟩ := hu
      rw [hrem, hout hv]
      split_ifs
      · exact (hnot i).1
      · exact (hnot i).2
    · obtain ⟨j, rfl⟩ := hv
      rw [hout hu, hrem]
      split_ifs
      · exact (hnot j).1.symm
      · exact (hnot j).2.symm
    · rw [hout hu, hout hv]
      by_cases hu' : u ∈ decode r.first <;> by_cases hv' : v ∈ decode r.first <;>
        simp only [if_pos, if_neg, hu', hv']
      · exact (hf u hu' v hv' huv).elim
      · exact hcd
      · exact hcd.symm
      · exact (hs u (hright hu hu') v (hright hv hv') huv).elim

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

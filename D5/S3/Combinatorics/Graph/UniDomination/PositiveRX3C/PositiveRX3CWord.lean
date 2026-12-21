/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CWord
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive RX3 C Word for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveReadout
import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneParser
import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CValidation

set_option autoImplicit false

namespace Foucaud45946.PositiveMachine
open Complexity
open PositiveExactOne (Formula Triple)

def slot (t : Triple) (j : Fin 3) : Nat := ![t.first, t.second, t.third] j

def indexed (g : Formula) (n : Nat) (i : Fin g.length) (j : Fin 3) : Fin (n + 1) :=
  ⟨slot g[i.val] j % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem encode_bounds (g : Formula) :
    g.length ≤ (PositiveExactOne.encode g).length ∧
      PositiveExactOne.Below g ((PositiveExactOne.encode g).length + 1) := by
  induction g with
  | nil => simp [PositiveExactOne.Below]
  | cons t g ih =>
    have he := PositiveExactOne.encode_cons_length t g
    rw [PositiveExactOne.encodeTriple_length] at he
    constructor
    · simp only [List.length_cons]
      have := ih.1
      omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · omega
      · have := ih.2 u hu
        omega

theorem indexed_val (g : Formula) (n : Nat) (hb : PositiveExactOne.Below g (n+1))
    (i : Fin g.length) (j : Fin 3) : (indexed g n i j).val = slot g[i.val] j := by
  apply Nat.mod_eq_of_lt
  have hh := hb g[i.val] (List.getElem_mem i.isLt)
  fin_cases j <;> simp_all [slot]

theorem indexed_satisfiable (g : Formula) (n : Nat) (hb : PositiveExactOne.Below g (n+1)) :
    Positive.Satisfiable (indexed g n) ↔ PositiveExactOne.Satisfiable g := by
  have get (a : SAT.Assignment) (i : Fin g.length) :
      Positive.One (a (slot g[i.val] 0)) (a (slot g[i.val] 1)) (a (slot g[i.val] 2)) ↔
        g[i.val].Holds a := by
    change Positive.One (a g[i.val].first) (a g[i.val].second) (a g[i.val].third) ↔ _
    unfold Positive.One Triple.Holds
    cases a g[i.val].first <;> cases a g[i.val].second <;> cases a g[i.val].third <;> rfl
  constructor
  · rintro ⟨a, ha⟩
    let extend : SAT.Assignment := fun v => if h : v < n+1 then a ⟨v,h⟩ else false
    have atSlot (i : Fin g.length) :
        (fun j => a (indexed g n i j)) = (fun j => extend (slot g[i.val] j)) := by
      funext j
      have e := indexed_val g n hb i j
      have h : slot g[i.val] j < n + 1 := e ▸ (indexed g n i j).isLt
      simp only [extend, dite_eq_left h]
      exact congrArg a (Fin.ext e)
    refine ⟨extend, fun t ht => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have h := ha ⟨i,hi⟩
    change Positive.One ((fun j => a (indexed g n ⟨i,hi⟩ j)) 0)
      ((fun j => a (indexed g n ⟨i,hi⟩ j)) 1) ((fun j => a (indexed g n ⟨i,hi⟩ j)) 2) at h
    rw [atSlot] at h
    exact (get extend ⟨i,hi⟩).mp h
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a v.val, fun i => ?_⟩
    change Positive.One (a (indexed g n i 0).val) (a (indexed g n i 1).val) (a (indexed g n i 2).val)
    simp only [indexed_val g n hb]
    exact (get a i).mpr (ha _ (List.getElem_mem i.isLt))

def noRows (r : Fin 6) : List Nat :=
  ![[0,1,2], [0,1,3], [0,4,5], [1,4,5], [2,3,4], [2,3,5]] r

def noBits : Incidence 2 := fun r c => (noRows r).contains c.val

def noInstance : Instance 2 := ⟨noBits, by decide +kernel⟩

def noWord : Word := noInstance.encode

theorem noWord_outside : ¬ rx3cLanguage noWord := by
  have noCover : ¬ HasExactCover (triples noBits) := by
    intro h
    have ht := (exhaustiveCheck_eq_true _).mpr h
    have hf : exhaustiveCheck (triples noBits) = false := by decide +kernel
    rw [hf] at ht
    contradiction
  rintro ⟨p, I, he, hc⟩
  have same : (⟨2, noInstance⟩ : Σ p, Instance p) = ⟨p,I⟩ :=
    Option.some.inj (noInstance.decode_encode.symm.trans he)
  cases same
  exact noCover hc

def reduce (w : Word) : Word :=
  match PositiveExactOne.decode w with
  | none => noWord
  | some g =>
    if g.all (fun t => decide t.Distinct) then Positive.toRX3CWord (indexed g w.length)
    else noWord

theorem reduce_correct (w : Word) : PositiveExactOne.language w ↔ rx3cLanguage (reduce w) := by
  cases h : PositiveExactOne.decode w with
  | none => simp [PositiveExactOne.language, reduce, h, noWord_outside]
  | some g =>
    have he := (PositiveExactOne.decode_eq_some_iff w g).mp h
    have hw : g.all (fun t => decide t.Distinct) = true ↔ PositiveExactOne.WellFormed g := by
      simp [PositiveExactOne.WellFormed, List.all_eq_true]
    have hb : PositiveExactOne.Below g (w.length+1) := he ▸ (encode_bounds g).2
    by_cases hf : PositiveExactOne.WellFormed g
    · simp [PositiveExactOne.language, reduce, h, hf, hw.mpr hf,
        Positive.toRX3CWord_correct, indexed_satisfiable g w.length hb]
    · have hd : g.all (fun t => decide t.Distinct) = false := Bool.eq_false_iff.mpr (mt hw.mp hf)
      simp [PositiveExactOne.language, reduce, h, hf, hd, noWord_outside]

theorem reduce_length (w : Word) :
    (reduce w).length ≤ 45000 * (w.length + 1)^2 := by
  cases h : PositiveExactOne.decode w with
  | none =>
    have hi : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (by omega)
    have hm := Nat.mul_le_mul_left 45000 hi
    simpa [reduce, h, noWord, Instance.encode] using (show 39 ≤ 45000 * (w.length+1)^2 by omega)
  | some g =>
    have he := (PositiveExactOne.decode_eq_some_iff w g).mp h
    have hm : g.length ≤ w.length := he ▸ (encode_bounds g).1
    simp only [reduce, h]
    split
    · rw [Positive.toRX3CWord_length, Positive.parameter_eq]
      calc
        _ ≤ 70 * (w.length+1) + 1 + (3*(70*(w.length+1)))^2 := by rw [pow_two]; gcongr
        _ ≤ _ := by nlinarith only [Nat.zero_le w.length, Nat.zero_le (w.length^2)]
    · have hi : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (by omega)
      have hm := Nat.mul_le_mul_left 45000 hi
      simpa [noWord, Instance.encode] using (show 39 ≤ 45000 * (w.length+1)^2 by omega)

theorem polyRed_of_time (ht : PolyTime reduce) :
    PolyRed PositiveExactOne.language rx3cLanguage :=
  ⟨reduce, ht, reduce_correct⟩

end Foucaud45946.PositiveMachine

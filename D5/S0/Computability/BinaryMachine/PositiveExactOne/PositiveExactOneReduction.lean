/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneReduction
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Reduction for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneGadgets
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

def normalizeCNF : SAT.CNF → Option (List LiteralTriple)
  | [] => some []
  | c :: f => do
    let t ← normalize c
    let ts ← normalizeCNF f
    pure (t :: ts)

theorem normalizeCNF_some {f : SAT.CNF} :
    (∃ ts, normalizeCNF f = some ts) ↔ ∀ c ∈ f, c ≠ [] ∧ c.length ≤ 3 := by
  induction f with
  | nil => simp [normalizeCNF]
  | cons c f ih =>
    have h₁ := normalize_some (c := c)
    cases hc : normalize c <;> cases hf : normalizeCNF f <;>
      simp_all [normalizeCNF, Option.bind_eq_bind]

theorem normalizeCNF_length {f : SAT.CNF} {ts : List LiteralTriple}
    (h : normalizeCNF f = some ts) : ts.length = f.length := by
  induction f generalizing ts with
  | nil =>
    simp [normalizeCNF] at h
    subst ts
    simp
  | cons c f ih =>
    cases hc : normalize c <;> cases hf : normalizeCNF f <;> simp [normalizeCNF, hc, hf] at h
    subst ts
    simp [ih hf]

theorem normalizeCNF_below {f : SAT.CNF} {ts : List LiteralTriple} {n : Nat}
    (h : normalizeCNF f = some ts) (hn : SAT.variableBound f ≤ n) :
    ∀ t ∈ ts, t.Below n := by
  induction f generalizing ts with
  | nil =>
    simp [normalizeCNF] at h
    subst ts
    simp
  | cons c f ih =>
    cases hc : normalize c <;> cases hf : normalizeCNF f <;> simp [normalizeCNF, hc, hf] at h
    subst ts
    rename_i t ts
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · apply normalize_below hc
      intro l hl
      exact Nat.lt_of_lt_of_le (SAT.literal_lt_variableBound (by simp) hl) hn
    · exact ih hf (Nat.le_trans (Nat.le_max_right ..) hn) u hu

theorem normalizeCNF_eval {f : SAT.CNF} {ts : List LiteralTriple}
    (h : normalizeCNF f = some ts) (a : SAT.Assignment) :
    SAT.evalCNF a f = true ↔ ∀ t ∈ ts, t.eval a = true := by
  induction f generalizing ts with
  | nil =>
    simp [normalizeCNF] at h
    subst ts
    simp
  | cons c f ih =>
    cases hc : normalize c <;> cases hf : normalizeCNF f <;> simp [normalizeCNF, hc, hf] at h
    subst ts
    simp only [SAT.evalCNF_cons, Bool.and_eq_true, List.forall_mem_cons, normalize_eval hc, ih hf]

def clauseBlocks (start : Nat) : List LiteralTriple → Formula
  | [] => []
  | t :: ts => clauseBlock start t ++ clauseBlocks (start + 6) ts

theorem clauseBlocks_length (start : Nat) (ts : List LiteralTriple) :
    (clauseBlocks start ts).length = 4 * ts.length := by
  induction ts generalizing start with
  | nil => rfl
  | cons t ts ih => simp [clauseBlocks, ih]; omega

theorem clauseBlocks_wellFormed {n start : Nat} {ts : List LiteralTriple}
    (hn : clauseBase n ≤ start) (ht : ∀ t ∈ ts, t.Below n) :
    WellFormed (clauseBlocks start ts) := by
  induction ts generalizing start with
  | nil => simp [clauseBlocks, WellFormed]
  | cons t ts ih =>
    intro q hq
    simp only [clauseBlocks, List.mem_append] at hq
    rcases hq with hq | hq
    · exact clauseBlock_wellFormed hn (ht t (by simp)) q hq
    · exact ih (by omega) (fun u hu => ht u (by simp [hu])) q hq

theorem clauseBlocks_below {n start : Nat} {ts : List LiteralTriple}
    (hn : clauseBase n ≤ start) (ht : ∀ t ∈ ts, t.Below n) :
    Below (clauseBlocks start ts) (start + 6 * ts.length) := by
  induction ts generalizing start with
  | nil => simp [clauseBlocks, Below]
  | cons t ts ih =>
    intro q hq
    simp only [clauseBlocks, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨h₁, h₂, h₃⟩ := clauseBlock_below hn (ht t (by simp)) q hq
      simp only [List.length_cons]
      omega
    · have htail := ih (start := start + 6) (by omega) (fun u hu => ht u (by simp [hu])) q hq
      simp only [List.length_cons]
      obtain ⟨h₁, h₂, h₃⟩ := htail
      omega

theorem clauseBlocks_read {a : SAT.Assignment} {n start : Nat} {ts : List LiteralTriple}
    (hr : Representatives a n) (ht : ∀ t ∈ ts, t.Below n)
    (ha : Satisfies a (clauseBlocks start ts)) :
    ∀ t ∈ ts, t.eval (readAssignment a) = true := by
  induction ts generalizing start with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h₁, h₂⟩ := (satisfies_append a _ _).mp ha
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact clauseBlock_read hr (ht u (by simp)) h₁
    · exact ih (fun l hl => ht l (by simp [hl])) h₂ u hu

def writeBlocks (a : SAT.Assignment) (start : Nat) : List LiteralTriple → SAT.Assignment
  | [] => a
  | t :: ts =>
    writeBlocks (writeBlock a start
      (SAT.evalLiteral (readAssignment a) t.first)
      (SAT.evalLiteral (readAssignment a) t.second)
      (SAT.evalLiteral (readAssignment a) t.third)) (start + 6) ts

theorem writeBlocks_preserves (a : SAT.Assignment) (start : Nat) (ts : List LiteralTriple)
    {v : Nat} (hv : v < start) : writeBlocks a start ts v = a v := by
  induction ts generalizing a start with
  | nil => rfl
  | cons t ts ih =>
    rw [writeBlocks, ih _ (start + 6) (by omega : v < start + 6), writeBlock_preserves hv]

theorem readAssignment_congr {a b : SAT.Assignment} {n : Nat}
    (hab : ∀ v < clauseBase n, a v = b v) {v : Nat} (hv : v < n) :
    readAssignment a v = readAssignment b v :=
  hab (positiveRep v) (rep_indices hv).1

theorem representatives_congr {a b : SAT.Assignment} {n : Nat}
    (hab : ∀ v < clauseBase n, a v = b v) (ha : Representatives a n) :
    Representatives b n := by
  intro v hv
  obtain ⟨hp, hm⟩ := rep_indices hv
  rw [← hab _ hm, ← hab _ hp]
  exact ha v hv

theorem literalTriple_eval_congr {a b : SAT.Assignment} {t : LiteralTriple} {n : Nat}
    (hab : ∀ v < n, a v = b v) (ht : t.Below n) : t.eval a = t.eval b := by
  obtain ⟨h₁, h₂, h₃⟩ := ht
  simp [LiteralTriple.eval, SAT.evalLiteral, hab _ h₁, hab _ h₂, hab _ h₃]

theorem clauseBlocks_write {a : SAT.Assignment} {n start : Nat} {ts : List LiteralTriple}
    (hn : clauseBase n ≤ start) (hr : Representatives a n)
    (ht : ∀ t ∈ ts, t.Below n) (he : ∀ t ∈ ts, t.eval (readAssignment a) = true) :
    Satisfies (writeBlocks a start ts) (clauseBlocks start ts) := by
  induction ts generalizing a start with
  | nil => exact satisfies_nil a
  | cons t ts ih =>
    let b := writeBlock a start
      (SAT.evalLiteral (readAssignment a) t.first)
      (SAT.evalLiteral (readAssignment a) t.second)
      (SAT.evalLiteral (readAssignment a) t.third)
    have hb : ∀ v < clauseBase n, a v = b v :=
      fun _ hv => (writeBlock_preserves (Nat.lt_of_lt_of_le hv hn)).symm
    have htb := ht t (by simp)
    have hhead : Satisfies b (clauseBlock start t) :=
      clauseBlock_write hn hr htb (he t (by simp))
    have htail : Satisfies (writeBlocks b (start + 6) ts) (clauseBlocks (start + 6) ts) := by
      refine ih (by omega) (representatives_congr hb hr) (fun u hu => ht u (by simp [hu])) ?_
      intro u hu
      rw [← literalTriple_eval_congr (fun _ h => readAssignment_congr hb h) (ht u (by simp [hu]))]
      exact he u (by simp [hu])
    rw [writeBlocks, clauseBlocks, satisfies_append]
    refine ⟨(satisfies_congr_below (clauseBlock_below hn htb) ?_).mpr hhead, htail⟩
    exact fun _ hv => writeBlocks_preserves b (start + 6) ts hv

def seedAssignment (source : SAT.Assignment) : SAT.Assignment :=
  fun v => if v < 4 then v == 0
    else if (v - 4) % 2 = 0 then source ((v - 4) / 2) else !(source ((v - 4) / 2))

theorem seed_wheel (source : SAT.Assignment) : Satisfies (seedAssignment source) wheel := by
  simp [wheel_iff, seedAssignment]

theorem seed_positive (source : SAT.Assignment) (v : Nat) :
    seedAssignment source (positiveRep v) = source v := by
  simp [seedAssignment, positiveRep, show ¬ 4 + 2 * v < 4 by omega]

theorem seed_negative (source : SAT.Assignment) (v : Nat) :
    seedAssignment source (negativeRep v) = !(source v) := by
  simp [seedAssignment, negativeRep, show ¬ 5 + 2 * v < 4 by omega,
    show ¬ (5 + 2 * v - 4) % 2 = 0 by omega, show (5 + 2 * v - 4) / 2 = v by omega]

theorem seed_representatives (source : SAT.Assignment) (n : Nat) :
    Representatives (seedAssignment source) n :=
  fun v _ => by rw [seed_negative, seed_positive]

def build (n : Nat) (ts : List LiteralTriple) : Formula :=
  wheel ++ repClauses n ++ clauseBlocks (clauseBase n) ts

theorem build_length (n : Nat) (ts : List LiteralTriple) :
    (build n ts).length = 3 + n + 4 * ts.length := by
  simp [build, wheel, repClauses_length, clauseBlocks_length]
  omega

theorem build_wellFormed {n : Nat} {ts : List LiteralTriple}
    (ht : ∀ t ∈ ts, t.Below n) : WellFormed (build n ts) := by
  intro t ht'
  simp only [build, List.mem_append] at ht'
  rcases ht' with (ht' | ht') | ht'
  · exact wheel_wellFormed t ht'
  · exact repClauses_wellFormed n t ht'
  · exact clauseBlocks_wellFormed (Nat.le_refl _) ht t ht'

theorem build_below {n : Nat} {ts : List LiteralTriple} (ht : ∀ t ∈ ts, t.Below n) :
    Below (build n ts) (clauseBase n + 6 * ts.length) := by
  intro t ht'
  simp only [build, List.mem_append] at ht'
  rcases ht' with (ht' | ht') | ht'
  · obtain ⟨h₁, h₂, h₃⟩ := wheel_below t ht'
    simp only [clauseBase]
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := repClauses_below n t ht'
    omega
  · exact clauseBlocks_below (Nat.le_refl _) ht t ht'

theorem build_read {a : SAT.Assignment} {n : Nat} {ts : List LiteralTriple}
    (ht : ∀ t ∈ ts, t.Below n) (ha : Satisfies a (build n ts)) :
    ∀ t ∈ ts, t.eval (readAssignment a) = true := by
  simp only [build, satisfies_append] at ha
  obtain ⟨⟨hw, hr⟩, hc⟩ := ha
  exact clauseBlocks_read ((repClauses_iff a n ((wheel_iff a).mp hw).2.1).mp hr) ht hc

def liftAssignment (source : SAT.Assignment) (n : Nat) (ts : List LiteralTriple) :
    SAT.Assignment := writeBlocks (seedAssignment source) (clauseBase n) ts

theorem liftAssignment_read (source : SAT.Assignment) (n : Nat) (ts : List LiteralTriple)
    {v : Nat} (hv : v < n) : readAssignment (liftAssignment source n ts) v = source v := by
  exact (writeBlocks_preserves _ _ _ (rep_indices hv).1).trans (seed_positive source v)

theorem build_lift {source : SAT.Assignment} {n : Nat} {ts : List LiteralTriple}
    (ht : ∀ t ∈ ts, t.Below n) (ha : ∀ t ∈ ts, t.eval source = true) :
    Satisfies (liftAssignment source n ts) (build n ts) := by
  have hw := seed_wheel source
  have hr := seed_representatives source n
  have hp (v : Nat) (hv : v < clauseBase n) :
      liftAssignment source n ts v = seedAssignment source v :=
    writeBlocks_preserves _ _ _ hv
  rw [build, satisfies_append, satisfies_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (satisfies_congr_below wheel_below (fun v hv => hp v ?_)).mpr hw
    simp only [clauseBase]
    omega
  · refine (satisfies_congr_below (repClauses_below n) hp).mpr ?_
    exact (repClauses_iff _ _ ((wheel_iff _).mp hw).2.1).mpr hr
  · refine clauseBlocks_write (Nat.le_refl _) hr ht ?_
    intro t hm
    rw [literalTriple_eval_congr (a := readAssignment (seedAssignment source))
      (fun v _ => seed_positive source v) (ht t hm)]
    exact ha t hm

/-- Explicit forward and backward witnesses for the normalized positive formula. -/
theorem build_correct {f : SAT.CNF} {ts : List LiteralTriple} {n : Nat}
    (h : normalizeCNF f = some ts) (hn : SAT.variableBound f ≤ n) :
    (∀ a : SAT.Assignment, SAT.evalCNF a f = true →
      Satisfies (liftAssignment a n ts) (build n ts)) ∧
    (∀ a : SAT.Assignment, Satisfies a (build n ts) →
      SAT.evalCNF (readAssignment a) f = true) := by
  have hb := normalizeCNF_below h hn
  exact ⟨fun _ ha => build_lift hb ((normalizeCNF_eval h _).mp ha),
    fun _ ha => (normalizeCNF_eval h _).mpr (build_read hb ha)⟩

theorem build_satisfiable_iff {f : SAT.CNF} {ts : List LiteralTriple} {n : Nat}
    (h : normalizeCNF f = some ts) (hn : SAT.variableBound f ≤ n) :
    SAT.Satisfiable f ↔ Satisfiable (build n ts) := by
  obtain ⟨hf, hb⟩ := build_correct h hn
  exact ⟨fun ⟨a, ha⟩ => ⟨_, hf a ha⟩, fun ⟨a, ha⟩ => ⟨_, hb a ha⟩⟩

end Foucaud45946.PositiveExactOne

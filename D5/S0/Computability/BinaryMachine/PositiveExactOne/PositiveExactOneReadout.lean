import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneWords
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

theorem repClauses_succ (n : Nat) : repClauses (n + 1) = repClauses n ++ [repClause n] := by
  simp [repClauses, List.range_succ]

theorem clauseBlocks_append (start : Nat) (before after : List LiteralTriple) :
    clauseBlocks start (before ++ after) =
      clauseBlocks start before ++ clauseBlocks (start + 6 * before.length) after := by
  induction before generalizing start with
  | nil => simp [clauseBlocks]
  | cons t ts ih =>
    have hl : start + 6 + 6 * ts.length = start + 6 * (t :: ts).length := by
      simp only [List.length_cons]
      omega
    simp only [List.cons_append, clauseBlocks, ih, List.append_assoc, hl]

theorem clauseBlocks_blockAt {start i : Nat} {ts : List LiteralTriple} {t : LiteralTriple}
    (h : ts[i]? = some t) :
    ((clauseBlocks start ts).drop (4 * i)).take 4 = clauseBlock (start + 6 * i) t := by
  induction ts generalizing start i with
  | nil => simp at h
  | cons a ts ih =>
    cases i with
    | zero =>
      have ht : a = t := by simpa using h
      subst t
      rw [show 4 * 0 = 0 by rfl, List.drop_zero, clauseBlocks,
        ← clauseBlock_length start a, List.take_left]
      rfl
    | succ i =>
      have hi : (4 * (i + 1)) = (clauseBlock start a).length + 4 * i := by
        simp only [clauseBlock_length]
        omega
      have hj : start + 6 + 6 * i = start + 6 * (i + 1) := by omega
      rw [hi, clauseBlocks, ← List.drop_drop, List.drop_left, ih (by simpa using h), hj]

theorem build_blockAt {n i : Nat} {ts : List LiteralTriple} {t : LiteralTriple}
    (h : ts[i]? = some t) :
    ((build n ts).drop (3 + n + 4 * i)).take 4 = clauseBlock (clauseBase n + 6 * i) t := by
  have hlen : (wheel ++ repClauses n).length = 3 + n := by
    simp only [List.length_append, repClauses_length, wheel]
    rfl
  rw [build, ← hlen, ← List.drop_drop, List.drop_left]
  exact clauseBlocks_blockAt h

theorem build_repAt {n v : Nat} {ts : List LiteralTriple} (h : v < n) :
    (build n ts)[3 + v]? = some (repClause v) := by
  have hread : (repClauses n)[v]? = some (repClause v) := by
    rw [repClauses, List.getElem?_map]
    simp [h]
  have hlen : (wheel ++ repClauses n).length = 3 + n := by
    simp only [List.length_append, repClauses_length, wheel]
    rfl
  rw [build, List.getElem?_append_left (by rw [hlen]; omega)]
  rw [List.getElem?_append_right (show wheel.length ≤ 3 + v by change 3 ≤ 3 + v; omega)]
  simpa [show 3 + v - wheel.length = v by change 3 + v - 3 = v; omega] using hread

def Uses (g : Formula) (v : Nat) : Prop := ∃ t ∈ g, v ∈ t.vars

theorem clauseBlock_uses_fresh (start : Nat) (t : LiteralTriple) (k : Nat) (hk : k < 6) :
    Uses (clauseBlock start t) (start + k) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨start, start + 1, start + 2⟩, by simp [clauseBlock], by simp [Triple.vars]⟩
  · exact ⟨⟨start, start + 1, start + 2⟩, by simp [clauseBlock], by simp [Triple.vars]⟩
  · exact ⟨⟨start, start + 1, start + 2⟩, by simp [clauseBlock], by simp [Triple.vars]⟩
  · exact ⟨⟨start, complementRep t.first, start + 3⟩,
      by simp [clauseBlock], by simp [Triple.vars]⟩
  · exact ⟨⟨start + 1, complementRep t.second, start + 4⟩,
      by simp [clauseBlock], by simp [Triple.vars]⟩
  · exact ⟨⟨start + 2, complementRep t.third, start + 5⟩,
      by simp [clauseBlock], by simp [Triple.vars]⟩

theorem clauseBlocks_uses_fresh (start : Nat) (ts : List LiteralTriple) (v : Nat)
    (hv₁ : start ≤ v) (hv₂ : v < start + 6 * ts.length) : Uses (clauseBlocks start ts) v := by
  induction ts generalizing start with
  | nil => simp at hv₂; omega
  | cons t ts ih =>
    by_cases h : v < start + 6
    · have hh := clauseBlock_uses_fresh start t (v - start) (by omega)
      rw [show start + (v - start) = v by omega] at hh
      obtain ⟨q, hq, hqv⟩ := hh
      exact ⟨q, by simp [clauseBlocks, hq], hqv⟩
    · obtain ⟨q, hq, hqv⟩ := ih (start + 6) (by omega) (by simp only [List.length_cons] at hv₂; omega)
      exact ⟨q, by simp [clauseBlocks, hq], hqv⟩

theorem wheel_uses (v : Nat) (h : v < 4) : Uses wheel v := by
  have h' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h' with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, 1, 2⟩, by simp [wheel], by simp [Triple.vars]⟩
  · exact ⟨⟨0, 1, 2⟩, by simp [wheel], by simp [Triple.vars]⟩
  · exact ⟨⟨0, 1, 2⟩, by simp [wheel], by simp [Triple.vars]⟩
  · exact ⟨⟨0, 2, 3⟩, by simp [wheel], by simp [Triple.vars]⟩

theorem repClauses_uses (n v : Nat) (hv₁ : 4 ≤ v) (hv₂ : v < clauseBase n) :
    Uses (repClauses n) v := by
  let u := (v - 4) / 2
  have hu : u < n := by simp only [u, clauseBase] at *; omega
  refine ⟨repClause u, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  · simp only [repClause, Triple.vars, List.mem_cons, List.not_mem_nil, or_false,
      positiveRep, negativeRep]
    simp only [u]
    omega

theorem build_uses_iff {n : Nat} {ts : List LiteralTriple}
    (ht : ∀ t ∈ ts, t.Below n) (v : Nat) :
    Uses (build n ts) v ↔ v < clauseBase n + 6 * ts.length := by
  constructor
  · rintro ⟨t, hm, hv⟩
    obtain ⟨h₁, h₂, h₃⟩ := build_below ht t hm
    simp only [Triple.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro hv
    have huse {g : Formula} (hg : Uses g v)
        (hin : ∀ t ∈ g, t ∈ build n ts) : Uses (build n ts) v := by
      obtain ⟨t, hm, hv⟩ := hg
      exact ⟨t, hin t hm, hv⟩
    by_cases hw : v < 4
    · exact huse (wheel_uses v hw) (fun t hm => by simp [build, hm])
    by_cases hr : v < clauseBase n
    · exact huse (repClauses_uses n v (by omega) hr) (fun t hm => by simp [build, hm])
    · exact huse (clauseBlocks_uses_fresh _ _ v (by omega) hv) (fun t hm => by simp [build, hm])

theorem noFormula_uses_iff (v : Nat) : Uses noFormula v ↔ v < 4 := by
  constructor
  · rintro ⟨t, hm, hv⟩
    obtain ⟨h₁, h₂, h₃⟩ := noFormula_below t hm
    simp only [Triple.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro h
    obtain ⟨t, hm, hv⟩ := wheel_uses v h
    exact ⟨t, by simp [noFormula, hm], hv⟩

/-- All declared indices occur. This gives a finite carrier for downstream regularization. -/
def variableCount (word : Word) : Nat :=
  match SAT.decode word with
  | none => 4
  | some f => match normalizeCNF f with
    | none => 4
    | some ts => clauseBase word.length + 6 * ts.length

theorem reduceFormula_uses_iff (word : Word) (v : Nat) :
    Uses (reduceFormula word) v ↔ v < variableCount word := by
  cases h : SAT.decode word with
  | none => simpa [reduceFormula, variableCount, h] using noFormula_uses_iff v
  | some f =>
    cases hn : normalizeCNF f with
    | none => simpa [reduceFormula, reduceCNF, variableCount, h, hn] using noFormula_uses_iff v
    | some ts =>
      simpa [reduceFormula, reduceCNF, variableCount, h, hn] using
        build_uses_iff (normalizeCNF_below hn (decoded_variableBound h)) v


theorem reduceFormula_below_variableCount (word : Word) :
    Below (reduceFormula word) (variableCount word) := by
  intro t ht
  exact ⟨(reduceFormula_uses_iff word _).mp ⟨t, ht, by simp [Triple.vars]⟩,
    (reduceFormula_uses_iff word _).mp ⟨t, ht, by simp [Triple.vars]⟩,
    (reduceFormula_uses_iff word _).mp ⟨t, ht, by simp [Triple.vars]⟩⟩

def extendFinite {n : Nat} (a : Fin n → Bool) : SAT.Assignment :=
  fun v => if h : v < n then a ⟨v, h⟩ else false

theorem satisfiable_iff_finite {g : Formula} {n : Nat} (hb : Below g n) :
    Satisfiable g ↔ ∃ a : Fin n → Bool, Satisfies (extendFinite a) g := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.val, (satisfies_congr_below hb ?_).mp ha⟩
    intro v hv
    simp [extendFinite, hv]
  · rintro ⟨a, ha⟩
    exact ⟨extendFinite a, ha⟩

theorem threeSAT_iff_finite_positive (word : Word) :
    SAT.ThreeSAT word ↔ ∃ a : Fin (variableCount word) → Bool,
      Satisfies (extendFinite a) (reduceFormula word) :=
  (reduceFormula_correct word).trans (satisfiable_iff_finite (reduceFormula_below_variableCount word))

end Foucaud45946.PositiveExactOne

/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: [mathlib/module/Mathlib.Data.List.Enum]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.support_iso_of_certified; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.assemble
   digest: Verified relabeling and terminal checks certify coverage of stable six-edge sets. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrbits
import Mathlib.Data.List.Enum
import Mathlib.Tactic.IntervalCases

namespace AndresRezan.Census

open SimpleGraph

/-- Read the image of a vertex from a finite table. -/
def lookup {n : ℕ} (images : Array (Fin n)) (v : Fin n) : Fin n :=
  images[v.val]?.getD v

structure Relabeling (n : ℕ) where
  images : Array (Fin n)
  preimages : Array (Fin n)

def Relabeling.check {n : ℕ} (p : Relabeling n) : Bool :=
  (List.finRange n).all fun v ↦ decide (lookup p.preimages (lookup p.images v) = v)

private theorem Relabeling.sound {n : ℕ} {p : Relabeling n} (h : p.check = true) :
    ∃ e : Equiv.Perm (Fin n), ∀ v, e v = lookup p.images v := by
  have hi : Function.LeftInverse (lookup p.preimages) (lookup p.images) := fun v ↦
    of_decide_eq_true (List.all_eq_true.mp h v (List.mem_finRange v))
  exact ⟨Equiv.ofBijective _ ⟨hi.injective, Finite.surjective_of_injective hi.injective⟩, fun _ ↦ rfl⟩

private theorem all_zipIdx {α : Type*} {l : List α} {f : α × ℕ → Bool}
    (h : l.zipIdx.all f = true) {a : α} (ha : a ∈ l) :
    ∃ i, f (a, i) = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i, List.forall_mem_zipIdx'.mp (List.all_eq_true.mp h) i hi⟩

abbrev StepRow (n : ℕ) := Nat × Relabeling n

/-- Each row checks a commuting relabeling into the next list of representatives. -/
def checkExtension {n : ℕ} (k : ℕ) (l : Labels n) (next : Array (Labels n))
    (q : Fin n × Fin n) (row : Option (StepRow n)) : Bool :=
  if s(q.1, q.2) ∈ edgesOf l then true else
  match row with
  | none => false
  | some (i, p) =>
    match next[i]? with
    | none => false
    | some dest =>
      p.check &&
      (List.finRange n).all (fun v ↦ decide (lookup p.images (act n k v) =
        act n k (lookup p.images v))) &&
      decide (edgesOf (relabel (lookup p.images) (extend (act n k) l q)) = edgesOf dest)

def checkExtensions {n : ℕ} (k : ℕ) (l : Labels n) (next : List (Labels n))
    (rows : Array (StepRow n)) : Bool :=
  (bank n k).zipIdx.all fun (q, j) ↦ checkExtension k l next.toArray q rows[j]?

def checkStep (n k : ℕ) (prev next : List (Labels n))
    (rows : Array (Array (StepRow n))) : Bool :=
  prev.zipIdx.all fun (l, j) ↦ checkExtensions k l next (rows[j]?.getD #[])

private theorem extension_sound {n k : ℕ} {l : Labels n} {next : List (Labels n)}
    {q : Fin n × Fin n} {row : Option (StepRow n)} (hne : s(q.1, q.2) ∉ edgesOf l)
    (h : checkExtension k l next.toArray q row = true) :
    Reaches (act n k) (edgesOf (extend (act n k) l q)) next := by
  simp only [checkExtension, ite_eq_right hne] at h
  cases row with
  | none => contradiction
  | some row =>
    obtain ⟨i, p⟩ := row
    cases hd : next.toArray[i]? with
    | none => simp [hd] at h
    | some dest =>
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hp, hc⟩, he⟩ := h
      obtain ⟨e, heq⟩ := Relabeling.sound hp
      refine ⟨e, fun v ↦ ?_, dest, ?_, ?_⟩
      · simpa only [heq] using
          (of_decide_eq_true (List.all_eq_true.mp hc v (List.mem_finRange v)))
      · exact List.mem_of_getElem? (by simpa using hd)
      · rw [edgesOf_relabel] at he
        have hef : (e : Fin n → Fin n) = lookup p.images := funext heq
        rw [hef]
        exact he

theorem checkStep_sound {n k : ℕ} {prev next : List (Labels n)}
    {rows : Array (Array (StepRow n))} (h : checkStep n k prev next rows = true) :
    StepCovers n k prev next := by
  intro l hl q hq hne
  obtain ⟨i, hi⟩ := all_zipIdx h hl
  obtain ⟨j, hj⟩ := all_zipIdx hi hq
  exact extension_sound hne hj

/-- A simple graph encoded by an explicit list of endpoint pairs. -/
def graphOf {n : ℕ} (l : Labels n) : SimpleGraph (Fin n) := fromEdgeSet (edgesOf l : Set _)

def fromEdgeSet_image_iso {n : ℕ} (s : Edges n) (p : Equiv.Perm (Fin n)) :
    fromEdgeSet (↑s : Set (Sym2 (Fin n))) ≃g fromEdgeSet (↑(s.image (Sym2.map p)) : Set (Sym2 (Fin n))) := by
  refine ⟨p, fun {a b} ↦ ?_⟩
  simp only [fromEdgeSet_adj, Finset.mem_coe, p.injective.ne_iff]
  have h : s(p a, p b) ∈ s.image (Sym2.map p) ↔ s(a, b) ∈ s :=
    ⟨fun he ↦ by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp he
      have hxe' : x.map p = s(a, b).map p := hxe
      have hxy := Sym2.map.injective p.injective hxe'
      exact hxy ▸ hx,
     fun he ↦ Finset.mem_image.mpr ⟨s(a, b), he, rfl⟩⟩
  exact and_congr_left' h

def castLabels {n m : ℕ} (h : n = m) (l : Labels n) : Labels m := h ▸ l

def castLabels_iso {n m : ℕ} (h : n = m) (l : Labels n) :
    graphOf (castLabels h l) ≃g graphOf l := by
  subst m
  exact ⟨Equiv.refl _, Iff.rfl⟩

abbrev Targets := Fin 22 → Σ n, Labels n

inductive TerminalRow (n : ℕ) where
  | isolated (v : Fin n)
  | witness (i : Fin 22) (p : Relabeling n)

def checkTerminal {n : ℕ} (targets : Targets) (l : Labels n) (row : TerminalRow n) : Bool :=
  match row with
  | .isolated v => (List.finRange n).all fun u ↦ decide (s(v, u) ∉ edgesOf l)
  | .witness i p =>
    if h : (targets i).1 = n then
      p.check && decide (edgesOf (relabel (lookup p.images) l) =
        edgesOf (castLabels h (targets i).2))
    else false

def checkTerminals {n : ℕ} (targets : Targets) (states : List (Labels n))
    (rows : Array (TerminalRow n)) : Bool :=
  states.zipIdx.all fun (l, j) ↦ (rows[j]?).any (checkTerminal targets l)

def TerminalCovers (targets : Targets) {n : ℕ} (states : List (Labels n)) : Prop :=
  ∀ l ∈ states, (∀ v, ∃ u, (graphOf l).Adj v u) →
    ∃ i, Nonempty (graphOf l ≃g graphOf (targets i).2)

private theorem terminal_sound {n : ℕ} {targets : Targets} {l : Labels n} {row : TerminalRow n}
    (h : checkTerminal targets l row = true) (hs : ∀ v, ∃ u, (graphOf l).Adj v u) :
    ∃ i, Nonempty (graphOf l ≃g graphOf (targets i).2) := by
  cases row with
  | isolated v =>
    obtain ⟨u, hu⟩ := hs v
    have hnu := of_decide_eq_true (List.all_eq_true.mp h u (List.mem_finRange u))
    exact (hnu hu.1).elim
  | witness i p =>
    refine ⟨i, ?_⟩
    by_cases ho : (targets i).1 = n
    · simp only [checkTerminal, dite_eq_left ho, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨e, he⟩ := Relabeling.sound h.1
      have heq := h.2
      rw [edgesOf_relabel] at heq
      have hi := fromEdgeSet_image_iso (edgesOf l) e
      have hr : (edgesOf l).image (Sym2.map e) = edgesOf (castLabels ho (targets i).2) := by
        have hef : (e : Fin n → Fin n) = lookup p.images := funext he
        rw [hef]
        exact heq
      rw [hr] at hi
      exact ⟨hi.trans (castLabels_iso ho (targets i).2)⟩
    · simp [checkTerminal, ho] at h

theorem checkTerminals_sound {n : ℕ} {targets : Targets} {states : List (Labels n)}
    {rows : Array (TerminalRow n)} (h : checkTerminals targets states rows = true) :
    TerminalCovers targets states := by
  intro l hl hs
  obtain ⟨j, hj⟩ := all_zipIdx h hl
  cases hr : rows[j]? with
  | none => simp [hr] at hj
  | some row =>
    exact terminal_sound (row := row) (by simpa [hr] using hj) hs

/-- Certificates for all three extensions and the final states. -/
def Certified (targets : Targets) (n k : ℕ) : Prop :=
  ∃ states : ℕ → List (Labels n), [] ∈ states 0 ∧
    (∀ j < 3, StepCovers n k (states j) (states (j + 1))) ∧
    TerminalCovers targets (states 3)

theorem assemble {targets : Targets} {n k : ℕ} {one two three : List (Labels n)}
    (first : StepCovers n k [[]] one) (second : StepCovers n k one two)
    (third : StepCovers n k two three) (last : TerminalCovers targets three) :
    Certified targets n k := by
  refine ⟨fun j ↦ match j with | 0 => [[]] | 1 => one | 2 => two | _ => three,
    by simp, ?_, last⟩
  intro j hj
  interval_cases j <;> assumption

theorem graphOf_adj {n : ℕ} (l : Labels n) (a b : Fin n) :
    (graphOf l).Adj a b ↔
      ((a != b) && ((l.map fun (v, u) ↦ (v.val, u.val)).contains (a.val, b.val) ||
        (l.map fun (v, u) ↦ (v.val, u.val)).contains (b.val, a.val))) = true := by
  simp only [graphOf, fromEdgeSet_adj, Finset.mem_coe, edgesOf, List.mem_toFinset,
    List.mem_map, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne,
    Sym2.eq_iff, Prod.mk.injEq, Fin.val_inj]
  constructor
  · rintro ⟨⟨q, hq, h | h⟩, hn⟩
    · exact ⟨hn, Or.inl ⟨q, hq, h⟩⟩
    · exact ⟨hn, Or.inr ⟨q, hq, h⟩⟩
  · rintro ⟨hn, ⟨q, hq, h⟩ | ⟨q, hq, h⟩⟩
    · exact ⟨⟨q, hq, Or.inl h⟩, hn⟩
    · exact ⟨⟨q, hq, Or.inr h⟩, hn⟩

end AndresRezan.Census

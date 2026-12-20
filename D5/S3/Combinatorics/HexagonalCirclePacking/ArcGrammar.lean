/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The first-return grammar parses each independent nonempty six-arc walk uniquely. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.ArcWalk
import D5.S3.Combinatorics.HexagonalCirclePacking.FirstReturnGrammar

/-! The first-return grammar parses each independent nonempty six-arc walk uniquely. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

def Grammar.arcWord {aux b : Bool} : Grammar aux b → List Arc
  | .empty => []
  | .block body rest => .u :: (body.arcWord ++ .d :: rest.arcWord)
  | .flat => [.f]
  | .flatNext rest => .f :: .barF :: rest.arcWord
  | .wrap i => .barU :: (i.arcWord ++ [.barD])
  | .wrapNext i rest => .barU :: (i.arcWord ++ .barD :: .barF :: rest.arcWord)

/-- A - word endpoints are at level h. B - word endpoints are at level h + 1. -/
theorem Grammar.arcTrace {aux b : Bool} (p : Grammar aux b) (x : Int) (h : Nat) :
    ∃ y vs, ArcTrace ⟨x, if aux then h + 1 else h, if aux then .L else .X⟩ p.arcWord vs
      ⟨y, if aux then h + 1 else h, if aux then .R else .X⟩ := by
  induction p generalizing x h with
  | empty =>
    exact ⟨x, [], .nil _⟩
  | block body rest ihBody ihRest =>
    obtain ⟨y, ys, hy⟩ := ihBody (x + 1) h
    obtain ⟨z, zs, hz⟩ := ihRest (y + 1) h
    exact ⟨z, _, .cons (.u x h) (hy.append (.cons (.d y h) hz))⟩
  | flat =>
    exact ⟨x + 2, _, .cons (.f x (h + 1)) (.nil _)⟩
  | flatNext rest ih =>
    obtain ⟨z, zs, hz⟩ := ih (x + 2 + 2) h
    exact ⟨z, _, .cons (.f x (h + 1)) (.cons (.barF (x + 2) (h + 1)) hz)⟩
  | wrap i ih =>
    obtain ⟨y, ys, hy⟩ := ih (x + 1) (h + 1 + 1)
    exact ⟨y + 1, _, .cons (.barU x (h + 1)) (hy.append (.cons (.barD y (h + 1)) (.nil _)))⟩
  | wrapNext i rest ihi ihr =>
    obtain ⟨y, ys, hy⟩ := ihi (x + 1) (h + 1 + 1)
    obtain ⟨z, zs, hz⟩ := ihr (y + 1 + 2) h
    exact ⟨z, _, .cons (.barU x (h + 1)) (hy.append
      (.cons (.barD y (h + 1)) (.cons (.barF (y + 1) (h + 1)) hz)))⟩

theorem Grammar.arcWord_nonempty (p : NonemptyGrammar) : p.arcWord ≠ [] := by
  cases p
  simp [Grammar.arcWord]

theorem Grammar.arcValid (p : NonemptyGrammar) : ArcValid p.arcWord :=
  ⟨p.arcWord_nonempty, p.arcTrace 0 0⟩

/-- Completeness and uniqueness for the discrete graph. -/
def ArcParseComplete : Prop :=
  ∀ w : List Arc, ArcValid w → ∃! p : NonemptyGrammar, p.arcWord = w

private def Arc.direction : Arc → PathStep
  | .u | .barU => up
  | .d | .barD => down
  | .f | .barF => horizontal

private def PortWalk : Port → List Arc → Port → Prop
  | p, [], q => p = q
  | p, a :: w, q => p = a.source ∧ PortWalk a.target w q

private theorem PortWalk.split {p q : Port} {u t : List Arc}
    (h : PortWalk p (u ++ t) q) :
    ∃ m, PortWalk p u m ∧ PortWalk m t q := by
  induction u generalizing p with
  | nil => exact ⟨p, rfl, h⟩
  | cons a u ih =>
    obtain ⟨m, hu, ht⟩ := ih h.2
    exact ⟨m, ⟨h.1, hu⟩, ht⟩

private theorem ArcTrace.ports {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) : PortWalk v.port w z.port := by
  induction h with
  | nil => rfl
  | cons e _ ih => cases e <;> exact ⟨rfl, ih⟩

private theorem ArcTrace.direction_balance {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) :
    z.height + (w.map Arc.direction).count down =
      v.height + (w.map Arc.direction).count up := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    cases e <;>
      simp only [List.map_cons, count_down_cons, count_up_cons, Arc.direction, rise, fall] <;>
      dsimp at ih ⊢ <;> omega

private theorem ArcTrace.direction_above {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) : Above v.height (w.map Arc.direction) := by
  induction h with
  | nil => intro j; simp
  | cons e _ ih =>
    rw [List.map_cons]
    refine (above_cons _ _ _ ?_ _).2 ih
    cases e <;> simp [Arc.direction, rise, fall, Nat.add_comm]

private theorem Grammar.direction_valid {aux b : Bool} (p : Grammar aux b) :
    Valid (p.arcWord.map Arc.direction) := by
  induction p with
  | empty => exact Schroder.empty.valid
  | block body rest hi ht =>
    simpa only [arcWord, List.map_cons, List.map_append, Arc.direction] using
      (valid_arch _ _ hi).2 ht
  | flat => exact (Schroder.h .empty).valid
  | flatNext rest ih =>
    exact (valid_horizontal _).2 ((valid_horizontal _).2 ih)
  | wrap i hi =>
    simpa only [arcWord, List.map_cons, List.map_append, List.map_nil, Arc.direction] using
      (valid_arch _ [] hi).2 Schroder.empty.valid
  | wrapNext i rest hi ht =>
    simpa only [arcWord, List.map_cons, List.map_append, Arc.direction] using
      (valid_arch _ _ hi).2 ((valid_horizontal _).2 ht)

private theorem ArcValid.direction {w : List Arc} (h : ArcValid w) :
    Valid (w.map Arc.direction) := by
  obtain ⟨_, x, vs, hw⟩ := h
  have hb := hw.direction_balance
  exact ⟨by simpa [origin] using hb.symm, by simpa [origin, Above] using hw.direction_above⟩

private theorem arc_direction_arch_split {w : List Arc} {i t : Word}
    (h : w.map Arc.direction = up :: (i ++ down :: t)) :
    ∃ a v closing s, w = a :: (v ++ closing :: s) ∧ a.direction = up ∧
      v.map Arc.direction = i ∧ closing.direction = down ∧ s.map Arc.direction = t := by
  obtain ⟨a, w, rfl, ha, hw⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨v, w, rfl, hv, hw⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨closing, s, rfl, hd, hs⟩ := List.map_eq_cons_iff.mp hw
  exact ⟨a, v, closing, s, rfl, ha, hv, hd, hs⟩

private def GrammarA.arcWord (p : GrammarA) : List Arc := p.2.arcWord

private def afterItemWord : Option GrammarB → List Arc
  | none => []
  | some p => .barF :: p.arcWord

private def flatItem : Option GrammarB → GrammarB
  | none => .flat
  | some p => .flatNext p

private def wrapItem (i : GrammarA) : Option GrammarB → GrammarB
  | none => .wrap i.2
  | some p => .wrapNext i.2 p

private theorem flatItem_word (p : Option GrammarB) :
    (flatItem p).arcWord = .f :: afterItemWord p := by cases p <;> rfl

private theorem wrapItem_word (i : GrammarA) (p : Option GrammarB) :
    (wrapItem i p).arcWord = .barU :: (i.arcWord ++ .barD :: afterItemWord p) := by
  cases p <;> rfl

private theorem Arc.dir_source_up {a : Arc} {p : Port}
    (h : a.direction = up) (hp : p = a.source) :
    (p = .X ∧ a = .u) ∨ (p = .L ∧ a = .barU) := by
  subst p
  cases a <;> simp_all [Arc.direction, Arc.source]

private theorem Arc.dir_source_flat {a : Arc} {p : Port}
    (h : a.direction = horizontal) (hp : p = a.source) :
    (p = .L ∧ a = .f) ∨ (p = .R ∧ a = .barF) := by
  subst p
  cases a <;> simp_all [Arc.direction, Arc.source]

private def Port.phase : Port → Nat
  | .X => 0
  | .L | .R => 1

private theorem PortWalk.phase {p q : Port} {w : List Arc} (h : PortWalk p w q) :
    (q.phase + (w.map Arc.direction).count down + (w.map Arc.direction).count up) % 2 =
      p.phase := by
  induction w generalizing p with
  | nil =>
    change p = q at h
    subst p
    cases q <;> rfl
  | cons a w ih =>
    obtain ⟨rfl, ht⟩ := (show p = a.source ∧ PortWalk a.target w q from h)
    have ht := ih ht
    cases a <;>
      simp only [Arc.source, Arc.target, Port.phase, List.map_cons, count_up_cons,
        count_down_cons, Arc.direction, rise, fall] at ht ⊢ <;> omega

private theorem PortWalk.samePhase {p q : Port} {w : List Arc} (h : PortWalk p w q)
    (hw : Valid (w.map Arc.direction)) : p.phase = q.phase := by
  have he := h.phase
  have hb : (w.map Arc.direction).count up = (w.map Arc.direction).count down := hw.1
  have hq : q.phase < 2 := by cases q <;> decide
  omega

private theorem parseProjected (s : Schroder) :
    ∀ (w : List Arc), w.map Arc.direction = s.word →
      (PortWalk .X w .X → ∃ p : GrammarA, p.arcWord = w) ∧
      (PortWalk .L w .R → ∃ p : GrammarB, p.arcWord = w) ∧
      (PortWalk .R w .R → ∃ p : Option GrammarB, afterItemWord p = w) := by
  induction s with
  | empty =>
    intro w hw
    have : w = [] := List.map_eq_nil_iff.mp hw
    subst w
    exact ⟨fun _ => ⟨GrammarA.empty, rfl⟩, fun h => Port.noConfusion (show Port.L = .R from h),
      fun _ => ⟨none, rfl⟩⟩
  | h t ih =>
    intro w hw
    obtain ⟨a, w, rfl, ha, hw⟩ := List.map_eq_cons_iff.mp hw
    obtain ⟨_, hl, hr⟩ := ih w hw
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases Arc.dir_source_flat ha h.1 with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · intro h
      rcases Arc.dir_source_flat ha h.1 with ⟨_, rfl⟩ | ⟨e, _⟩
      · obtain ⟨p, hp⟩ := hr h.2
        exact ⟨flatItem p, by rw [flatItem_word, hp]⟩
      · cases e
    · intro h
      rcases Arc.dir_source_flat ha h.1 with ⟨e, _⟩ | ⟨_, rfl⟩
      · cases e
      · obtain ⟨p, hp⟩ := hl h.2
        exact ⟨some p, by rw [afterItemWord, hp]⟩
  | arch i t ihi iht =>
    intro w hw
    obtain ⟨a, v, closing, s, rfl, ha, hv, hd, hs⟩ := arc_direction_arch_split hw
    obtain ⟨hvi, hvb, _⟩ := ihi v hv
    obtain ⟨hst, _, hsr⟩ := iht s hs
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases Arc.dir_source_up ha h.1 with ⟨_, rfl⟩ | ⟨e, _⟩
      · obtain ⟨m, hm, hdw⟩ := PortWalk.split h.2
        have hms : m = closing.source := hdw.1
        have htail : PortWalk closing.target s .X := hdw.2
        cases closing <;> simp only [Arc.direction, Option.some.injEq, reduceCtorEq] at hd
        · subst m
          obtain ⟨b, hb⟩ := hvb hm
          obtain ⟨c, hc⟩ := hst htail
          exact ⟨⟨true, .block b c.2⟩, by
            change .u :: (b.arcWord ++ .d :: c.arcWord) = _
            rw [hb, hc]⟩
        · have hbad := htail.samePhase (hs.symm ▸ t.valid)
          simp [Arc.target, Port.phase] at hbad
      · cases e
    · intro h
      rcases Arc.dir_source_up ha h.1 with ⟨e, _⟩ | ⟨_, rfl⟩
      · cases e
      · obtain ⟨m, hm, hdw⟩ := PortWalk.split h.2
        have hms : m = closing.source := hdw.1
        have htail : PortWalk closing.target s .R := hdw.2
        cases closing <;> simp only [Arc.direction, Option.some.injEq, reduceCtorEq] at hd
        · have hbad := htail.samePhase (hs.symm ▸ t.valid)
          simp [Arc.target, Port.phase] at hbad
        · subst m
          obtain ⟨p, hp⟩ := hvi hm
          obtain ⟨r, hr⟩ := hsr htail
          exact ⟨wrapItem p r, by rw [wrapItem_word, hp, hr]⟩
    · intro h
      rcases Arc.dir_source_up ha h.1 with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e


private theorem arc_arch_unique {opening closing : Arc}
    (hu : opening.direction = up) (hd : closing.direction = down)
    {i t i' t' : List Arc} (hi : Valid (i.map Arc.direction))
    (hi' : Valid (i'.map Arc.direction))
    (h : opening :: (i ++ closing :: t) = opening :: (i' ++ closing :: t')) :
    i = i' ∧ t = t' := by
  have hp := congrArg (List.map Arc.direction) h
  simp only [List.map_cons, List.map_append, hu, hd] at hp
  have hlength : i.length = i'.length := by
    simpa only [List.length_map] using congrArg List.length (native_arch_unique hi hi' hp).1
  obtain ⟨he, ht⟩ := List.append_inj (List.cons.inj h).2 hlength
  exact ⟨he, (List.cons.inj ht).2⟩

private theorem Grammar.arcWord_indexed_injective {aux b : Bool} (p : Grammar aux b) :
    ∀ (q : Σ c, Grammar aux c), p.arcWord = q.2.arcWord → (⟨b, p⟩ : Σ c, Grammar aux c) = q := by
  induction p with
  | empty =>
    rintro ⟨c, q⟩ h
    cases q with
    | empty => rfl
    | block body rest =>
      simp [arcWord] at h
  | block body rest ihBody ihRest =>
    rintro ⟨c, q⟩ h
    cases q with
    | empty => simp [arcWord] at h
    | block body' rest' =>
      obtain ⟨hb, hr⟩ := arc_arch_unique rfl rfl body.direction_valid body'.direction_valid h
      have emb := ihBody ⟨true, body'⟩ hb
      have emr := ihRest ⟨_, rest'⟩ hr
      cases emr
      cases emb
      rfl
  | flat =>
    rintro ⟨c, q⟩ h
    cases q <;> simp_all [arcWord]
  | flatNext rest ih =>
    rintro ⟨c, q⟩ h
    cases q with
    | flat => simp [arcWord] at h
    | flatNext q =>
      have e := ih ⟨true, q⟩ (by simpa only [arcWord, List.cons.injEq, true_and] using h)
      cases e
      rfl
    | wrap q => simp [arcWord] at h
    | wrapNext q r => simp [arcWord] at h
  | wrap i ih =>
    rintro ⟨c, q⟩ h
    cases q with
    | flat => simp [arcWord] at h
    | flatNext q => simp [arcWord] at h
    | wrap q =>
      obtain ⟨he, _⟩ := arc_arch_unique (opening := .barU) (closing := .barD)
        rfl rfl i.direction_valid q.direction_valid h
      cases ih ⟨_, q⟩ he
      rfl
    | wrapNext q r =>
      obtain ⟨_, ht⟩ := arc_arch_unique (opening := .barU) (closing := .barD)
        rfl rfl i.direction_valid q.direction_valid h
      cases ht
  | wrapNext i rest ihi iht =>
    rintro ⟨c, q⟩ h
    cases q with
    | flat => simp [arcWord] at h
    | flatNext q => simp [arcWord] at h
    | wrap q =>
      obtain ⟨_, ht⟩ := arc_arch_unique (opening := .barU) (closing := .barD)
        rfl rfl i.direction_valid q.direction_valid h
      cases ht
    | wrapNext q r =>
      obtain ⟨he, ht⟩ := arc_arch_unique (opening := .barU) (closing := .barD)
        rfl rfl i.direction_valid q.direction_valid h
      cases ihi ⟨_, q⟩ he
      cases iht ⟨true, r⟩ (List.cons.inj ht).2
      rfl

theorem arcParseComplete : ArcParseComplete := by
  intro w hw
  let s := Schroder.parse (w.map Arc.direction) hw.direction
  obtain ⟨ne, y, vs, h⟩ := hw
  obtain ⟨⟨b, p⟩, hp⟩ := (parseProjected s.1 _ s.2.symm).1 h.ports
  cases p with
  | empty => exact False.elim (ne hp.symm)
  | block body rest =>
    refine ⟨.block body rest, hp, ?_⟩
    intro q hq
    have e := q.arcWord_indexed_injective ⟨true, .block body rest⟩ (hq.trans hp.symm)
    cases e
    rfl

end D5.S3.Combinatorics.HexagonalCirclePacking

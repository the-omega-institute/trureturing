/- GID: D5/S0/Rewriting/TypedSKProofSearch
   generality: G
   mirror-B: D5/B/S0/Rewriting/TypedSKProofSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturation of finite subformula states decides implicational Hilbert derivability. -/

import D5.S0.Rewriting.TypedSK
import Init.Data.List.Find
import Init.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TypedSKProofSearch

open _root_.D5.S0.Rewriting.TypedSK
open Ty

private def subformulas : Ty → List Ty
  | atom n => [atom n]
  | arr a b => arr a b :: (subformulas a ++ subformulas b)

private theorem self_mem (a : Ty) : a ∈ subformulas a := by
  cases a <;> simp [subformulas]

private theorem children {a b t : Ty} (h : arr a b ∈ subformulas t) :
    a ∈ subformulas t ∧ b ∈ subformulas t := by
  induction t with
  | atom n => simp [subformulas] at h
  | arr x y left right =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
    rcases h with e | hx | hy
    · obtain ⟨rfl, rfl⟩ := Ty.arr.inj e
      exact ⟨Or.inr (Or.inl (self_mem _)), Or.inr (Or.inr (self_mem _))⟩
    · exact ⟨Or.inr (Or.inl (left hx).1), Or.inr (Or.inl (left hx).2)⟩
    · exact ⟨Or.inr (Or.inr (right hy).1), Or.inr (Or.inr (right hy).2)⟩

/-- Distinct subformulas of the conclusion and all assumptions. -/
def formulas (Γ : List Ty) (a : Ty) : List Ty :=
  ((a :: Γ).flatMap subformulas).eraseDups

private theorem input_mem {Γ : List Ty} {a t : Ty} (h : t ∈ a :: Γ) :
    t ∈ formulas Γ a := by
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, h, self_mem t⟩)

private abbrev ClosedUnderChildren (u : List Ty) :=
  ∀ {a b : Ty}, arr a b ∈ u → a ∈ u ∧ b ∈ u

private theorem formulas_closed (Γ : List Ty) (a : Ty) :
    ClosedUnderChildren (formulas Γ a) := by
  intro x y h
  obtain ⟨t, ht, hxy⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  exact ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, ht, (children hxy).1⟩),
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, ht, (children hxy).2⟩)⟩

/-- Keep the types present in the input, in the order of the subformula list. -/
def project (u Γ : List Ty) : List Ty :=
  u.filter fun t => decide (t ∈ Γ)

private theorem mem_project {u Γ : List Ty} {a : Ty} :
    a ∈ project u Γ ↔ a ∈ u ∧ a ∈ Γ := by
  simp [project]

private def contexts : List Ty → List (List Ty)
  | [] => [[]]
  | a :: u => let cs := contexts u; cs ++ cs.map (a :: ·)

private theorem project_world (u Γ : List Ty) : project u Γ ∈ contexts u := by
  induction u with
  | nil => simp [project, contexts]
  | cons a u ih =>
    by_cases h : a ∈ Γ
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨project u Γ, ih, by simp [project, h]⟩
    · apply List.mem_append_left
      simpa [project, h] using ih

private theorem world_subset {u Γ : List Ty} (h : Γ ∈ contexts u) : Γ ⊆ u := by
  induction u generalizing Γ with
  | nil =>
    have eq : Γ = [] := by simpa [contexts] using h
    subst Γ
    intro _ h
    cases h
  | cons a u ih =>
    simp only [contexts, List.mem_append] at h
    rcases h with h | h
    · intro t ht
      exact List.mem_cons_of_mem a (ih h ht)
    · obtain ⟨Δ, hd, rfl⟩ := List.mem_map.mp h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hd ht)

private theorem contexts_length (u : List Ty) : (contexts u).length = 2 ^ u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp [contexts, ih, Nat.pow_succ, Nat.mul_two]

abbrev State := List Ty × Ty

/-- The two premise contexts are determined by the state and rule. -/
inductive Rule where
  | hyp
  | intro
  | elim (domain : Ty)

abbrev Entry := State × Rule

private def states (u : List Ty) : List State :=
  (contexts u).flatMap fun Γ => u.map fun a => (Γ, a)

private theorem state_mem {u Γ : List Ty} {a : Ty} (hΓ : Γ ∈ contexts u) (ha : a ∈ u) :
    (Γ, a) ∈ states u :=
  List.mem_flatMap.mpr ⟨Γ, hΓ, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

private theorem state_formula {u : List Ty} {s : State} (hs : s ∈ states u) : s.2 ∈ u := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ha

private theorem state_count (u : List Ty) : (states u).length = 2 ^ u.length * u.length := by
  have count (cs : List (List Ty)) :
      (cs.flatMap fun Γ => u.map fun a => (Γ, a)).length = cs.length * u.length := by
    induction cs with
    | nil => simp
    | cons Γ cs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact (count (contexts u)).trans (congrArg (· * u.length) (contexts_length u))

private abbrev Marked (table : List Entry) (s : State) : Prop :=
  s ∈ table.map Prod.fst

private def marked (table : List Entry) (s : State) : Bool :=
  table.any fun e => decide (e.1 = s)

private theorem marked_iff {table : List Entry} {s : State} :
    marked table s = true ↔ Marked table s := by
  change (table.any fun e => decide (e.1 = s)) = true ↔ s ∈ table.map Prod.fst
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]

private theorem marked_append {new old : List Entry} {s : State} :
    Marked (new ++ old) s ↔ Marked new s ∨ Marked old s := by
  change s ∈ (new ++ old).map Prod.fst ↔ _
  rw [List.map_append, List.mem_append]

private def introReady (u : List Ty) (table : List Entry) (s : State) : Bool :=
  match s.2 with
  | atom _ => false
  | arr a b => marked table (project u (a :: s.1), b)

private def elimReady (table : List Entry) (s : State) (a : Ty) : Bool :=
  marked table (s.1, arr a s.2) && marked table (s.1, a)

private def rule? (u : List Ty) (table : List Entry) (s : State) : Option Rule :=
  if s.2 ∈ s.1 then some .hyp
  else if introReady u table s then some .intro
  else (u.find? (elimReady table s)).map Rule.elim

private def Ready (u : List Ty) (table : List Entry) (s : State) : Prop :=
  s.2 ∈ s.1 ∨ introReady u table s = true ∨ ∃ a ∈ u, elimReady table s a = true

private theorem rule_iff (u : List Ty) (table : List Entry) (s : State) :
    (rule? u table s).isSome ↔ Ready u table s := by
  by_cases hyp : s.2 ∈ s.1
  · simp [rule?, Ready, hyp]
  · cases hi : introReady u table s <;> simp [rule?, Ready, hyp, hi, List.find?_isSome]

private def sift (u : List Ty) (table : List Entry) (pending : List State) : List Entry :=
  pending.filterMap fun s => (rule? u table s).map fun r => (s, r)

private theorem sift_mem {u : List Ty} {table : List Entry} {pending : List State}
    {e : Entry} (h : e ∈ sift u table pending) :
    e.1 ∈ pending ∧ rule? u table e.1 = some e.2 := by
  obtain ⟨s, hs, hr⟩ := List.mem_filterMap.mp h
  cases he : rule? u table s with
  | none => simp [he] at hr
  | some r =>
    have eq : (s, r) = e := by simpa [he] using hr
    subst e
    exact ⟨hs, he⟩

private theorem sift_marked {u : List Ty} {table : List Entry} {pending : List State}
    {s : State} : Marked (sift u table pending) s ↔ s ∈ pending ∧ Ready u table s := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hp, hr⟩ := sift_mem he
    exact ⟨hp, (rule_iff _ _ _).mp (by simp [hr])⟩
  · rintro ⟨hp, ready⟩
    have someRule := (rule_iff u table s).mpr ready
    cases hr : rule? u table s with
    | none => simp [hr] at someRule
    | some r =>
      exact List.mem_map.mpr ⟨(s, r), List.mem_filterMap.mpr ⟨s, hp, by simp [hr]⟩, rfl⟩

private def discard (fresh : List Entry) (pending : List State) : List State :=
  pending.filter fun s => !(marked fresh s)

private def saturate (u : List Ty) : Nat → List State → List Entry → List Entry
  | 0, _, table => table
  | fuel + 1, pending, table =>
    match sift u table pending with
    | [] => table
    | e :: es => saturate u fuel (discard (e :: es) pending) ((e :: es) ++ table)

/-- Newest round first. Each entry was justified using entries from earlier rounds. -/
def trace (Γ : List Ty) (a : Ty) : List Entry :=
  let u := formulas Γ a
  saturate u (2 ^ u.length * u.length) (states u) []

/-- The original ordered context determines the root by projection. -/
def search (Γ : List Ty) (a : Ty) : Bool :=
  marked (trace Γ a) (project (formulas Γ a) Γ, a)

private inductive Relevant (u : List Ty) : List Ty → Ty → Prop where
  | hyp {Γ : List Ty} {a : Ty} : a ∈ u → a ∈ Γ → Relevant u Γ a
  | intro {Γ : List Ty} {a b : Ty} :
      arr a b ∈ u → Relevant u (a :: Γ) b → Relevant u Γ (arr a b)
  | elim {Γ : List Ty} {a b : Ty} :
      Relevant u Γ (arr a b) → Relevant u Γ a → Relevant u Γ b

private theorem cons_subset {Γ Δ : List Ty} {a : Ty} (h : Γ ⊆ Δ) : a :: Γ ⊆ a :: Δ := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem a (h ht)

private theorem relevant_weaken {u Γ : List Ty} {a : Ty} (d : Relevant u Γ a) :
    ∀ {Δ : List Ty}, Γ ⊆ Δ → Relevant u Δ a := by
  induction d with
  | hyp ha h => exact fun incl => .hyp ha (incl h)
  | intro ha _ ih => exact fun incl => .intro ha (ih (cons_subset incl))
  | elim _ _ hf hx => exact fun incl => .elim (hf incl) (hx incl)

private theorem relevant_mem {u Γ : List Ty} {a : Ty}
    (closed : ClosedUnderChildren u) (d : Relevant u Γ a) : a ∈ u := by
  induction d with
  | hyp ha _ | intro ha _ _ => exact ha
  | elim _ _ hf _ => exact (closed hf).2

private abbrev Sound (u : List Ty) (table : List Entry) :=
  ∀ {s : State}, Marked table s → Relevant u s.1 s.2

private theorem ready_sound {u : List Ty} {table : List Entry} (sound : Sound u table)
    {s : State} (ha : s.2 ∈ u) (h : Ready u table s) : Relevant u s.1 s.2 := by
  rcases s with ⟨Γ, t⟩
  rcases h with h | h | ⟨a, _, h⟩
  · exact .hyp ha h
  · cases t with
    | atom n => cases h
    | arr a b =>
      have hb : Marked table (project u (a :: Γ), b) := by simpa [introReady, marked_iff] using h
      exact .intro ha (relevant_weaken (sound hb) (fun {_ : Ty} hx => (mem_project.mp hx).2))
  · have hp : Marked table (Γ, arr a t) ∧ Marked table (Γ, a) := by
      simpa [elimReady, marked_iff] using h
    exact .elim (sound hp.1) (sound hp.2)

private theorem saturate_correct (u : List Ty) (fuel : Nat) (pending : List State)
    (table : List Entry) (budget : pending.length ≤ fuel)
    (valid : ∀ s ∈ pending, s.2 ∈ u) (sound : Sound u table) :
    Sound u (saturate u fuel pending table) ∧
      ∀ s, (s ∈ pending ∨ Marked table s) → Ready u (saturate u fuel pending table) s →
        Marked (saturate u fuel pending table) s := by
  induction fuel generalizing pending table with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero budget)
    rw [saturate]
    exact ⟨sound, fun s hs _ => by simpa [empty] using hs⟩
  | succ fuel ih =>
    cases pick : sift u table pending with
    | nil =>
      rw [saturate, pick]
      refine ⟨sound, fun s hs h => hs.elim ?_ id⟩
      intro hp
      have m := sift_marked.mpr ⟨hp, h⟩
      change s ∈ (sift u table pending).map Prod.fst at m
      simp [pick] at m
    | cons e es =>
      rw [saturate, pick]
      have he : e ∈ sift u table pending := by simp [pick]
      have len : (discard (e :: es) pending).length < pending.length := by
        apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        intro eq
        change (pending.filter fun s => !(marked (e :: es) s)).length = pending.length at eq
        have kept := List.length_filter_eq_length_iff.mp eq e.1 (sift_mem he).1
        have added : marked (e :: es) e.1 = true := marked_iff.mpr (by simp [Marked])
        simp [added] at kept
      have b : (discard (e :: es) pending).length ≤ fuel := by omega
      have nextSound : Sound u ((e :: es) ++ table) := by
        intro s marked
        rcases marked_append.mp marked with new | old
        · have fresh : Marked (sift u table pending) s := by simpa [pick] using new
          have h := sift_marked.mp fresh
          exact ready_sound sound (valid _ h.1) h.2
        · exact sound old
      have nextValid : ∀ s ∈ discard (e :: es) pending, s.2 ∈ u :=
        fun s hs => valid s (List.mem_filter.mp hs).1
      obtain ⟨ok, closure⟩ := ih _ _ b nextValid nextSound
      refine ⟨ok, fun s hs h => closure s ?_ h⟩
      by_cases new : Marked (e :: es) s
      · exact Or.inr (marked_append.mpr (Or.inl new))
      · rcases hs with hp | ht
        · have notFound := Bool.eq_false_iff.mpr (fun yes => new (marked_iff.mp yes))
          exact Or.inl (List.mem_filter.mpr ⟨hp, by simp [notFound]⟩)
        · exact Or.inr (marked_append.mpr (Or.inr ht))

private abbrev Sealed (u : List Ty) (table : List Entry) :=
  ∀ {s : State}, s ∈ states u → Ready u table s → Marked table s

private theorem trace_correct (Γ : List Ty) (a : Ty) :
    Sound (formulas Γ a) (trace Γ a) ∧ Sealed (formulas Γ a) (trace Γ a) := by
  let u := formulas Γ a
  obtain ⟨sound, closed⟩ := saturate_correct u _ (states u) [] (Nat.le_of_eq (state_count u))
    (fun _ hs => state_formula hs) (by intro s h; cases h)
  exact ⟨sound, fun hs => closed _ (Or.inl hs)⟩

private abbrev World (u : List Ty) := {Γ : List Ty // Γ ∈ contexts u}

private def extend {u : List Ty} (w : World u) (a : Ty) : World u :=
  ⟨project u (a :: w.val), project_world u _⟩

private theorem le_extend {u : List Ty} (w : World u) (a : Ty) :
    w.val ⊆ (extend w a).val := by
  intro t ht
  exact mem_project.mpr ⟨world_subset w.property ht, List.mem_cons_of_mem a ht⟩

private theorem extended_hyp {u : List Ty} (w : World u) {a : Ty} (ha : a ∈ u) :
    a ∈ (extend w a).val :=
  mem_project.mpr ⟨ha, List.mem_cons_self⟩

private theorem complete {u : List Ty} {table : List Entry}
    (hc : ClosedUnderChildren u) (sealed : Sealed u table)
    {Γ : List Ty} {t : Ty} (d : Relevant u Γ t)
    (w : World u) (le : Γ ⊆ w.val) : Marked table (w.val, t) := by
  induction d generalizing w with
  | hyp ha h => exact sealed (state_mem w.property ha) (Or.inl (le h))
  | @intro Γ a b ha _ ih =>
    have hx := (hc ha).1
    have inc : a :: Γ ⊆ (extend w a).val := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact extended_hyp w hx
      · exact le_extend w _ (le hz)
    exact sealed (state_mem w.property ha) (Or.inr (Or.inl (by
      simpa [introReady, marked_iff, extend] using ih (extend w _) inc)))
  | elim df _ hf ha =>
    have arrMem := relevant_mem hc df
    exact sealed (state_mem w.property (hc arrMem).2)
      (Or.inr (Or.inr ⟨_, (hc arrMem).1, by simp [elimReady, marked_iff, hf w le, ha w le]⟩))

private def forces {u : List Ty} (table : List Entry) (w : World u) : Ty → Prop
  | atom n => Marked table (w.val, atom n)
  | arr a b => ∀ v : World u, w.val ⊆ v.val → forces table v a → forces table v b

private theorem forces_mono {u : List Ty} {table : List Entry} (hc : ClosedUnderChildren u)
    (sound : Sound u table) (sealed : Sealed u table)
    {w v : World u} (le : w.val ⊆ v.val) (t : Ty) :
    forces table w t → forces table v t := by
  cases t with
  | atom n => exact fun h => complete hc sealed (sound h) v le
  | arr a b =>
    intro h z vz ha
    exact h z (fun {_ : Ty} hx => vz (le hx)) ha

private theorem truth {u : List Ty} {table : List Entry} (hc : ClosedUnderChildren u)
    (sound : Sound u table) (sealed : Sealed u table) :
    ∀ (t : Ty), t ∈ u → ∀ w : World u, Marked table (w.val, t) ↔ forces table w t := by
  intro t
  induction t with
  | atom => intro _ _; rfl
  | arr a b iha ihb =>
    intro ht w
    obtain ⟨ha, hb⟩ := hc ht
    constructor
    · intro h v le pa
      have f := complete hc sealed (sound h) v le
      have x := (iha ha v).mpr pa
      exact (ihb hb v).mp (sealed (state_mem v.property hb)
        (Or.inr (Or.inr ⟨a, ha, by simp [elimReady, marked_iff, f, x]⟩)))
    · intro h
      let v := extend w a
      have x := sealed (state_mem v.property ha) (Or.inl (extended_hyp w ha))
      have y := (ihb hb v).mpr (h v (le_extend w a) ((iha ha v).mp x))
      exact sealed (state_mem w.property ht) (Or.inr (Or.inl (by
        simpa [introReady, marked_iff, v, extend] using y)))

private theorem weakening {Γ Δ : List Ty} {a : Ty} (h : Γ ⊆ Δ) (d : Derives Γ a) :
    Derives Δ a := by
  induction d with
  | hyp ha => exact .hyp (h ha)
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | mp _ _ hf hx => exact .mp hf hx

private theorem deduction {Γ : List Ty} {a b : Ty} (d : Derives (a :: Γ) b) :
    Derives Γ (arr a b) := by
  induction d with
  | hyp hb =>
    rcases List.mem_cons.mp hb with eq | hb
    · rw [eq]
      exact .mp (.mp (.s a (arr a a) a) (.k a (arr a a))) (.k a a)
    · exact .mp (.k _ a) (.hyp hb)
  | k x y => exact .mp (.k _ a) (.k x y)
  | s x y z => exact .mp (.k _ a) (.s x y z)
  | mp _ _ f x => exact .mp (.mp (.s a _ _) f) x

private theorem relevant_sound {u Γ : List Ty} {a : Ty} (d : Relevant u Γ a) : Derives Γ a := by
  induction d with
  | hyp _ h => exact .hyp h
  | intro _ _ ih => exact deduction ih
  | elim _ _ f x => exact .mp f x

private theorem hilbert_forces {u : List Ty} {table : List Entry}
    (mono : ∀ {w v : World u}, w.val ⊆ v.val → ∀ t, forces table w t → forces table v t)
    {Γ : List Ty} {a : Ty} (d : Derives Γ a)
    (w : World u) (hΓ : ∀ t ∈ Γ, forces table w t) : forces table w a := by
  induction d with
  | hyp h => exact hΓ _ h
  | k a b =>
    intro v _ ha z vz _
    exact mono vz a ha
  | s a b c =>
    intro v _ f z vz g q zq x
    have fb := f q (fun {_ : Ty} h => zq (vz h)) x
    exact fb q (fun {_ : Ty} h => h) (g q zq x)
  | mp _ _ f x => exact f w (fun {_ : Ty} h => h) x

private theorem projected_index {Γ : List Ty} {a t : Ty} :
    t ∈ project (formulas Γ a) Γ ↔ ∃ i : Nat, Γ[i]? = some t := by
  rw [mem_project, ← List.mem_iff_getElem?]
  exact ⟨And.right, fun h => ⟨input_mem (List.mem_cons_of_mem _ h), h⟩⟩

/-- The finite search succeeds exactly for Hilbert derivability in the original context. -/
theorem search_iff_derives (Γ : List Ty) (a : Ty) : search Γ a = true ↔ Derives Γ a := by
  let u := formulas Γ a
  let w : World u := ⟨project u Γ, project_world u Γ⟩
  obtain ⟨sound, sealed⟩ := trace_correct Γ a
  have hc : ClosedUnderChildren u := by
    simpa [u] using (formulas_closed Γ a)
  have ha : a ∈ u := input_mem List.mem_cons_self
  change marked (trace Γ a) (w.val, a) = true ↔ Derives Γ a
  rw [marked_iff]
  constructor
  · intro h
    exact weakening (fun {_ : Ty} hx => (mem_project.mp hx).2) (relevant_sound (sound h))
  · intro d
    apply (truth hc sound sealed a ha w).mpr
    apply hilbert_forces (forces_mono hc sound sealed) d w
    intro t ht
    have hu : t ∈ u := input_mem (List.mem_cons_of_mem _ ht)
    exact (truth hc sound sealed t hu w).mp
      (sealed (state_mem w.property hu)
        (Or.inl (projected_index.mpr (List.mem_iff_getElem?.mp ht))))

private def A := atom 0
private def B := atom 1
private def C := atom 2

example : search [] (arr A A) = true := by decide
example : search [] (arr A (arr B A)) = true := by decide
example : search [] A = false := by decide
example : search [] (arr (arr (arr A B) A) A) = false := by decide
example : search [B, A, A] A = true := by decide
example : search [arr A A] A = false := by decide
example : search [arr A B, arr B A] A = false := by decide
example : search [arr A B, arr B A, A] B = true := by decide
example : search [A] (arr A A) = true := by decide
example : search [arr A B, A] B = true := by decide

#guard search [] (arr (arr A B) (arr (arr B C) (arr A C)))

end D5.S0.Rewriting.TypedSKProofSearch

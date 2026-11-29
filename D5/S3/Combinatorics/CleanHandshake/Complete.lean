/- GID: D5/S3/Combinatorics/CleanHandshake/Complete
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CleanHandshake/Complete
   mirror-E: none(waiver:no-independent-evidence-module)
   anchors: [D5/S3/Combinatorics/CleanHandshake/ComponentDeficit,
             D5/S3/Combinatorics/CleanHandshake/Model]
   utility: none
   digest: The exact complete-graph glove number is one less than the number
   of players. -/


import D5.S3.Combinatorics.CleanHandshake.ComponentDeficit
import D5.S3.Combinatorics.CleanHandshake.Model
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

/-! The exact complete-graph glove number in the source contamination model. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.CleanHandshake

open SimpleGraph

variable {P A : Type*} [Fintype P] [DecidableEq P]
variable {S : Schedule (⊤ : SimpleGraph P) A}

private noncomputable def owner (S : Schedule (⊤ : SimpleGraph P) A) (s : Side A) : Option P := by
  classical
  exact if h : ∃ p, ∃ i, (S.move i).touches s p then some h.choose else none

namespace Lower

private theorem owner_eq (T : S.CleanTrace) {s : Side A} {i p}
    (h : (S.move i).touches s p) : owner S s = some p := by
  classical
  have hex : ∃ q, ∃ j, (S.move j).touches s q := ⟨p, i, h⟩
  obtain ⟨j, hj⟩ := hex.choose_spec
  rw [owner, dite_eq_left hex, T.touch_unique hj h]

private noncomputable def contactTimes (g : S.used) : Finset (Fin (Fintype.card
    (⊤ : SimpleGraph P).edgeSet)) := by
  classical
  exact Finset.univ.filter (fun i => g.val ∈ (S.move i).gloves)

private theorem contactTimes_nonempty (g : S.used) :
    (contactTimes (S := S) g).Nonempty := by
  classical
  simpa [Schedule.used, contactTimes, Finset.Nonempty] using g.property

private noncomputable def firstTime (g : S.used) :=
  (contactTimes (S := S) g).min' (contactTimes_nonempty g)

private noncomputable def lastTime (g : S.used) :=
  (contactTimes (S := S) g).max' (contactTimes_nonempty g)

private theorem contact_at {g : S.used} {i}
    (h : i ∈ contactTimes (S := S) g) :
    ∃ s : Side A, ∃ p, s.1 = g.val ∧ (S.move i).touches s p := by
  classical
  exact (S.move i).mem_gloves_iff g.val |>.mp (Finset.mem_filter.mp h).2

private noncomputable def firstSide (g : S.used) : Side A :=
  (contact_at (Finset.min'_mem _ (contactTimes_nonempty g))).choose

private noncomputable def lastSide (g : S.used) : Side A :=
  (contact_at (Finset.max'_mem _ (contactTimes_nonempty g))).choose

private theorem firstSide_spec (g : S.used) :
    ∃ p, (firstSide g).1 = g.val ∧ (S.move (firstTime g)).touches (firstSide g) p :=
  (contact_at (Finset.min'_mem _ (contactTimes_nonempty g))).choose_spec

private theorem lastSide_spec (g : S.used) :
    ∃ p, (lastSide g).1 = g.val ∧ (S.move (lastTime g)).touches (lastSide g) p :=
  (contact_at (Finset.max'_mem _ (contactTimes_nonempty g))).choose_spec

private noncomputable def left (g : S.used) : Option P := owner S (g.val, false)
private noncomputable def right (g : S.used) : Option P := owner S (g.val, true)

private noncomputable def graph :=
  endpointGraph (left (S := S)) (right (S := S))

private noncomputable def component (z : Option P) : graph (S := S).ConnectedComponent :=
  (graph (S := S)).connectedComponentMk z

private noncomputable def firstMark (g : S.used) : Option P :=
  owner S (firstSide g)

private noncomputable def lastMark (g : S.used) : Option P :=
  owner S (lastSide g)

private theorem side_on_glove (g : S.used) (s : Side A) (hs : s.1 = g.val) :
    owner S s = left g ∨ owner S s = right g := by
  rcases s with ⟨a, b⟩
  change a = g.val at hs
  subst a
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem same_glove_component (a b : Side A) (hab : a.1 = b.1)
    (hg : a.1 ∈ S.used) :
    component (S := S) (owner S a) = component (S := S) (owner S b) := by
  let g : S.used := ⟨a.1, hg⟩
  have he := endpoint_component (left (S := S)) (right (S := S)) g
  rcases side_on_glove g a rfl with h | h <;>
    rcases side_on_glove g b hab.symm with k | k <;>
    rw [h, k]
  · exact he
  · exact he.symm

private theorem used_of_touches {i s p} (h : (S.move i).touches s p) : s.1 ∈ S.used :=
  (S.mem_used_iff _).2 ⟨i, s, p, rfl, h⟩

private theorem time_mem {i s p} (h : (S.move i).touches s p) :
    i ∈ contactTimes (S := S) ⟨s.1, used_of_touches h⟩ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((S.move i).mem_gloves_iff _).2
    ⟨s, p, rfl, h⟩⟩

private theorem opposite_of_ne {a b : Side A} (h : a.1 = b.1) (hne : a ≠ b) :
    a = flip b := by
  rcases a with ⟨g, u⟩
  rcases b with ⟨g', v⟩
  change g = g' at h
  subst g'
  cases u <;> cases v <;> first | rfl | exact (hne rfl).elim

private theorem touch_component (T : S.CleanTrace) {i j a b p q}
    (hp : (S.move i).touches a p) (hq : (S.move j).touches b q) (hab : a.1 = b.1) :
    component (S := S) (some p) = component (S := S) (some q) := by
  have h := same_glove_component a b hab (used_of_touches hp)
  rwa [owner_eq T hp, owner_eq T hq] at h

private theorem cross_contact (T : S.CleanTrace) {i a b p q}
    (hp : (S.move i).touches a p) (hq : (S.move i).touches b q)
    (hcomp : component (S := S) (some p) ≠ component (S := S) (some q))
    (hfirst : ∀ g : S.used, firstMark g ≠ some p)
    (hlast : ∀ g : S.used, lastMark g ≠ some q)
    (ha : ∀ s r, (S.move i).touches s r → s.1 = a.1 → s = a)
    (hb : ∀ s r, (S.move i).touches s r → s.1 = b.1 → s = b)
    (transfer : T.labels i.castSucc (flip a) ⊆ T.labels i.succ (flip b)) : False := by
  let ga : S.used := ⟨a.1, used_of_touches hp⟩
  let gb : S.used := ⟨b.1, used_of_touches hq⟩
  obtain ⟨r, hsa, hta⟩ := firstSide_spec ga
  obtain ⟨u, hsb, htb⟩ := lastSide_spec gb
  have hna : firstSide ga ≠ a := by
    intro h
    apply hfirst ga
    change owner S (firstSide ga) = some p
    rw [h, owner_eq T hp]
  have hnb : lastSide gb ≠ b := by
    intro h
    apply hlast gb
    change owner S (lastSide gb) = some q
    rw [h, owner_eq T hq]
  have hbefore : firstTime ga < i := by
    apply lt_of_le_of_ne (Finset.min'_le _ _ (time_mem hp))
    intro h
    change firstTime ga = i at h
    have hta_i : (S.move i).touches (firstSide ga) r := by
      rwa [h] at hta
    exact hna (ha _ _ hta_i hsa)
  have hafter : i < lastTime gb := by
    apply lt_of_le_of_ne (Finset.le_max' _ _ (time_mem hq))
    intro h
    change i = lastTime gb at h
    have htb_i : (S.move i).touches (lastSide gb) u := by
      rwa [← h] at htb
    exact hnb (hb _ _ htb_i hsb)
  have hta' : (S.move (firstTime ga)).touches (flip a) r :=
    opposite_of_ne hsa hna ▸ hta
  have htb' : (S.move (lastTime gb)).touches (flip b) u :=
    opposite_of_ne hsb hnb ▸ htb
  have hki : (firstTime ga).succ ≤ i.castSucc := by
    simpa [Fin.le_def] using hbefore
  have hij : i.succ ≤ (lastTime gb).castSucc := by
    simpa [Fin.le_def] using hafter
  have hr := T.monotone (flip a) hki ((T.step _).mem_of_touches hta')
  have hru : r = u := T.clean _ _ _ htb' (T.monotone (flip b) hij (transfer hr))
  apply hcomp
  exact (touch_component T hp hta' rfl).trans
    ((congrArg (component (S := S)) (congrArg some hru)).trans (touch_component T htb' hq rfl))

private theorem no_cross_edge (T : S.CleanTrace) {i p q}
    (hcomp : component (S := S) (some p) ≠ component (S := S) (some q))
    (hfirst : ∀ g : S.used, firstMark g ≠ some p)
    (hlast : ∀ g : S.used, lastMark g ≠ some q)
    (hedge : (S.move i).edge = s(p, q)) : False := by
  cases hm : S.move i with
  | one x y a =>
    have hx : (S.move i).touches a x := hm ▸ Or.inl ⟨rfl, rfl⟩
    have hy : (S.move i).touches (flip a) y := hm ▸ Or.inr ⟨rfl, rfl⟩
    have h := touch_component T hx hy rfl
    rw [hm, Move.edge] at hedge
    rcases Sym2.eq_iff.mp hedge with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
    · exact hcomp (hxp ▸ hyq ▸ h)
    · exact hcomp (hxq ▸ hyp ▸ h.symm)
  | two x y a b hab =>
    have hx : (S.move i).touches a x := hm ▸ Or.inl ⟨rfl, rfl⟩
    have hy : (S.move i).touches b y := hm ▸ Or.inr ⟨rfl, rfl⟩
    have hstep := T.step i
    rw [hm] at hstep
    rw [hm, Move.edge] at hedge
    have hg : a.1 ≠ b.1 := by
      intro hg
      have h := touch_component T hx hy hg
      rcases Sym2.eq_iff.mp hedge with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
      · exact hcomp (hxp ▸ hyq ▸ h)
      · exact hcomp (hxq ▸ hyp ▸ h.symm)
    have ha (s : Side A) (r : P) (ht : (S.move i).touches s r) (hs : s.1 = a.1) :
        s = a := by
      rw [hm, Move.touches] at ht
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hg (h ▸ hs.symm)).elim
    have hb (s : Side A) (r : P) (ht : (S.move i).touches s r) (hs : s.1 = b.1) :
        s = b := by
      rw [hm, Move.touches] at ht
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩
      · exact (hg (h ▸ hs)).elim
      · exact h
    rcases Sym2.eq_iff.mp hedge with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
    · refine cross_contact T (hxp ▸ hx) (hyq ▸ hy) hcomp hfirst hlast ha hb ?_
      rw [hstep.2.2.2.1]
      exact Set.subset_union_left
    · refine cross_contact T (hyp ▸ hy) (hxq ▸ hx) hcomp hfirst hlast hb ha ?_
      rw [hstep.2.2.1]
      exact Set.subset_union_right

end Lower

open Lower in
/-- Every clean schedule for the complete graph uses at least one fewer glove
than there are players. -/
theorem clean_complete_lower_bound (T : S.CleanTrace) :
    Fintype.card P - 1 ≤ S.cost := by
  classical
  by_contra! hlt
  have hcard : Fintype.card S.used + 2 < Fintype.card (Option P) := by
    rw [Fintype.card_coe, Fintype.card_option]
    change S.cost + 2 < Fintype.card P + 1
    omega
  have hfirst (g : S.used) : firstMark g = left g ∨ firstMark g = right g :=
    side_on_glove g (firstSide g) (firstSide_spec g).choose_spec.1
  have hlast (g : S.used) : lastMark g = left g ∨ lastMark g = right g :=
    side_on_glove g (lastSide g) (lastSide_spec g).choose_spec.1
  obtain ⟨x, y, hxy, hx, hy, hfx, hly⟩ :=
    exists_unmarked_of_card_add_two_lt left right firstMark lastMark none hfirst hlast hcard
  cases x with
  | none => exact hx rfl
  | some p =>
    cases y with
    | none => exact hy rfl
    | some q =>
      have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
      let e : (⊤ : SimpleGraph P).edgeSet := ⟨s(p, q), by simp [hpq]⟩
      obtain ⟨i, hi, _⟩ := S.covers e
      exact no_cross_edge T (i := i) hxy hfx hly hi

namespace Upper

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private abbrev Edge (n : ℕ) := (⊤ : SimpleGraph (Fin (n + 1))).edgeSet

private theorem castSucc_ne_last {n : ℕ} (g : Fin n) : g.castSucc ≠ Fin.last n := by
  intro h
  have hg := congrArg Fin.val h
  have := g.isLt
  simp only [Fin.val_castSucc, Fin.val_last] at hg
  omega

private def phaseEdge {n : ℕ} : Pair n ⊕ Fin n → Edge n
  | .inl a => ⟨s(a.val.1.castSucc, a.val.2.castSucc), by
      simpa using a.property.ne⟩
  | .inr g => ⟨s(Fin.last n, g.castSucc), by simp [castSucc_ne_last g, ne_comm]⟩

private theorem phaseEdge_bijective (n : ℕ) :
    Function.Bijective (phaseEdge (n := n)) := by
  constructor
  · intro a b h
    have h := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.mp h
        · congr
          exact Subtype.ext (Prod.ext (Fin.castSucc_injective _ h₁) (Fin.castSucc_injective _ h₂))
        · have ha := a.property
          have hb := b.property
          change a.val.1.castSucc = b.val.2.castSucc at h₁
          change a.val.2.castSucc = b.val.1.castSucc at h₂
          rw [← Fin.castSucc_injective _ h₁, ← Fin.castSucc_injective _ h₂] at hb
          exact (ha.not_gt hb).elim
      | inr b =>
        obtain ⟨h₁, _⟩ | ⟨_, h₂⟩ := Sym2.eq_iff.mp h
        · exact (castSucc_ne_last _ h₁).elim
        · exact (castSucc_ne_last _ h₂).elim
    | inr a =>
      cases b with
      | inl b =>
        obtain ⟨h₁, _⟩ | ⟨h₁, _⟩ := Sym2.eq_iff.mp h
        · exact (castSucc_ne_last _ h₁.symm).elim
        · exact (castSucc_ne_last _ h₁.symm).elim
      | inr b =>
        obtain ⟨_, h₂⟩ | ⟨h₁, _⟩ := Sym2.eq_iff.mp h
        · exact congrArg Sum.inr (Fin.castSucc_injective _ h₂)
        · exact (castSucc_ne_last _ h₁.symm).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : x ≠ y := by simpa using he
      suffices ∃ a, (phaseEdge a).val = s(x, y) by
        obtain ⟨a, ha⟩ := this
        exact ⟨a, Subtype.ext ha⟩
      clear he
      revert hxy
      refine Fin.lastCases ?_ (fun a => ?_) x
      · refine Fin.lastCases ?_ (fun b _ => ?_) y
        · exact fun h => (h rfl).elim
        · exact ⟨.inr b, rfl⟩
      · refine Fin.lastCases ?_ (fun b hxy => ?_) y
        · exact fun _ => ⟨.inr a, Sym2.eq_swap⟩
        · rcases lt_trichotomy a b with h | rfl | h
          · exact ⟨.inl ⟨(a, b), h⟩, rfl⟩
          · exact (hxy rfl).elim
          · exact ⟨.inl ⟨(b, a), h⟩, Sym2.eq_swap⟩

private noncomputable def phaseIndex (n : ℕ) :
    Pair n ⊕ Fin n ≃ Fin (Fintype.card (Edge n)) :=
  ((Fintype.equivFin (Pair n)).sumCongr (Equiv.refl (Fin n))).trans
    (finSumFinEquiv.trans (finCongr (by
      simpa using (Fintype.card_sum.symm.trans (Fintype.card_congr
        (Equiv.ofBijective phaseEdge (phaseEdge_bijective n)))))))

private theorem phaseIndex_lt {n : ℕ} (a : Pair n) (g : Fin n) :
    phaseIndex n (.inl a) < phaseIndex n (.inr g) := by
  change ((Fintype.equivFin (Pair n)) a).val < Fintype.card (Pair n) + g.val
  have := ((Fintype.equivFin (Pair n)) a).isLt
  omega

private def phaseMove {n : ℕ} : Pair n ⊕ Fin n → Move (Fin (n + 1)) (Fin n)
  | .inl a => .two a.val.1.castSucc a.val.2.castSucc (a.val.1, true) (a.val.2, true)
      (fun h => a.property.ne (congrArg Prod.fst h))
  | .inr g => .one (Fin.last n) g.castSucc (g, false)

private theorem phaseMove_edge {n : ℕ} (a : Pair n ⊕ Fin n) :
    (phaseMove a).edge = (phaseEdge a).val := by
  cases a <;> rfl

private noncomputable def schedule (n : ℕ) : Schedule (⊤ : SimpleGraph (Fin (n + 1))) (Fin n) where
  move i := phaseMove ((phaseIndex n).symm i)
  covers e := by
    obtain ⟨a, rfl⟩ := (phaseEdge_bijective n).2 e
    refine ⟨phaseIndex n a, by simp [phaseMove_edge], ?_⟩
    intro j hj
    let b := (phaseIndex n).symm j
    have hphase : phaseEdge b = phaseEdge a := by
      apply Subtype.ext
      simpa [b, phaseMove_edge] using hj
    have hba : b = a := (phaseEdge_bijective n).1 hphase
    calc
      j = phaseIndex n b := (phaseIndex n).apply_symm_apply j |>.symm
      _ = phaseIndex n a := congrArg (phaseIndex n) hba

private theorem schedule_move {n : ℕ} (a : Pair n ⊕ Fin n) :
    ((schedule n).move (phaseIndex n a)) = phaseMove a := by
  simp [schedule]

private def history {n : ℕ} (t : Fin (Fintype.card (Edge n) + 1))
    (s : Side (Fin n)) : Set (Fin (n + 1)) :=
  {p | ∃ j : Fin (Fintype.card (Edge n)), j.val < t.val ∧ ((schedule n).move j).touches s p}

private theorem history_step {n : ℕ} (i : Fin (Fintype.card (Edge n))) (s : Side (Fin n)) :
    history i.succ s =
      history i.castSucc s ∪ {p | ((schedule n).move i).touches s p} := by
  ext p
  change (∃ j : Fin (Fintype.card (Edge n)), j.val < i.val + 1 ∧
    ((schedule n).move j).touches s p) ↔
    (∃ j : Fin (Fintype.card (Edge n)), j.val < i.val ∧
      ((schedule n).move j).touches s p) ∨ ((schedule n).move i).touches s p
  constructor
  · rintro ⟨j, hj, ht⟩
    by_cases he : j = i
    · exact Or.inr (he ▸ ht)
    · have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
      exact Or.inl ⟨j, by omega, ht⟩
  · rintro (⟨j, hj, ht⟩ | ht)
    · exact ⟨j, by omega, ht⟩
    · exact ⟨i, by omega, ht⟩

private def intendedOwner {n : ℕ} (s : Side (Fin n)) : Fin (n + 1) :=
  if s.2 then s.1.castSucc else Fin.last n

private theorem touches_intended {n : ℕ} {s : Side (Fin n)} {p : Fin (n + 1)}
    {a : Pair n ⊕ Fin n} (h : (phaseMove a).touches s p) : p = intendedOwner s := by
  cases a with
  | inl a =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | inr g =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem outside_empty {n : ℕ} (a : Pair n) (g : Fin n) :
    history (phaseIndex n (.inl a)).castSucc (g, false) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨j, hj, ht⟩
  obtain ⟨b, rfl⟩ := (phaseIndex n).surjective j
  rw [schedule_move] at ht
  cases b with
  | inl b =>
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> cases congrArg Prod.snd h
  | inr b => exact (phaseIndex_lt a b).not_gt hj

private theorem transition {n : ℕ} (i : Fin (Fintype.card (Edge n))) :
    ((schedule n).move i).Transition (history i.castSucc) (history i.succ) := by
  obtain ⟨a, rfl⟩ := (phaseIndex n).surjective i
  rw [schedule_move]
  have hstep (s : Side (Fin n)) := history_step (phaseIndex n a) s
  simp only [schedule_move] at hstep
  cases a with
  | inl a =>
    have hne : a.val.1 ≠ a.val.2 := a.property.ne
    change (Move.two _ _ _ _ _).Transition _ _
    rw [Move.Transition]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep]
      simp [phaseMove, Move.touches, hne]
    · rw [hstep]
      simp [phaseMove, Move.touches, Ne.symm hne]
    · rw [hstep]
      simp [phaseMove, Move.touches, flip, outside_empty]
    · rw [hstep]
      simp [phaseMove, Move.touches, flip, outside_empty]
    · intro s hs ht _ _
      rw [hstep]
      simp [phaseMove, Move.touches, hs, ht]
  | inr g =>
    change (Move.one _ _ _).Transition _ _
    rw [Move.Transition]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      simp [phaseMove, Move.touches, flip]
    · rw [hstep]
      simp [phaseMove, Move.touches, flip]
    · intro s hs ht
      rw [hstep]
      simp [phaseMove, Move.touches, hs, ht]

private noncomputable def trace (n : ℕ) : (schedule n).CleanTrace where
  labels := history
  initial := by
    funext s
    ext p
    simp [history]
  step := transition
  clean i s p ht q hq := by
    obtain ⟨j, _, hj⟩ := hq
    have owner_eq (k : Fin (Fintype.card (Edge n))) (r : Fin (n + 1))
        (hk : ((schedule n).move k).touches s r) : r = intendedOwner s :=
      touches_intended (a := (phaseIndex n).symm k) hk
    exact (owner_eq j q hj).trans (owner_eq i p ht).symm

private theorem cost (n : ℕ) : (schedule n).cost = n := by
  classical
  have h : (schedule n).used = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro g
    apply ((schedule n).mem_used_iff g).mpr
    refine ⟨phaseIndex n (.inr g), (g, false), Fin.last n, rfl, ?_⟩
    rw [schedule_move]
    exact Or.inl ⟨rfl, rfl⟩
  rw [Schedule.cost, h, Finset.card_univ, Fintype.card_fin]

end Upper

/-- The possible costs of clean schedules for the complete graph on n players.
The glove type is arbitrary, and only gloves used in a schedule count. -/
def completeCosts (n : ℕ) : Set ℕ :=
  {k | ∃ (A : Type) (S : Schedule (⊤ : SimpleGraph (Fin n)) A),
    Nonempty S.CleanTrace ∧ S.cost = k}

/-- Byrne–Sherwood–Wilmarth, Conjecture 2. For positive order n, the least
used-glove cost of a clean handshake schedule for the complete graph is n - 1. -/
theorem complete_glove_number (n : ℕ) (hn : 0 < n) :
    IsLeast (completeCosts n) (n - 1) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    constructor
    · exact ⟨Fin n, Upper.schedule n, ⟨Upper.trace n⟩, Upper.cost n⟩
    · rintro k ⟨A, S, ⟨T⟩, rfl⟩
      simpa using clean_complete_lower_bound T

end D5.S3.Combinatorics.CleanHandshake

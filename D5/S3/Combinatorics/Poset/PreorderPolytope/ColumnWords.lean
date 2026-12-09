/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/ColumnWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/ColumnWords
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Encode canonical two-row chains by accepted column words. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.TwoRowChains
import Mathlib.Data.List.OfFn

namespace ClarkeDavisHigashitani

inductive Symbol
  | B | U | L | X | D
  deriving DecidableEq, Repr

/-- The Boolean state is false in S and true in A. -/
def Accept : Bool → List Symbol → Prop
  | state, [] => state = false
  | state, .B :: ws => Accept state ws
  | _, .U :: ws | _, .X :: ws => Accept false ws
  | _, .L :: ws => Accept true ws
  | state, .D :: ws => state = false ∧ Accept false ws

def Words (n : ℕ) := {ws : List Symbol // ws.length = n ∧ Accept false ws}

abbrev CanonicalMoves (n : ℕ) := {ms : List (Move n) // Canonical false 0 0 ms}

variable {n : ℕ}

def tagged (f : Fin n → Symbol) : List (Fin n × Symbol) :=
  List.ofFn fun i => (i, f i)

@[simp] theorem mem_tagged (f : Fin n → Symbol) (i : Fin n) (s : Symbol) :
    (i, s) ∈ tagged f ↔ f i = s := by
  simp [tagged, List.mem_ofFn]

theorem tagged_sorted (f : Fin n → Symbol) :
    (tagged f).Pairwise (fun x y => col x.1 < col y.1) := by
  rw [tagged, List.pairwise_ofFn]
  intro i j h
  exact Nat.succ_lt_succ h

@[simp] theorem tagged_map_snd (f : Fin n → Symbol) :
    (tagged f).map Prod.snd = List.ofFn f := by simp [tagged, List.map_ofFn, Function.comp_def]

def wordAt (w : Words n) (i : Fin n) : Symbol :=
  w.val.get (i.cast w.property.1.symm)

@[simp] theorem ofFn_wordAt (w : Words n) : List.ofFn (wordAt w) = w.val := by
  obtain ⟨ws, hw, ha⟩ := w
  subst n
  exact List.ofFn_get ws

@[simp] theorem wordAt_ofFn (f : Fin n → Symbol) (h : Accept false (List.ofFn f)) (i : Fin n) :
    wordAt (⟨List.ofFn f, List.length_ofFn, h⟩ : Words n) i = f i := by
  simp [wordAt]

/-- Emit upper endpoints immediately. Keep the lower endpoints of the
current segment in order, and emit them just before a mixed move or at
the end of the word. -/
def decodeTagged (ls : List (Fin n)) : List (Fin n × Symbol) → List (Move n)
  | [] => ls.map Move.L
  | (_, .B) :: xs => decodeTagged ls xs
  | (i, .U) :: xs => .U i :: decodeTagged ls xs
  | (i, .L) :: xs => decodeTagged (ls ++ [i]) xs
  | (i, .X) :: xs => .U i :: decodeTagged (ls ++ [i]) xs
  | (i, .D) :: xs => ls.map Move.L ++ .M i :: decodeTagged [] xs

private theorem prepend_lowers (ls : List (Fin n)) (tail : List (Move n))
    (a b : ℕ) (phase : Bool) (hs : ls.Pairwise (fun i j => col i < col j))
    (hb : ∀ i ∈ ls, b < col i ∧ col i ≤ a)
    (ht : ∀ b' ≤ a, Canonical true a b' tail) (hba : b ≤ a) :
    Canonical phase a b (ls.map Move.L ++ tail) := by
  induction ls generalizing b phase with
  | nil =>
    cases phase
    · exact (ht b hba).free
    · exact ht b hba
  | cons i ls ih =>
    have hi := hb i (by simp)
    have hsp := List.pairwise_cons.mp hs
    refine ⟨fun _ => rfl, hi, ih (col i) true hsp.2 (fun j hj => ?_) hi.2⟩
    exact ⟨hsp.1 j hj, (hb j (by simp [hj])).2⟩

private theorem decodeTagged_canonical (xs : List (Fin n × Symbol)) (ls : List (Fin n))
    (state : Bool) (base a b : ℕ) (hba : b ≤ a) (hab : a ≤ base)
    (hx : xs.Pairwise (fun x y => col x.1 < col y.1))
    (hbase : ∀ x ∈ xs, base < col x.1)
    (hl : ls.Pairwise (fun i j => col i < col j))
    (hls : ∀ i ∈ ls, b < col i ∧ col i ≤ base)
    (hstate : state = false → ∀ i ∈ ls, col i ≤ a)
    (haccept : Accept state (xs.map Prod.snd)) :
    Canonical false a b (decodeTagged ls xs) := by
  induction xs generalizing ls state base a b with
  | nil =>
    have ht : state = false := haccept
    simpa only [List.append_nil, decodeTagged] using prepend_lowers ls [] a b false hl
      (fun i hi => ⟨(hls i hi).1, hstate ht i hi⟩) (fun _ _ => trivial) hba
  | cons p xs ih =>
    obtain ⟨i,s⟩ := p
    have hb : base < col i := hbase (i,s) (by simp)
    have hpair := List.pairwise_cons.mp hx
    have hn : a < col i := hab.trans_lt hb
    have hnext : ∀ x ∈ xs, col i < col x.1 := hpair.1
    have hls' : ∀ j ∈ ls, b < col j ∧ col j ≤ col i :=
      fun j hj => ⟨(hls j hj).1, (hls j hj).2.trans hb.le⟩
    have hl' : (ls ++ [i]).Pairwise (fun u v => col u < col v) := by
      refine List.pairwise_append.mpr ⟨hl, by simp, ?_⟩
      intro u hu v hv
      obtain rfl := List.mem_singleton.mp hv
      exact (hls u hu).2.trans_lt hb
    have hls'' : ∀ j ∈ ls ++ [i], b < col j ∧ col j ≤ col i := by
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hls' j hj
      · obtain rfl := List.mem_singleton.mp hj
        exact ⟨hba.trans_lt hn, le_rfl⟩
    cases s with
    | B =>
      exact ih ls state base a b hba hab hpair.2
        (fun x hx' => hbase x (by simp [hx'])) hl hls hstate haccept
    | U =>
      exact ⟨by simp, hn, ih ls false (col i) (col i) b (hba.trans hn.le) le_rfl
        hpair.2 hnext hl hls' (fun _ j hj => (hls' j hj).2) haccept⟩
    | L =>
      exact ih (ls ++ [i]) true (col i) a b hba hn.le hpair.2 hnext hl' hls''
        (by simp) haccept
    | X =>
      exact ⟨by simp, hn, ih (ls ++ [i]) false (col i) (col i) b (hba.trans hn.le) le_rfl
        hpair.2 hnext hl' hls'' (fun _ j hj => (hls'' j hj).2) haccept⟩
    | D =>
      have hh : state = false ∧ Accept false (xs.map Prod.snd) := haccept
      have hdec := ih [] false (col i) (col i) (col i) le_rfl le_rfl hpair.2 hnext
        (by simp) (by simp) (by simp) hh.2
      exact prepend_lowers ls (.M i :: decodeTagged [] xs) a b false hl
        (fun j hj => ⟨(hls j hj).1, hstate hh.1 j hj⟩)
        (fun _ _ => ⟨fun _ => rfl, hn, hdec⟩) hba

def decodeWord (w : Words n) : CanonicalMoves n :=
  ⟨decodeTagged [] (tagged (wordAt w)), by
    apply decodeTagged_canonical (state := false) (base := 0)
    · rfl
    · rfl
    · exact tagged_sorted _
    · exact fun x _ => col_pos x.1
    · simp
    · simp
    · simp
    · simpa using w.property.2⟩

@[simp] theorem mem_decodeTagged_U (i : Fin n) (ls : List (Fin n))
    (xs : List (Fin n × Symbol)) :
    Move.U i ∈ decodeTagged ls xs ↔ (i, .U) ∈ xs ∨ (i, .X) ∈ xs := by
  induction xs generalizing ls with
  | nil => simp [decodeTagged, List.mem_map]
  | cons p xs ih =>
    obtain ⟨j,s⟩ := p
    cases s <;> simp [decodeTagged, ih, Prod.mk.injEq, eq_comm, or_left_comm, or_assoc]

@[simp] theorem mem_decodeTagged_L (i : Fin n) (ls : List (Fin n))
    (xs : List (Fin n × Symbol)) :
    Move.L i ∈ decodeTagged ls xs ↔ i ∈ ls ∨ (i, .L) ∈ xs ∨ (i, .X) ∈ xs := by
  induction xs generalizing ls with
  | nil => simp [decodeTagged, List.mem_map]
  | cons p xs ih =>
    obtain ⟨j,s⟩ := p
    cases s <;> simp [decodeTagged, ih, List.mem_map, Prod.mk.injEq, eq_comm, or_assoc, or_left_comm]

@[simp] theorem mem_decodeTagged_M (i : Fin n) (ls : List (Fin n))
    (xs : List (Fin n × Symbol)) :
    Move.M i ∈ decodeTagged ls xs ↔ (i, .D) ∈ xs := by
  induction xs generalizing ls with
  | nil => simp [decodeTagged, List.mem_map]
  | cons p xs ih =>
    obtain ⟨j,s⟩ := p
    cases s <;> simp [decodeTagged, ih, List.mem_map, Prod.mk.injEq, eq_comm]

@[simp] theorem mem_decodeWord_U (w : Words n) (i : Fin n) :
    Move.U i ∈ (decodeWord w).val ↔ wordAt w i = .U ∨ wordAt w i = .X := by
  simp [decodeWord]

@[simp] theorem mem_decodeWord_L (w : Words n) (i : Fin n) :
    Move.L i ∈ (decodeWord w).val ↔ wordAt w i = .L ∨ wordAt w i = .X := by
  simp [decodeWord]

@[simp] theorem mem_decodeWord_M (w : Words n) (i : Fin n) :
    Move.M i ∈ (decodeWord w).val ↔ wordAt w i = .D := by
  simp [decodeWord]


private def startBound (a b : ℕ) : Move n → Prop
  | .U i | .M i => a < col i
  | .L i => b < col i

private theorem startBound_of_mem {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a)
    (hn : a ≤ n) (hv : Valid a b ms) {m : Move n} (hm : m ∈ ms) :
    startBound a b m := by
  induction ms generalizing a b with
  | nil => simp at hm
  | cons k ms ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · cases m with
      | U i | M i => exact hv.1
      | L i => exact hv.1.1
    · have h := Move.next_bounds hba hn hv.1
      have ht := ih h.2.2.1 h.2.2.2 hv.2 hm
      cases m with
      | U i | M i => exact h.2.1.trans_lt ht
      | L i => exact h.1.trans_lt ht

private theorem mixed_disjoint {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a)
    (hn : a ≤ n) (hv : Valid a b ms) {i : Fin n} (hi : .M i ∈ ms) :
    .U i ∉ ms ∧ .L i ∉ ms := by
  induction ms generalizing a b with
  | nil => simp at hi
  | cons m ms ih =>
    have hb := Move.next_bounds hba hn hv.1
    rcases List.mem_cons.mp hi with hi | hi
    · subst m
      constructor <;> intro h <;> rw [List.mem_cons] at h <;>
        rcases h with h | h
      · cases h
      · exact (lt_irrefl (col i)) (startBound_of_mem hb.2.2.1 hb.2.2.2 hv.2 h)
      · cases h
      · exact (lt_irrefl (col i)) (startBound_of_mem hb.2.2.1 hb.2.2.2 hv.2 h)
    · obtain ⟨hu, hl⟩ := ih hb.2.2.1 hb.2.2.2 hv.2 hi
      have hafter : (m.next a b).1 < col i :=
        startBound_of_mem hb.2.2.1 hb.2.2.2 hv.2 hi
      constructor <;> intro h <;> rw [List.mem_cons] at h <;>
        rcases h with h | h
      · subst m
        exact (lt_irrefl (col i)) hafter
      · exact hu h
      · subst m
        have hs : col i ≤ a := hv.1.2
        exact (not_lt_of_ge hs) hafter
      · exact hl h

private theorem mixed_before_upper {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a)
    (hn : a ≤ n) (hc : Canonical true a b ms) {i : Fin n} (hi : .U i ∈ ms) :
    ∃ j, .M j ∈ ms ∧ col j < col i := by
  induction ms generalizing a b with
  | nil => simp at hi
  | cons m ms ih =>
    have hb := Move.next_bounds hba hn hc.2.1
    cases m with
    | U j => cases hc.1 rfl
    | L j =>
      have ht : .U i ∈ ms := by simpa using hi
      obtain ⟨k, hk, hki⟩ := ih hb.2.2.1 hb.2.2.2 hc.2.2 ht
      exact ⟨k, List.mem_cons_of_mem _ hk, hki⟩
    | M j =>
      have ht : .U i ∈ ms := by simpa using hi
      exact ⟨j, by simp, startBound_of_mem hb.2.2.1 hb.2.2.2 hc.2.2.valid ht⟩

/-- Two canonical chains with the same endpoint marks have the same moves
in the same order. A discrepancy U/L would force a mixed endpoint between
them in one chain and in the opposite order in the other chain. -/
theorem canonical_eq_of_marks {a b : ℕ} {ms ys : List (Move n)} {s t : Bool}
    (hb : b ≤ a) (hn : a ≤ n) (hm : Canonical s a b ms) (hy : Canonical t a b ys)
    (he : ∀ m : Move n, m ∈ ms ↔ m ∈ ys) : ms = ys := by
  induction ms generalizing ys s t a b with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have h := (he y).mpr (by simp); simp at h
  | cons m ms ih =>
    cases ys with
    | nil => have h := (he m).mp (by simp); simp at h
    | cons y ys =>
      have bm := Move.next_bounds hb hn hm.2.1
      have by' := Move.next_bounds hb hn hy.2.1
      have hsame : m = y := by
        by_contra hne
        have h₁ : m ∈ ys := (List.mem_cons.mp ((he m).mp (by simp))).resolve_left hne
        have h₂ : y ∈ ms := (List.mem_cons.mp ((he y).mpr (by simp))).resolve_left (Ne.symm hne)
        have ht₁ := startBound_of_mem by'.2.2.1 by'.2.2.2 hy.2.2.valid h₁
        have ht₂ := startBound_of_mem bm.2.2.1 bm.2.2.2 hm.2.2.valid h₂
        have illegalUL (i j : Fin n) (left right : List (Move n))
            (hl : Canonical false a b (.U i :: left))
            (hr : Canonical true a (col j) right)
            (hj : col j ≤ a)
            (hU : .U i ∈ right)
            (he' : ∀ k : Move n, k ∈ (.U i :: left) ↔ k ∈ (.L j :: right)) : False := by
          obtain ⟨k, hk, hki⟩ := mixed_before_upper hj hn hr hU
          have hkm : .M k ∈ left := by
            have hp := (he' (.M k)).mpr (List.mem_cons_of_mem _ hk)
            simpa using hp
          have hbounds := Move.next_bounds hb hn hl.2.1
          have hcontra : col i < col k :=
            startBound_of_mem hbounds.2.2.1 hbounds.2.2.2 hl.2.2.valid hkm
          exact (not_lt_of_ge hki.le) hcontra
        cases m <;> cases y <;> simp only [startBound, Move.next] at ht₁ ht₂
        case U.L => exact illegalUL _ _ _ _ hm.free hy.2.2 hy.2.1.2 h₁ he
        case L.U => exact illegalUL _ _ _ _ hy.free hm.2.2 hm.2.1.2 h₂ (fun k => (he k).symm)
        case L.M =>
          have hle := hm.2.1.2
          change a < col _ at ht₂
          omega
        case M.L =>
          have hle := hy.2.1.2
          change a < col _ at ht₁
          omega
        all_goals omega
      subst y
      refine congrArg (m :: ·) (ih bm.2.2.1 bm.2.2.2 hm.2.2 hy.2.2 (fun k => ?_))
      by_cases hk : k = m
      · subst k
        have noRepeat (tail : List (Move n))
            (ht : Valid (m.next a b).1 (m.next a b).2 tail) : m ∉ tail := by
          intro hm'
          have hh := startBound_of_mem bm.2.2.1 bm.2.2.2 ht hm'
          cases m <;> exact (lt_irrefl _) hh
        exact iff_of_false (noRepeat ms hm.2.2.valid) (noRepeat ys hy.2.2.valid)
      · simpa [hk] using he k

/-- Each lower endpoint has an upper endpoint at or to its right in its
mixed-move segment, unless the starting upper boundary already covers it. -/
private theorem upper_witness {a b : ℕ} {ms : List (Move n)} (hba : b ≤ a)
    (hn : a ≤ n) (hv : Valid a b ms) {i : Fin n} (hi : .L i ∈ ms) :
    col i ≤ a ∨
      ∃ j, .U j ∈ ms ∧ col i ≤ col j ∧
        ∀ k, .M k ∈ ms → col k < col i ∨ col j < col k := by
  induction ms generalizing a b with
  | nil => simp at hi
  | cons m ms ih =>
    have hb := Move.next_bounds hba hn hv.1
    rcases List.mem_cons.mp hi with he | hi
    · subst m
      exact .inl hv.1.2
    · have hw := ih hb.2.2.1 hb.2.2.2 hv.2 hi
      cases m with
      | U j =>
        rcases hw with h | ⟨k, hk, hki, hmix⟩
        · refine .inr ⟨j, by simp, h, fun k hk => .inr ?_⟩
          have ht : .M k ∈ ms := by simpa using hk
          exact startBound_of_mem hb.2.2.1 hb.2.2.2 hv.2 ht
        · exact .inr ⟨k, by simp [hk], hki, fun d hd => hmix d (by simpa using hd)⟩
      | L j =>
        rcases hw with h | ⟨k, hk, hki, hmix⟩
        · exact .inl h
        · exact .inr ⟨k, by simp [hk], hki, fun d hd => hmix d (by simpa using hd)⟩
      | M j =>
        have hij : col j < col i := startBound_of_mem hb.2.2.1 hb.2.2.2 hv.2 (m := .L i) (by simpa using hi)
        rcases hw with h | ⟨k, hk, hki, hmix⟩
        · exact (not_lt_of_ge h hij).elim
        · refine .inr ⟨k, by simp [hk], hki, fun d hd => ?_⟩
          rcases List.mem_cons.mp hd with hd | hd
          · cases hd
            exact .inl hij
          · exact hmix d hd


private def UpperBeforeD : List Symbol → Prop
  | .U :: _ | .X :: _ => True
  | .B :: ws | .L :: ws => UpperBeforeD ws
  | [] | .D :: _ => False

private theorem upperBeforeD_of_tag {xs : List (Fin n × Symbol)} {j : Fin n}
    (hs : xs.Pairwise (fun x y => col x.1 < col y.1))
    (hj : (j,.U) ∈ xs ∨ (j,.X) ∈ xs)
    (hd : ∀ d, (d,.D) ∈ xs → col j < col d) :
    UpperBeforeD (xs.map Prod.snd) := by
  induction xs with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨i,s⟩ := x
    have ht (h : (j,.U) ∈ xs ∨ (j,.X) ∈ xs) :
        UpperBeforeD (xs.map Prod.snd) :=
      ih (List.pairwise_cons.mp hs).2 h (fun d h => hd d (List.mem_cons_of_mem _ h))
    cases s with
    | B => exact ht (by simpa using hj)
    | L => exact ht (by simpa using hj)
    | U => trivial
    | X => trivial
    | D =>
      have h := hd i (by simp)
      have h' : (j,.U) ∈ xs ∨ (j,.X) ∈ xs := by simpa using hj
      rcases h' with hU | hX
      · exact (not_lt_of_ge ((List.pairwise_cons.mp hs).1 (j,.U) hU).le) h
      · exact (not_lt_of_ge ((List.pairwise_cons.mp hs).1 (j,.X) hX).le) h

private def HasLaterUpper (xs : List (Fin n × Symbol)) : Prop :=
  ∀ i, (i,.L) ∈ xs →
    ∃ j, col i < col j ∧ ((j,.U) ∈ xs ∨ (j,.X) ∈ xs) ∧
      ∀ d, (d,.D) ∈ xs → col d < col i ∨ col j < col d

private theorem accept_of_later_upper (xs : List (Fin n × Symbol)) (state : Bool)
    (hs : xs.Pairwise (fun x y => col x.1 < col y.1))
    (ha : state = true → UpperBeforeD (xs.map Prod.snd))
    (hL : HasLaterUpper xs) : Accept state (xs.map Prod.snd) := by
  induction xs generalizing state with
  | nil =>
    cases state
    · rfl
    · exact (ha rfl).elim
  | cons x xs ih =>
    obtain ⟨i,s⟩ := x
    have hp := List.pairwise_cons.mp hs
    have htail : HasLaterUpper xs := by
      intro j hj
      obtain ⟨k, hjk, hk, hkd⟩ := hL j (List.mem_cons_of_mem _ hj)
      have hne : k ≠ i := fun h => by
        subst k
        exact (not_lt_of_ge (hp.1 (j,.L) hj).le) hjk
      have ht : (k,.U) ∈ xs ∨ (k,.X) ∈ xs := by
        rcases hk with h | h
        · exact .inl ((List.mem_cons.mp h).resolve_left (fun he => hne (congrArg Prod.fst he)))
        · exact .inr ((List.mem_cons.mp h).resolve_left (fun he => hne (congrArg Prod.fst he)))
      exact ⟨k, hjk, ht, fun d hd => hkd d (List.mem_cons_of_mem _ hd)⟩
    cases s with
    | B => exact ih state hp.2 ha htail
    | U => exact ih false hp.2 (by simp) htail
    | X => exact ih false hp.2 (by simp) htail
    | D =>
      have hfalse : state = false := by
        cases state
        · rfl
        · exact (ha rfl).elim
      exact ⟨hfalse, ih false hp.2 (by simp) htail⟩
    | L =>
      obtain ⟨j, hij, hj, hd⟩ := hL i (by simp)
      have hj' : (j,.U) ∈ xs ∨ (j,.X) ∈ xs := by simpa using hj
      have hd' (d : Fin n) (hh : (d,.D) ∈ xs) : col j < col d :=
        (hd d (List.mem_cons_of_mem _ hh)).resolve_left (not_lt_of_ge (hp.1 (d,.D) hh).le)
      exact ih true hp.2 (fun _ => upperBeforeD_of_tag hp.2 hj' hd') htail

/-- The column of a mixed endpoint is D. Elsewhere the upper and lower
endpoint marks specify U, L or X, and an unmarked column is B. -/
def mark (ms : List (Move n)) (i : Fin n) : Symbol :=
  if .M i ∈ ms then .D
  else if .U i ∈ ms then (if .L i ∈ ms then .X else .U)
  else if .L i ∈ ms then .L else .B

private theorem mark_spec {ms : List (Move n)} (hm : Valid 0 0 ms) (i : Fin n) :
    (mark ms i = .U ∨ mark ms i = .X ↔ .U i ∈ ms) ∧
    (mark ms i = .L ∨ mark ms i = .X ↔ .L i ∈ ms) ∧
    (mark ms i = .D ↔ .M i ∈ ms) := by
  by_cases hM : .M i ∈ ms
  · obtain ⟨hu, hl⟩ := mixed_disjoint le_rfl (Nat.zero_le n) hm hM
    simp [mark, hM, hu, hl]
  · by_cases hU : .U i ∈ ms <;> by_cases hL : .L i ∈ ms <;> simp [mark, hM, hU, hL]

theorem marks_accepted {ms : List (Move n)} (hv : Valid 0 0 ms) :
    Accept false (List.ofFn (mark ms)) := by
  rw [← tagged_map_snd]
  apply accept_of_later_upper _ _ (tagged_sorted _) (by simp)
  intro i hi
  have hm : mark ms i = .L := (mem_tagged _ _ _).mp hi
  have hl : .L i ∈ ms := (mark_spec hv i).2.1.mp (.inl hm)
  obtain h | ⟨j, hj, hij, hmix⟩ := upper_witness le_rfl (Nat.zero_le n) hv hl
  · exact (not_lt_of_ge h (col_pos i)).elim
  · have hne : col i ≠ col j := fun he => by
      have hEq := col_injective he
      subst j
      have hu := (mark_spec hv i).1.mpr hj
      rw [hm] at hu
      simp at hu
    have hu : mark ms j = .U ∨ mark ms j = .X := (mark_spec hv j).1.mpr hj
    refine ⟨j, lt_of_le_of_ne hij hne, by simpa using hu, fun k hk => hmix k ?_⟩
    exact (mark_spec hv k).2.2.mp ((mem_tagged _ _ _).mp hk)

def encodeMoves (ms : CanonicalMoves n) : Words n :=
  ⟨List.ofFn (mark ms.val), List.length_ofFn, marks_accepted ms.property.valid⟩

@[simp] theorem wordAt_encodeMoves (ms : CanonicalMoves n) (i : Fin n) :
    wordAt (encodeMoves ms) i = mark ms.val i := by
  simp only [wordAt, encodeMoves, List.get_eq_getElem, List.getElem_ofFn]
  exact congrArg (mark ms.val) (Fin.ext rfl)

theorem decode_encodeMoves (ms : CanonicalMoves n) : decodeWord (encodeMoves ms) = ms := by
  apply Subtype.ext
  apply canonical_eq_of_marks le_rfl (Nat.zero_le n) (decodeWord (encodeMoves ms)).property ms.property
  intro m
  cases m with
  | U i =>
    rw [mem_decodeWord_U]
    simpa only [wordAt_encodeMoves] using (mark_spec ms.property.valid i).1
  | L i =>
    rw [mem_decodeWord_L]
    simpa only [wordAt_encodeMoves] using (mark_spec ms.property.valid i).2.1
  | M i =>
    rw [mem_decodeWord_M]
    simpa only [wordAt_encodeMoves] using (mark_spec ms.property.valid i).2.2

private theorem mark_decodeWord (w : Words n) (i : Fin n) :
    mark (decodeWord w).val i = wordAt w i := by
  unfold mark
  simp only [mem_decodeWord_M, mem_decodeWord_U, mem_decodeWord_L]
  cases wordAt w i <;> simp

theorem encode_decodeWord (w : Words n) : encodeMoves (decodeWord w) = w := by
  apply Subtype.ext
  change List.ofFn (mark (decodeWord w).val) = w.val
  simp only [show mark (decodeWord w).val = wordAt w from funext (mark_decodeWord w), ofFn_wordAt]

def canonicalMovesWordEquiv (n : ℕ) : CanonicalMoves n ≃ Words n where
  toFun := encodeMoves
  invFun := decodeWord
  left_inv := decode_encodeMoves
  right_inv := encode_decodeWord

end ClarkeDavisHigashitani

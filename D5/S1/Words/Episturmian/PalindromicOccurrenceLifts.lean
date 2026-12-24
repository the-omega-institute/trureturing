/- GID: D5/S1/Words/Episturmian/PalindromicOccurrenceLifts
   generality: G
   mirror-B: D5/B/S1/Words/Episturmian/PalindromicOccurrenceLifts
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Marked occurrence starts and palindrome descent -/

/-
Released under the Apache 2.0 license as described in the repository LICENSE.
-/
import D5.S1.Words.Episturmian.BoundedPowers

/-! Marked palindrome starts for elementary episturmian morphisms and their
transport through the directive images of a standard word. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Episturmian.PalindromicOccurrenceLifts

open D5.S1.Words.AbelianBorders.AbelianBorderQuestionDefs (factor)
open D5.S1.Words.MBonacciSentinelDesubstitution (factor_len factor_add factor_get)
open D5.S1.Words.Episturmian.MorphicDecomposition
open D5.S1.Words.Episturmian.BoundedPowers

variable {d : Nat}

/-- Occurrences are indexed by their starts, with no restriction on their ends. -/
def Occurrence (w : Nat → Fin d) (p : List (Fin d)) (q : Nat) : Prop :=
  factor w q p.length = p

/-- The first letter of a nonempty occurrence agrees with the word at its start. -/
theorem occurrence_head {w : Nat → Fin d} {b : Fin d} {r : List (Fin d)} {j : Nat}
    (h : Occurrence w (b :: r) j) : w j = b := by
  have hhead := congrArg (fun p : List (Fin d) => p[0]?) h
  have hi : 0 < (b :: r).length := by simp
  simpa [List.getElem?_eq_getElem, factor_get, factor_len, hi] using hhead

/-- The start of source letter `j` in its elementary image. -/
def markedStart (source : Nat → Fin d) (a : Fin d) (j : Nat) : Nat :=
  (imagePrefix source (letterImage a) j).length

/-- The elementary interior lift is obtained by deleting both outer markers. -/
def interiorLift (a : Fin d) (p : List (Fin d)) : List (Fin d) :=
  (Hword a p).tail.dropLast

private theorem image_pos (a z : Fin d) : 0 < (letterImage a z).length := by
  by_cases h : z = a <;> simp [letterImage, h]

theorem markedStart_strictMono (source : Nat → Fin d) (a : Fin d) :
    StrictMono (markedStart source a) :=
  imagePrefix_length_strictMono source (letterImage a) (image_pos a)

private theorem markedStart_add (source : Nat → Fin d) (a : Fin d) (j n : Nat) :
    markedStart source a (j+n) =
      markedStart source a j + (Lword a (factor source j n)).length := by
  unfold markedStart
  rw [imagePrefix_add, List.length_append]
  simp [imagePrefix, Lword, factor]

private theorem at_markedStart {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) (j : Nat) :
    target (markedStart source a j) = a := by
  have h := morphicImage_block_get source target (letterImage a) hi j 0 (image_pos a _)
  by_cases hz : source j = a <;> simpa [markedStart, letterImage, hz] using h

private theorem marked_position {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) (q : Nat) :
    (target q = a ∧ ∃ j, q = markedStart source a j) ∨
      (target q ≠ a ∧ ∃ j, q = markedStart source a j + 1 ∧ target q = source j) := by
  obtain ⟨j, r, hr, he, hletter⟩ :=
    morphicImage_block_position source target (letterImage a) hi (image_pos a) q
  change q = markedStart source a j + r at he
  by_cases hzero : r = 0
  · have he' : q = markedStart source a j := by simpa [hzero] using he
    exact Or.inl ⟨he' ▸ at_markedStart hi j, j, he'⟩
  · have hz : source j ≠ a := by
      intro h
      have hr' : r < 1 := by simpa [letterImage, h] using hr
      omega
    have hr' : r < 2 := by simpa [letterImage, hz] using hr
    have hone : r = 1 := by omega
    subst r
    have hq : target q = source j := by simpa [letterImage, hz] using hletter
    exact Or.inr ⟨fun h => hz (hq.symm.trans h), j, he, hq⟩

private theorem occ_append {w : Nat → Fin d} (u v : List (Fin d)) (q : Nat) :
    Occurrence w (u ++ v) q ↔ Occurrence w u q ∧ Occurrence w v (q+u.length) := by
  unfold Occurrence
  rw [List.length_append, factor_add]
  constructor
  · intro h
    exact List.append_inj h (factor_len w q u.length)
  · rintro ⟨hu, hv⟩
    rw [hu, hv]

private theorem occ_singleton {w : Nat → Fin d} {a : Fin d} {q : Nat} :
    Occurrence w [a] q ↔ w q = a := by simp [Occurrence, factor]

private theorem occ_Hword_at {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) (j n : Nat) :
    Occurrence target (Hword a (factor source j n)) (markedStart source a j) := by
  have hs := morphicImage_shift source target (letterImage a) hi j n
  have ho : Occurrence target (Lword a (factor source j n)) (markedStart source a j) := by
    simpa [Occurrence, markedStart, Lword, factor] using hs
  apply (occ_append _ _ _).mpr
  exact ⟨ho, occ_singleton.mpr (markedStart_add source a j n ▸ at_markedStart hi (j+n))⟩

private theorem decode_boundary {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) {p : List (Fin d)} {q : Nat}
    (hp : p ≠ []) (ho : Occurrence target p q)
    (hstart : target q = a) (hend : target (q+(p.length-1)) = a) :
    ∃ j n, q = markedStart source a j ∧ p = Hword a (factor source j n) := by
  obtain ⟨j, hj⟩ : ∃ j, q = markedStart source a j := by
    rcases marked_position hi q with h | h
    · exact h.2
    · exact (h.1 hstart).elim
  obtain ⟨k, hk⟩ : ∃ k, q+(p.length-1) = markedStart source a k := by
    rcases marked_position hi (q+(p.length-1)) with h | h
    · exact h.2
    · exact (h.1 hend).elim
  have hjk : j ≤ k := (markedStart_strictMono source a).le_iff_le.mp (by omega)
  have hn := markedStart_add source a j (k-j)
  rw [Nat.add_sub_of_le hjk] at hn
  have hlen : (Hword a (factor source j (k-j))).length = p.length := by
    have hp' := List.length_pos_iff.mpr hp
    simp only [Hword, List.length_append, List.length_singleton]
    omega
  have h := occ_Hword_at hi j (k-j)
  unfold Occurrence at ho h
  rw [hlen, ← hj, ho] at h
  exact ⟨j, k-j, hj, h⟩

/-- Every occurrence of a boundary lift is at a source boundary. The source
word may be empty and need not be palindromic. -/
theorem boundary_occurrence_map {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) (p : List (Fin d)) (q : Nat) :
    Occurrence target (Hword a p) q ↔
      ∃ j, q = markedStart source a j ∧ Occurrence source p j := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Hword_starts a p
    have hstart : target q = a := by
      have h' : Occurrence target ([a] ++ r) q := by rwa [hr] at h
      exact occ_singleton.mp ((occ_append [a] r q).mp h').1
    have hend : target (q+((Hword a p).length-1)) = a := by
      simpa [Hword] using occ_singleton.mp ((occ_append (Lword a p) [a] q).mp h).2
    obtain ⟨j, n, hj, he⟩ := decode_boundary hi (by simp [Hword]) h hstart hend
    have hp := Hword_injective a he
    have hn : p.length = n := by rw [hp, factor_len]
    exact ⟨j, hj, by unfold Occurrence; rw [hn, ← hp]⟩
  · rintro ⟨j, rfl, hj⟩
    change factor source j p.length = p at hj
    simpa only [hj] using occ_Hword_at hi j p.length

private theorem Hword_cons_nonmarker (a b : Fin d) (r : List (Fin d))
    (hb : b ≠ a) :
    Hword a (b :: r) = [a] ++ (b :: Lword a r) ++ [a] := by
  simp [Hword, Lword, letterImage, hb]

theorem interiorLift_cons (a b : Fin d) (r : List (Fin d)) (hb : b ≠ a) :
    interiorLift a (b :: r) = b :: Lword a r := by
  rw [interiorLift, Hword_cons_nonmarker a b r hb]
  exact List.dropLast_concat

private theorem Hword_flank (a b : Fin d) (r : List (Fin d)) (hb : b ≠ a) :
    Hword a (b :: r) = [a] ++ interiorLift a (b :: r) ++ [a] := by
  rw [interiorLift_cons a b r hb, Hword_cons_nonmarker a b r hb]

/-- Symmetric trimming preserves and reflects palindromicity. -/
theorem interior_palindrome_iff (a b : Fin d) (r : List (Fin d)) (hb : b ≠ a) :
    List.Palindrome (interiorLift a (b :: r)) ↔ List.Palindrome (b :: r) := by
  have h := Hword_palindrome_iff a (b :: r)
  rw [Hword_flank a b r hb] at h
  simpa [List.Palindrome.iff_reverse_eq, List.reverse_append, List.append_assoc] using h

private theorem occ_palindrome_endpoints {w : Nat → Fin d} {b : Fin d}
    {r : List (Fin d)} {q : Nat} (hp : List.Palindrome (b :: r))
    (ho : Occurrence w (b :: r) q) :
    w q = b ∧ w (q+r.length) = b := by
  have hfirst := ((occ_append [b] r q).mp ho).1
  have hrev : r.reverse ++ [b] = b :: r := by simpa using hp.reverse_eq
  have hlast := ((occ_append r.reverse [b] q).mp (hrev.symm ▸ ho)).2
  exact ⟨occ_singleton.mp hfirst, by simpa using occ_singleton.mp hlast⟩

private theorem nonmarker_flanks {source target : Nat → Fin d} {a : Fin d}
    (hi : MorphicImage source target (letterImage a)) {q : Nat} (hq : target q ≠ a) :
    ∃ j, q = markedStart source a j + 1 ∧ target (q+1) = a := by
  rcases marked_position hi q with h | ⟨_, j, hj, hletter⟩
  · exact (hq h.1).elim
  · have hz : source j ≠ a := hletter ▸ hq
    have hs := markedStart_add source a j 1
    have hnext : markedStart source a (j+1) = q+1 := by
      rw [hs, hj]
      simp [factor, Lword, letterImage, hz, Nat.add_assoc]
    exact ⟨j, hj, hnext ▸ at_markedStart hi (j+1)⟩

private theorem flank_palindrome_occurrence {source target : Nat → Fin d} {a b : Fin d}
    (hi : MorphicImage source target (letterImage a)) (hb : b ≠ a)
    {r : List (Fin d)} {q : Nat} (hp : List.Palindrome (b :: r))
    (ho : Occurrence target (b :: r) q) :
    ∃ j, q = markedStart source a j+1 ∧
      Occurrence target ([a] ++ (b :: r) ++ [a]) (markedStart source a j) := by
  obtain ⟨hstart, hend⟩ := occ_palindrome_endpoints hp ho
  obtain ⟨j, hj, _⟩ := nonmarker_flanks hi (show target q ≠ a from hstart ▸ hb)
  obtain ⟨_, _, hnext⟩ := nonmarker_flanks hi (show target (q+r.length) ≠ a from hend ▸ hb)
  refine ⟨j, hj, ?_⟩
  rw [List.append_assoc, occ_append]
  refine ⟨occ_singleton.mpr (at_markedStart hi j), ?_⟩
  simp only [List.length_singleton]
  rw [← hj, occ_append (b :: r) [a]]
  exact ⟨ho, occ_singleton.mpr (by simpa [Nat.add_assoc] using hnext)⟩

/-- An interior palindrome beginning in a non-marker has exactly the
corresponding source starts, translated to the second positions. -/
theorem interior_occurrence_map {source target : Nat → Fin d} {a b : Fin d}
    (hi : MorphicImage source target (letterImage a)) (r : List (Fin d))
    (hb : b ≠ a) (hp : List.Palindrome (b :: r)) (q : Nat) :
    Occurrence target (interiorLift a (b :: r)) q ↔
      ∃ j, q = markedStart source a j+1 ∧ Occurrence source (b :: r) j := by
  constructor
  · intro ho
    have hpal := (interior_palindrome_iff a b r hb).mpr hp
    rw [interiorLift_cons a b r hb] at ho hpal
    obtain ⟨j, hj, hh⟩ := flank_palindrome_occurrence hi hb hpal ho
    rw [← interiorLift_cons a b r hb, ← Hword_flank a b r hb] at hh
    obtain ⟨k, hk, hsrc⟩ := (boundary_occurrence_map hi _ _).mp hh
    have he : j = k := (markedStart_strictMono source a).injective hk
    exact ⟨j, hj, he.symm ▸ hsrc⟩
  · rintro ⟨j, rfl, hj⟩
    have hh := (boundary_occurrence_map hi _ _).mpr ⟨j, rfl, hj⟩
    rw [Hword_flank a b r hb, List.append_assoc, occ_append [a], occ_append] at hh
    exact hh.2.1

private theorem Lword_length_pos (a : Fin d) {v : List (Fin d)} (hv : v ≠ []) :
    0 < (Lword a v).length := by
  cases v with
  | nil => exact (hv rfl).elim
  | cons z v =>
    have h := image_pos a z
    change 0 < (letterImage a z ++ Lword a v).length
    rw [List.length_append]
    omega

private theorem Lword_strict_length (a : Fin d) {u v : List (Fin d)}
    (h : u <+: v) (hl : u.length < v.length) :
    (Lword a u).length < (Lword a v).length := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ [] := by
    intro ht
    simp [ht] at hl
  have hpos := Lword_length_pos a ht
  rw [Lword_append, List.length_append]
  omega

/-- Boundary lifts preserve proper prefix containment, including the empty
source prefix. -/
theorem boundary_strict_prefix (a : Fin d) {u v : List (Fin d)}
    (h : u <+: v) (hl : u.length < v.length) :
    Hword a u <+: Hword a v ∧ (Hword a u).length < (Hword a v).length := by
  refine ⟨Hword_prefix a h, ?_⟩
  simpa [Hword] using Lword_strict_length a h hl

/-- Interior lifts preserve proper prefix containment at a common non-marker
first letter. -/
theorem interior_strict_prefix (a b : Fin d) {u v : List (Fin d)} (hb : b ≠ a)
    (h : u <+: v) (hl : u.length < v.length) :
    interiorLift a (b :: u) <+: interiorLift a (b :: v) ∧
      (interiorLift a (b :: u)).length < (interiorLift a (b :: v)).length := by
  rw [interiorLift_cons a b u hb, interiorLift_cons a b v hb]
  obtain ⟨t, ht⟩ := Lword_prefix a h
  exact ⟨⟨t, congrArg (List.cons b) ht⟩, by simpa using Lword_strict_length a h hl⟩

/-- Every nonempty palindrome in an elementary image decodes by its first
letter. The boundary preimage may be empty. An interior preimage starts
with the same non-marker as the palindrome. -/
theorem palindrome_occurrence_descent {source target : Nat → Fin d} {a b : Fin d}
    (hi : MorphicImage source target (letterImage a)) {r : List (Fin d)} {q : Nat}
    (hp : List.Palindrome (b :: r)) (ho : Occurrence target (b :: r) q) :
    (b = a ∧ ∃ j p, q = markedStart source a j ∧ b :: r = Hword a p ∧
      List.Palindrome p ∧ Occurrence source p j) ∨
    (b ≠ a ∧ ∃ j s, q = markedStart source a j+1 ∧ b :: r = interiorLift a (b :: s) ∧
      List.Palindrome (b :: s) ∧ Occurrence source (b :: s) j) := by
  by_cases hb : b = a
  · subst b
    obtain ⟨hstart, hend⟩ := occ_palindrome_endpoints hp ho
    obtain ⟨j, n, hj, he⟩ := decode_boundary hi (List.cons_ne_nil _ _) ho hstart
      (by simpa using hend)
    refine Or.inl ⟨rfl, j, factor source j n, hj, he, ?_, ?_⟩
    · exact (Hword_palindrome_iff a _).mp (he ▸ hp)
    · simp [Occurrence, factor_len]
  · obtain ⟨j, hj, hh⟩ := flank_palindrome_occurrence hi hb hp ho
    have hl := ((occ_append [a] ((b :: r) ++ [a]) _).mp
      (show Occurrence target ([a] ++ ((b :: r) ++ [a])) _ from by
        simpa only [List.append_assoc] using hh))
    have hend := (occ_append (b :: r) [a] _).mp hl.2
    obtain ⟨k, n, hk, he⟩ := decode_boundary hi (by simp) hh
      (occ_singleton.mp hl.1)
      (by
        have hlast := occ_singleton.mp hend.2
        have hindex : markedStart source a j + (([a] ++ (b :: r) ++ [a]).length-1) =
            markedStart source a j + [a].length + (b :: r).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        exact hindex.symm ▸ hlast)
    have hjk : j = k := (markedStart_strictMono source a).injective hk
    subst k
    generalize hs : factor source j n = s at he
    cases s with
    | nil => simp [Hword, Lword] at he
    | cons c s =>
      have hc : c = b := by
        by_cases hca : c = a
        · have hsecond : (Hword a (c :: s))[1]? = some a := by
            obtain ⟨v, hv⟩ := Hword_starts a s
            simp [Hword_cons, hca, hv]
          have h := congrArg (fun w : List (Fin d) => w[1]?) he
          simp [hsecond] at h
          exact (hb h).elim
        · have h := congrArg (fun w : List (Fin d) => w[1]?) he
          simpa [Hword_cons_nonmarker a c s hca] using h.symm
      subst c
      have he' := congrArg (fun w : List (Fin d) => w.tail.dropLast) he
      have htrim : b :: r = interiorLift a (b :: s) := by
        change ((b :: r) ++ [a]).dropLast = interiorLift a (b :: s) at he'
        simpa only [List.dropLast_concat] using he'
      have hpal := (interior_palindrome_iff a b s hb).mp (htrim ▸ hp)
      have hocc : Occurrence source (b :: s) j := by
        have hlen := (congrArg List.length hs).symm
        rw [factor_len] at hlen
        unfold Occurrence
        rw [hlen, hs]
      exact Or.inr ⟨hb, j, s, hj, htrim, hpal, hocc⟩

/-- The directive tail beginning at level `n`. -/
noncomputable def tailWord (Delta : Nat → Fin d) (n : Nat) : Nat → Fin d :=
  cDelta (fun j => Delta (n+j))

/-- An image-interval boundary at level `n`, measured in the original word. -/
noncomputable def address (Delta : Nat → Fin d) (n j : Nat) : Nat :=
  (imagePrefix (tailWord Delta n) (mu Delta n) j).length

theorem elementary_tail_image (Delta : Nat → Fin d) (n : Nat) :
    MorphicImage (tailWord Delta (n+1)) (tailWord Delta n) (letterImage (Delta n)) := by
  have h := cDelta_morphicImage (fun j => Delta (n+j)) 1
  simpa [tailWord, mu, Nat.add_assoc] using h

private theorem address_first_child (Delta : Nat → Fin d) (n j : Nat) :
    address Delta n (markedStart (tailWord Delta (n+1)) (Delta n) j) =
      address Delta (n+1) j := by
  let y := tailWord Delta (n+1)
  let x := tailWord Delta n
  let a := Delta n
  have h := elementary_tail_image Delta n j
  change factor x 0 (markedStart y a j) = (factor y 0 j).flatMap (letterImage a) at h
  unfold address imagePrefix
  change ((factor x 0 (markedStart y a j)).flatMap (mu Delta n)).length =
    ((factor y 0 j).flatMap (mu Delta (n+1))).length
  rw [h, List.flatMap_assoc]
  rfl

private theorem address_second_child (Delta : Nat → Fin d) (n j : Nat) :
    address Delta n (markedStart (tailWord Delta (n+1)) (Delta n) j+1) =
      address Delta (n+1) j + (mu Delta n (Delta n)).length := by
  unfold address
  rw [imagePrefix_succ, List.length_append]
  change address Delta n (markedStart (tailWord Delta (n+1)) (Delta n) j) +
    (mu Delta n (tailWord Delta n (markedStart (tailWord Delta (n+1)) (Delta n) j))).length = _
  rw [address_first_child, at_markedStart (elementary_tail_image Delta n)]
  rfl

/-- Both elementary occurrence maps expressed in the original word's
coordinates. A boundary occurrence adds zero to its parent address, and an
interior occurrence adds exactly the length of the first child. -/
theorem address_occurrence_step (Delta : Nat → Fin d) (n : Nat) (p : List (Fin d)) :
    (∀ i, (∃ q, i = address Delta n q ∧
        Occurrence (tailWord Delta n) (Hword (Delta n) p) q) ↔
      ∃ j, i = address Delta (n+1) j ∧ Occurrence (tailWord Delta (n+1)) p j) ∧
    (∀ b r, b ≠ Delta n → List.Palindrome (b :: r) → ∀ i,
      (∃ q, i = address Delta n q ∧
        Occurrence (tailWord Delta n) (interiorLift (Delta n) (b :: r)) q) ↔
      ∃ j, i = address Delta (n+1) j + (mu Delta n (Delta n)).length ∧
        Occurrence (tailWord Delta (n+1)) (b :: r) j) := by
  have hi := elementary_tail_image Delta n
  constructor
  · intro i
    simp only [boundary_occurrence_map hi]
    constructor
    · rintro ⟨_, h, j, rfl, hj⟩
      exact ⟨j, h.trans (address_first_child Delta n j), hj⟩
    · rintro ⟨j, hj, ho⟩
      exact ⟨_, hj.trans (address_first_child Delta n j).symm, j, rfl, ho⟩
  · intro b r hb hp i
    simp only [interior_occurrence_map hi r hb hp]
    constructor
    · rintro ⟨_, h, j, rfl, hj⟩
      exact ⟨j, h.trans (address_second_child Delta n j), hj⟩
    · rintro ⟨j, hj, ho⟩
      exact ⟨_, hj.trans (address_second_child Delta n j).symm, j, rfl, ho⟩

/-- Within a parent interval, the first-child length determines the child
containing the cut. Subtracting that length gives the offset in the second
child. A second child exists only for a non-marker parent letter. -/
theorem address_child_at_cut (Delta : Nat → Fin d) (n j i : Nat)
    (hlo : address Delta (n+1) j ≤ i) (hhi : i < address Delta (n+1) (j+1)) :
    let b := markedStart (tailWord Delta (n+1)) (Delta n) j
    let weight := (mu Delta n (Delta n)).length
    let r := i - address Delta (n+1) j
    let second := if r < weight then 0 else 1
    address Delta n (b+second) ≤ i ∧ i < address Delta n (b+second+1) ∧
      i - address Delta n (b+second) = r - second * weight ∧
      (second = 1 → tailWord Delta (n+1) j ≠ Delta n ∧
        tailWord Delta n (b+1) = tailWord Delta (n+1) j) := by
  let y := tailWord Delta (n+1)
  let a := Delta n
  let b := markedStart y a j
  let weight := (mu Delta n a).length
  let r := i - address Delta (n+1) j
  have hfirst : address Delta n b = address Delta (n+1) j :=
    address_first_child Delta n j
  have hsecond : address Delta n (b+1) = address Delta (n+1) j + weight :=
    address_second_child Delta n j
  have hnext : address Delta (n+1) (j+1) =
      address Delta n (b + (letterImage a (y j)).length) := by
    rw [← address_first_child Delta n (j+1)]
    change address Delta n (markedStart y a (j+1)) = _
    unfold markedStart
    rw [imagePrefix_succ y (letterImage a), List.length_append]
    rfl
  change
    address Delta n (b + (if r < weight then 0 else 1)) ≤ i ∧
    i < address Delta n (b + (if r < weight then 0 else 1) + 1) ∧
    i - address Delta n (b + (if r < weight then 0 else 1)) =
      r - (if r < weight then 0 else 1) * weight ∧
    ((if r < weight then 0 else 1) = 1 →
      y j ≠ a ∧ tailWord Delta n (b+1) = y j)
  by_cases hr : r < weight
  · simp only [ite_eq_left hr, Nat.add_zero, Nat.zero_mul, Nat.sub_zero, hfirst, hsecond]
    exact ⟨hlo, by dsimp [r] at hr; omega, rfl, by simp⟩
  · have hy : y j ≠ a := by
      intro hy
      simp only [letterImage, ite_eq_left hy, List.length_singleton, hsecond] at hnext
      dsimp [r] at hr
      omega
    have hlen : (letterImage a (y j)).length = 2 := by simp [letterImage, hy]
    have hletter := morphicImage_block_get y (tailWord Delta n) (letterImage a)
      (elementary_tail_image Delta n) j 1 (by rw [hlen]; decide)
    have hletter' : tailWord Delta n (b+1) = y j := by
      simpa [b, markedStart, letterImage, hy] using hletter
    simp only [ite_eq_right hr, Nat.one_mul, hsecond]
    rw [hlen] at hnext
    exact ⟨by dsimp [r] at hr; omega, hnext ▸ hhi,
      by dsimp [r]; omega, fun _ => ⟨hy, hletter'⟩⟩

/-- At the inner directive step, expanding the boundary lift gives exactly
the next-level expansion with its central prefix. -/
theorem extendedMu_boundary_step (Delta : Nat → Fin d) (n : Nat) (p : List (Fin d)) :
    extendedMu Delta (n+1) p = extendedMu Delta n (Hword (Delta n) p) := by
  simp only [extendedMu, muWord, Hword, Lword, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_singleton, central_succ_morphic, List.append_assoc]
  rfl

/-- At the inner directive step, expanding an interior lift gives the
symmetric trim by the first-child length. -/
theorem extendedMu_interior_trim (Delta : Nat → Fin d) (n : Nat)
    (b : Fin d) (r : List (Fin d)) (hb : b ≠ Delta n) :
    let weight := (mu Delta n (Delta n)).length
    let before := extendedMu Delta (n+1) (b :: r)
    let after := extendedMu Delta n (interiorLift (Delta n) (b :: r))
    before.length = after.length + 2 * weight ∧
      (before.drop weight).take after.length = after := by
  let marker := mu Delta n (Delta n)
  let core := muWord Delta n (interiorLift (Delta n) (b :: r))
  have hexpand : extendedMu Delta (n+1) (b :: r) =
      marker ++ (core ++ central Delta (n+1)) := by
    rw [extendedMu_boundary_step, Hword_flank (Delta n) b r hb, central_succ_morphic]
    simp [extendedMu, muWord, marker, core, List.append_assoc]
  change (extendedMu Delta (n+1) (b :: r)).length =
      (core ++ central Delta n).length + 2 * marker.length ∧
    ((extendedMu Delta (n+1) (b :: r)).drop marker.length).take
      (core ++ central Delta n).length = core ++ central Delta n
  rw [hexpand, List.drop_left]
  constructor
  · simp only [List.length_append, central_succ_morphic]
    change marker.length + (core.length + (marker.length + (central Delta n).length)) =
      core.length + (central Delta n).length + 2 * marker.length
    omega
  · obtain ⟨suffix, hsuffix⟩ := central_prefix_succ Delta n
    rw [← hsuffix, ← List.append_assoc, List.take_left]

end D5.S1.Words.Episturmian.PalindromicOccurrenceLifts

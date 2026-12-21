/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: The three insertion rules give inverse maps between avoiding sequences and source paths. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequencePathStatistics

/-! The three insertion rules give inverse maps between avoiding sequences and source paths. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

open PathBlock

private theorem firstDescent_pos (e : List ℕ) (he : e ≠ []) : 0 < firstDescent e := by
  cases e with
  | nil => contradiction
  | cons a e =>
    cases e with
    | nil => simp [firstDescent]
    | cons b e => simp only [firstDescent]; split <;> omega

private theorem firstDescent_le_length (e : List ℕ) : firstDescent e ≤ e.length := by
  induction e with
  | nil => simp [firstDescent]
  | cons a e ih =>
    cases e with
    | nil => simp [firstDescent]
    | cons b e => simp only [firstDescent, List.length_cons] at *; split <;> omega

private theorem pairwise_prefix_iff (A C : List ℕ) :
    A.Pairwise (· ≤ ·) ↔ A.length ≤ firstDescent (A ++ C) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    cases A with
    | nil =>
      simp only [List.singleton_append, List.pairwise_singleton, List.length_singleton, true_iff]
      exact firstDescent_pos _ (by simp)
    | cons b B =>
      simp only [List.cons_append, firstDescent, List.length_cons]
      by_cases hab : a ≤ b
      · rw [ite_eq_right (Nat.not_lt.mpr hab), Nat.add_le_add_iff_right]
        change (a :: b :: B).Pairwise (· ≤ ·) ↔ (b :: B).length ≤ firstDescent ((b :: B) ++ C)
        rw [← ih]
        constructor
        · exact fun h => (List.pairwise_cons.mp h).2
        · intro h
          exact List.pairwise_cons.mpr ⟨fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hab
            · exact hab.trans ((List.pairwise_cons.mp h).1 x hx), h⟩
      · rw [ite_eq_left (Nat.lt_of_not_ge hab)]
        constructor
        · intro h
          exact (hab ((List.pairwise_cons.mp h).1 b (by simp))).elim
        · omega

private theorem MaximumSplit.beforeLast_le (s : MaximumSplit) {M : ℕ}
    (hm : s.Below M) (he : Valid (s.insert M)) :
    s.beforeLast.length ≤ firstDescent s.older := by
  have h := s.sorted_beforeLast hm he.2.1
  cases s with
  | single A C => exact (pairwise_prefix_iff A C).mp h
  | double A B C => exact (pairwise_prefix_iff (A ++ B) C).mp h

private theorem first_cut {M : ℕ} {e : List ℕ} (h : M ∈ e) :
    ∃ A C : List ℕ, M ∉ A ∧ e = A ++ M :: C := by
  induction e with
  | nil => simp at h
  | cons x e ih =>
    by_cases hx : x = M
    · subst x
      exact ⟨[], e, by simp, rfl⟩
    · have ht : M ∈ e := by simpa [Ne.symm hx] using h
      obtain ⟨A,C,hA,rfl⟩ := ih ht
      exact ⟨x :: A,C,by simp [Ne.symm hx,hA],rfl⟩

private theorem split_of_bound {e : List ℕ} (he : Valid e) {M : ℕ} (hmem : M ∈ e)
    (hM_le : ∀ x ∈ e, x ≤ M) :
    ∃ s : MaximumSplit, s.insert M = e ∧ s.Below M := by
  obtain ⟨A, C, hA, rfl⟩ := first_cut hmem
  have hA_lt : ∀ x ∈ A, x < M := by
    intro x hx
    exact lt_of_le_of_ne (hM_le x (by simp [hx])) (fun h => hA (h ▸ hx))
  by_cases hC : M ∈ C
  · obtain ⟨B, D, hB, rfl⟩ := first_cut hC
    have hD : M ∉ D := by
      have hcount := he.2.2 M
      simp only [List.count_append, List.count_cons_self] at hcount
      intro h
      have := List.count_pos_iff.mpr h
      omega
    refine ⟨.double A B D, rfl, ?_⟩
    intro x hx
    have hx' : x ∈ A ∨ x ∈ B ∨ x ∈ D := by
      simpa [MaximumSplit.older, or_assoc] using hx
    rcases hx' with hx | hx | hx
    · exact hA_lt x hx
    · exact lt_of_le_of_ne (hM_le x (by simp [hx])) (fun h => hB (h ▸ hx))
    · exact lt_of_le_of_ne (hM_le x (by simp [hx])) (fun h => hD (h ▸ hx))
  · refine ⟨.single A C, rfl, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA_lt x hx
    · exact lt_of_le_of_ne (hM_le x (by simp [hx])) (fun h => hC (h ▸ hx))

private theorem split_exists {e : List ℕ} (he : Valid e) (hne : e ≠ []) :
    ∃ s : MaximumSplit, s.insert (maximum e) = e ∧ s.Below (maximum e) :=
  split_of_bound he (maximum_mem hne) (fun _ => le_maximum)

private theorem maximum_lt_firstDescent {e : List ℕ} (he : Valid e) (hne : e ≠ []) :
    maximum e < firstDescent e := by
  obtain ⟨s, hs, hm⟩ := split_exists he hne
  have hv : Valid (s.insert (maximum e)) := congrArg Valid hs |>.mpr he
  have hslot := s.firstSlot_bound hv.1
  have hd := s.firstDescent_insert hm (s.sorted_beforeLast hm hv.2.1)
  rw [hs] at hd
  omega

private theorem MaximumSplit.older_ne_nil {M : ℕ} (s : MaximumSplit) (hM : 0 < M)
    (he : Valid (s.insert M)) : s.older ≠ [] := by
  have hs := s.firstSlot_bound he.1
  intro h
  have ha : s.firstSlot - 1 ≤ s.older.length := by
    cases s <;> simp [MaximumSplit.older, MaximumSplit.firstSlot]
  rw [h] at ha
  simp at ha
  omega

private theorem MaximumSplit.older_length_lt (s : MaximumSplit) (M : ℕ) :
    s.older.length < (s.insert M).length := by
  rw [s.insert_length]
  cases s <;> simp [MaximumSplit.copies]

private theorem zero_maximum_cases {e : List ℕ} (he : Valid e) (hne : e ≠ [])
    (hm : maximum e = 0) : e = [0] ∨ e = [0,0] := by
  obtain ⟨s, hs, hb⟩ := split_exists he hne
  rw [hm] at hs hb
  have hz : s.older = [] := by
    cases h : s.older with
    | nil => rfl
    | cons a tail => have := hb a (by simp [h]); omega
  cases s <;> simp_all [MaximumSplit.older, MaximumSplit.insert]

private theorem seed_valid : Valid [0] := by
  refine ⟨by simp [Bounded], ?_, ?_⟩
  · intro a b c _ _ h
    have hlen := h.length_le
    simp at hlen
  · intro a
    have := List.count_le_length (a := a) (l := [0])
    simp at this
    omega

private theorem north_seed_valid : Valid [0,0] := by
  refine ⟨by simp [Bounded], ?_, ?_⟩
  · intro a b c _ _ h
    have hlen := h.length_le
    simp at hlen
  · intro a
    exact List.count_le_length

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

open PathBlock

/-- A UD step together with the vertical step, if any, that follows it. -/
def udPacket (x y : ℕ) (v : Vertical) : List Step := .ud x y :: verticalSteps v

private theorem separated_weaken {a : Bool} {p : List Step}
    (h : Separated a p) : Separated true p := by
  cases h with
  | nil => exact .nil
  | ud h => exact .ud h
  | north h => exact .north h
  | south h => exact .south h

private theorem separated_append_right {a : Bool} (p : List Step) {q : List Step}
    (h : Separated a (p ++ q)) : Separated true q := by
  induction p generalizing a with
  | nil => exact separated_weaken h
  | cons s p ih =>
    cases h <;> exact ih ‹_›

private theorem separated_append_packet {a : Bool} {p : List Step} (h : Separated a p)
    (x y : ℕ) (v : Vertical) : Separated a (p ++ udPacket x y v) := by
  induction h with
  | nil =>
    apply Separated.ud
    cases v with
    | absent => exact .nil
    | north => exact .north .nil
    | south => exact .south .nil
  | ud _ ih => exact .ud ih
  | north _ ih => exact .north ih
  | south _ ih => exact .south ih

private theorem MaximumSplit.exists_packet (M : ℕ) (s : MaximumSplit) :
    ∃ x y v, s.steps M = udPacket x y v := by
  let x := M - maximum s.older - 1
  let y := firstDescent s.older - s.beforeLast.length
  cases s with
  | single A C => exact ⟨x,y,.absent,rfl⟩
  | double A B C =>
    cases B with
    | nil => exact ⟨x,y,.north,rfl⟩
    | cons b B => exact ⟨x,y,.south B.length,rfl⟩

private theorem no_south_at_zero (z : ℕ) (q : List Step) :
    ¬ Walk 0 0 (.south z :: q) := by
  intro h
  have hh := h.2
  cases q <;> simp [Walk, Step.delta] at hh <;> omega

/-- A legal simple H-path is the seed, its north extension, or a legal
prefix followed by a UD step and its optional vertical step. -/
private theorem path_cases {p : List Step} (hs : Separated true p) (hw : Walk 0 0 p) :
    p = [] ∨ p = [.north] ∨ ∃ q x y v, p = q ++ udPacket x y v := by
  have hrev : p = p.reverse.reverse := (List.reverse_reverse p).symm
  cases hr : p.reverse with
  | nil =>
    rw [hr] at hrev
    exact Or.inl hrev
  | cons last rest =>
    rw [hr] at hrev
    cases last with
    | ud x y => exact Or.inr (Or.inr ⟨rest.reverse,x,y,.absent,by simpa [udPacket, verticalSteps] using hrev⟩)
    | north =>
      cases rest with
      | nil => exact Or.inr (Or.inl hrev)
      | cons prev q =>
        have he : p = q.reverse ++ [prev,.north] := by simpa using hrev
        have hsep : Separated true [prev,.north] :=
          separated_append_right q.reverse (he ▸ hs)
        cases prev with
        | ud x y => exact Or.inr (Or.inr ⟨q.reverse,x,y,.north,he⟩)
        | north => cases hsep; rename_i h; cases h
        | south z => cases hsep; rename_i h; cases h
    | south z =>
      cases rest with
      | nil => exact (no_south_at_zero z [] (by simpa [hrev] using hw)).elim
      | cons prev q =>
        have he : p = q.reverse ++ [prev,.south z] := by simpa using hrev
        have hsep : Separated true [prev,.south z] :=
          separated_append_right q.reverse (he ▸ hs)
        cases prev with
        | ud x y => exact Or.inr (Or.inr ⟨q.reverse,x,y,.south z,he⟩)
        | north => cases hsep; rename_i h; cases h
        | south w => cases hsep; rename_i h; cases h

private theorem udPacket_walk {h : ℤ} {x y : ℕ} {v : Vertical} (hw : Walk 0 h (udPacket x y v)) :
    (x : ℤ) + y + (match v with | .south z => (z : ℤ) + 1 | _ => 0) ≤ h := by
  cases v <;> simp [udPacket, verticalSteps, Walk, Step.delta] at hw ⊢ <;> omega

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

open PathBlock

private def gap : Vertical → ℕ
  | .south z => z + 1
  | _ => 0

private def packetSplit (e : List ℕ) (y : ℕ) (v : Vertical) : MaximumSplit :=
  let i := firstDescent e - y - gap v
  match v with
  | .absent => .single (e.take i) (e.drop i)
  | .north => .double (e.take i) [] (e.drop i)
  | .south z => .double (e.take i) ((e.drop i).take (z+1)) ((e.drop i).drop (z+1))

private theorem packetSplit_older (e : List ℕ) (y : ℕ) (v : Vertical) :
    (packetSplit e y v).older = e := by
  cases v <;> simp [packetSplit, MaximumSplit.older, List.append_assoc]

private theorem packetSplit_firstSlot (e : List ℕ) (y : ℕ) (v : Vertical) :
    (packetSplit e y v).firstSlot = firstDescent e - y - gap v + 1 := by
  have h := firstDescent_le_length e
  have hi : firstDescent e - y - gap v ≤ e.length := by omega
  cases v <;>
    (simp only [packetSplit, MaximumSplit.firstSlot, List.length_take]; rw [Nat.min_eq_left hi])

private theorem packetSplit_beforeLast {e : List ℕ} {y : ℕ} {v : Vertical}
    (h : y + gap v ≤ firstDescent e) :
    (packetSplit e y v).beforeLast.length = firstDescent e - y := by
  have hp := firstDescent_le_length e
  have hi : firstDescent e - y - gap v ≤ e.length := by omega
  cases v with
  | absent =>
    simp only [packetSplit, MaximumSplit.beforeLast, List.length_take]
    rw [Nat.min_eq_left hi]
    rfl
  | north =>
    simp only [packetSplit, MaximumSplit.beforeLast, List.append_nil, List.length_take]
    rw [Nat.min_eq_left hi]
    rfl
  | south z =>
    let i := firstDescent e - y - gap (.south z)
    change y + (z+1) ≤ firstDescent e at h
    have hg : z+1 ≤ (e.drop i).length := by
      rw [List.length_drop]
      dsimp [i, gap]
      omega
    change (e.take i ++ (e.drop i).take (z+1)).length = _
    rw [List.length_append, List.length_take, Nat.min_eq_left hi, List.length_take, Nat.min_eq_left hg]
    dsimp [i, gap]
    omega

private theorem packetSplit_steps {e : List ℕ} {x y : ℕ} {v : Vertical}
    (h : y + gap v ≤ firstDescent e) :
    (packetSplit e y v).steps (maximum e + x + 1) = udPacket x y v := by
  let s := packetSplit e y v
  let M := maximum e + x + 1
  have hx : M - maximum s.older - 1 = x := by
    dsimp [M, s]
    rw [packetSplit_older]
    omega
  have hy : firstDescent s.older - s.beforeLast.length = y := by
    change firstDescent (packetSplit e y v).older - (packetSplit e y v).beforeLast.length = y
    rw [packetSplit_older, packetSplit_beforeLast h]
    omega
  unfold MaximumSplit.steps
  change (match s with
    | .single .. => [Step.ud (M - maximum s.older - 1) (firstDescent s.older - s.beforeLast.length)]
    | .double _ [] _ => [Step.ud (M - maximum s.older - 1) (firstDescent s.older - s.beforeLast.length), Step.north]
    | .double _ (_ :: B) _ => [Step.ud (M - maximum s.older - 1) (firstDescent s.older - s.beforeLast.length), Step.south B.length]) = _
  rw [hx,hy]
  cases v with
  | absent => rfl
  | north => rfl
  | south z =>
    let i := firstDescent e - y - gap (.south z)
    change y + (z+1) ≤ firstDescent e at h
    have hp := firstDescent_le_length e
    have hg : z+1 ≤ (e.drop i).length := by
      rw [List.length_drop]
      dsimp [i, gap]
      omega
    have hlen : ((e.drop i).take (z+1)).length = z+1 := by
      rw [List.length_take, Nat.min_eq_left hg]
    change (match MaximumSplit.double (e.take i) ((e.drop i).take (z+1)) ((e.drop i).drop (z+1)) with
      | .single .. => [Step.ud x y]
      | .double _ [] _ => [Step.ud x y, Step.north]
      | .double _ (_ :: B) _ => [Step.ud x y, Step.south B.length]) = _
    generalize hh : (e.drop i).take (z+1) = middle at hlen ⊢
    cases middle with
    | nil => simp at hlen
    | cons b B =>
      have he : B.length = z := by
        simp only [List.length_cons] at hlen
        omega
      simp only [he]
      rfl

/-- Every legal UD packet has a valid insertion with exactly the slots
and suffix recovered by the local maximum-deletion map. -/
private theorem packet_insertion {e : List ℕ} (he : Valid e) (hne : e ≠ [])
    {x y : ℕ} {v : Vertical} (hw : Walk 0 (rank e) (udPacket x y v)) :
    ∃ s : MaximumSplit, s.older = e ∧ s.Below (maximum e + x + 1) ∧
      Valid (s.insert (maximum e + x + 1)) ∧
      s.steps (maximum e + x + 1) = udPacket x y v := by
  have hm := maximum_lt_firstDescent he hne
  have hw' := udPacket_walk hw
  have hcast : ((x + y + gap v : ℕ) : ℤ) ≤ (rank e : ℤ) := by
    cases v <;> simpa only [gap, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using hw'
  have h : x + y + gap v ≤ rank e := by exact_mod_cast hcast
  have hf : y + gap v ≤ firstDescent e := by
    rw [rank] at h
    omega
  let s := packetSplit e y v
  have ho : s.older = e := packetSplit_older e y v
  have hb : s.Below (maximum e + x + 1) := by
    intro a ha
    rw [ho] at ha
    have := le_maximum ha
    omega
  refine ⟨s, ho, hb, (s.valid_iff hb).mpr ⟨ho.symm ▸ he, ?_, ?_⟩, packetSplit_steps hf⟩
  · change maximum e + x + 1 < (packetSplit e y v).firstSlot
    rw [packetSplit_firstSlot]
    rw [rank] at h
    omega
  · have sorted (t : MaximumSplit) :
        t.beforeLast.length ≤ firstDescent t.older → t.beforeLast.Pairwise (· ≤ ·) := by
      cases t with
      | single A C => exact (pairwise_prefix_iff A C).mpr
      | double A B C => exact (pairwise_prefix_iff (A ++ B) C).mpr
    apply sorted
    have ha : s.beforeLast.length ≤ firstDescent s.older := by
      change (packetSplit e y v).beforeLast.length ≤ _
      rw [ho, packetSplit_beforeLast hf]
      omega
    exact ha

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

open PathBlock

/-- Recover the H-path of Lemma 2.1 by deleting all copies of the maximum. -/
def encode (e : List ℕ) : List Step :=
  if maximum e = 0 then
    if e = [0, 0] then [.north] else []
  else
    match readMaximum (maximum e) e with
    | none => []
    | some s =>
      if _h : s.older.length < e.length then
        encode s.older ++ s.steps (maximum e)
      else []
termination_by e.length

private def insertPacket (e : List ℕ) (packet : List Step) : List ℕ :=
  match recoverSplit e packet with
  | none => []
  | some (M,s) => s.insert M

private def decodeReverse : List Step → List ℕ
  | [] => [0]
  | [.north] => [0, 0]
  | .ud x y :: q => insertPacket (decodeReverse q) (udPacket x y .absent)
  | .north :: .ud x y :: q => insertPacket (decodeReverse q) (udPacket x y .north)
  | .south z :: .ud x y :: q => insertPacket (decodeReverse q) (udPacket x y (.south z))
  | _ => []

/-- The insertion algorithm of Lemma 2.1. Recovery of the last step or
pair of steps uses their one-based insertion slots in the decoded prefix. -/
def decode (p : List Step) : List ℕ := decodeReverse p.reverse

private theorem decode_packet (p : List Step) (x y : ℕ) (v : Vertical) :
    decode (p ++ udPacket x y v) = insertPacket (decode p) (udPacket x y v) := by
  cases v <;> simp [decode, udPacket, verticalSteps, List.reverse_append, decodeReverse]

private theorem encode_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (hM : 0 < M) :
    encode (s.insert M) = encode s.older ++ s.steps M := by
  rw [encode, s.maximum_insert hm, ite_eq_right (ne_of_gt hM), s.read_insert hm]
  exact dite_eq_left (s.older_length_lt M)

inductive Corresponds : List ℕ → List Step → Prop where
  | seed : Corresponds [0] []
  | northSeed : Corresponds [0, 0] [.north]
  | insert {M : ℕ} {s : MaximumSplit} {p : List Step}
      (parent : Corresponds s.older p) (newMaximum : maximum s.older < M)
      (below : s.Below M) (valid : Valid (s.insert M)) :
      Corresponds (s.insert M) (p ++ s.steps M)

private theorem Corresponds.valid_nonempty {e : List ℕ} {p : List Step} (h : Corresponds e p) :
    Valid e ∧ e ≠ [] := by
  cases h with
  | seed => exact ⟨seed_valid, by simp⟩
  | northSeed => exact ⟨north_seed_valid, by simp⟩
  | @insert M s p _ _ _ hv =>
    exact ⟨hv, by cases s <;> simp [MaximumSplit.insert]⟩

theorem Corresponds.paths {e : List ℕ} {p : List Step} (h : Corresponds e p) :
    Separated true p ∧ Walk 0 0 p ∧ PathBlock.height p = rank e := by
  induction h with
  | seed => exact ⟨.nil, by simp [Walk], rfl⟩
  | northSeed => exact ⟨.north .nil, by simp [Walk, Step.delta], rfl⟩
  | @insert M s p hp hM hb hv ih =>
    have hp' := hp.valid_nonempty
    have ht := s.steps_rank hb hv hM (maximum_lt_firstDescent hp'.1 hp'.2)
      (s.beforeLast_le hb hv)
    obtain ⟨x,y,v,hs⟩ := s.exists_packet M
    refine ⟨hs ▸ separated_append_packet ih.1 x y v, ?_, ?_⟩
    · apply (walk_append 0 0 p (s.steps M)).mpr
      exact ⟨ih.2.1, by simpa only [zero_add, ih.2.2] using ht.1⟩
    · rw [height_append, ih.2.2]
      exact ht.2

theorem Corresponds.statistics {e : List ℕ} {p : List Step} (h : Corresponds e p) :
    p.length + 1 = e.length ∧ udCount p + 1 = distinct e := by
  induction h with
  | seed => simp [udCount, distinct]
  | northSeed => simp [udCount, Step.isUD, distinct]
  | @insert M s p _ _ hb _ ih =>
    rw [List.length_append, s.steps_length, s.insert_length, udCount_append, s.steps_udCount,
      s.insert_distinct hb]
    omega

theorem Corresponds.eqns {e : List ℕ} {p : List Step} (h : Corresponds e p) :
    encode e = p ∧ decode p = e := by
  induction h with
  | seed => exact ⟨by rw [encode]; decide, rfl⟩
  | northSeed => exact ⟨by rw [encode]; decide, rfl⟩
  | @insert M s p hp hM hb hv ih =>
    constructor
    · rw [encode_insert s hb (by omega), ih.1]
    · obtain ⟨x,y,v,hs⟩ := s.exists_packet M
      rw [hs, decode_packet, ih.2, ← hs, insertPacket,
        s.recover_steps hM (s.beforeLast_le hb hv)]

theorem exists_corresponding_path (e : List ℕ) (he : Valid e) (hne : e ≠ []) :
    ∃ p, Corresponds e p := by
  by_cases hM : maximum e = 0
  · rcases zero_maximum_cases he hne hM with h | h
    · subst e
      exact ⟨[], .seed⟩
    · subst e
      exact ⟨[.north], .northSeed⟩
  · obtain ⟨s, hs, hb⟩ := split_exists he hne
    have hv : Valid (s.insert (maximum e)) := (congrArg Valid hs).mpr he
    have hp := ((s.valid_iff hb).mp hv).1
    have hn := s.older_ne_nil (Nat.pos_of_ne_zero hM) hv
    obtain ⟨p, h⟩ := exists_corresponding_path s.older hp hn
    have ho := hb _ (maximum_mem hn)
    exact ⟨p ++ s.steps (maximum e), (congrArg (fun w => Corresponds w (p ++ s.steps (maximum e))) hs).mp
      (Corresponds.insert h ho hb hv)⟩
termination_by e.length
decreasing_by
  simpa only [hs] using s.older_length_lt (maximum e)

private theorem exists_corresponding_sequence (p : List Step) (hs : Separated true p)
    (hw : Walk 0 0 p) : ∃ e, Corresponds e p := by
  rcases path_cases hs hw with hr | hr | ⟨q,x,y,v,hr⟩
  · exact ⟨[0], hr.symm ▸ Corresponds.seed⟩
  · exact ⟨[0,0], hr.symm ▸ Corresponds.northSeed⟩
  · have hp : Separated true (q ++ udPacket x y v) := hr ▸ hs
    have hw' : Walk 0 0 (q ++ udPacket x y v) := hr ▸ hw
    obtain ⟨hq, hv⟩ := (walk_append 0 0 q (udPacket x y v)).mp hw'
    have hlt : q.length < p.length := by
      rw [hr]
      simp [udPacket]
    obtain ⟨e, he⟩ := exists_corresponding_sequence q (separated_append_left hp) hq
    have hvalid := he.valid_nonempty
    rw [zero_add, he.paths.2.2] at hv
    obtain ⟨s, ho, hb, hi, hsteps⟩ := packet_insertion hvalid.1 hvalid.2 hv
    have hM : maximum s.older < maximum e + x + 1 := by rw [ho]; omega
    have hc := Corresponds.insert (ho.symm ▸ he) hM hb hi
    exact ⟨s.insert (maximum e + x + 1), (hr.trans (congrArg (q ++ ·) hsteps.symm)).symm ▸ hc⟩
termination_by p.length

/-- The sequence round trip of the source H-path encoding. -/
private theorem decode_encode {e : List ℕ} (he : Valid e) (hne : e ≠ []) :
    decode (encode e) = e := by
  obtain ⟨p, h⟩ := exists_corresponding_path e he hne
  rw [h.eqns.1, h.eqns.2]

/-- The path round trip on all simple H-paths of Lemma 2.1. -/
private theorem encode_decode {p : List Step} (hs : Separated true p) (hw : Walk 0 0 p) :
    encode (decode p) = p := by
  obtain ⟨e, h⟩ := exists_corresponding_sequence p hs hw
  rw [h.eqns.2, h.eqns.1]

/-- The indexed equivalence of Lemma 2.1, with the source length,
number of distinct entries, and optional rank. -/
def sequencePathEquiv (n m : ℕ) (r : Option ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    Sequences n m r ≃ Paths (m-1) (n-m) r where
  toFun e := ⟨encode e.val, by
    have hne : e.val ≠ [] := by
      intro h
      have hl := e.property.length
      simp [h] at hl
      omega
    obtain ⟨p, h⟩ := exists_corresponding_path e.val e.property.valid hne
    rw [h.eqns.1]
    have hs := h.statistics
    have hp := h.paths
    rw [e.property.length, e.property.dist] at hs
    refine ⟨hp.1,hp.2.1,by omega,?_,?_⟩
    · have := count_split p
      omega
    · intro t ht
      rw [hp.2.2, e.property.ranked t ht]⟩
  invFun p := ⟨decode p.val, by
    obtain ⟨e, h⟩ := exists_corresponding_sequence p.val p.property.separated p.property.walk
    rw [h.eqns.2]
    have hs := h.statistics
    have hp := h.paths
    have hu := p.property.ud
    have hv := p.property.vertical
    have hl := count_split p.val
    refine ⟨h.valid_nonempty.1, by omega, by omega, ?_⟩
    intro t ht
    have hh : (rank e : ℤ) = (t : ℤ) := hp.2.2.symm.trans (p.property.finalHeight t ht)
    exact_mod_cast hh⟩
  left_inv e := by
    apply Subtype.ext
    change decode (encode e.val) = e.val
    apply decode_encode e.property.valid
    intro h
    have hl := e.property.length
    simp [h] at hl
    omega
  right_inv p := by
    apply Subtype.ext
    exact encode_decode p.property.separated p.property.walk

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

open PathBlock

def decodeD : List Step → List ℕ
  | [] => []
  | _ :: p => decode p

/-- The indexed D-path equivalence for positive length, given by the
source algorithms and the published prepend operation. -/
def sequenceDPathEquiv (n m : ℕ) (r : Option ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    Sequences n m r ≃ DPaths (m-1) (n-m) r :=
  (sequencePathEquiv n m r hm hmn).trans (prependEquiv (m-1) (n-m) r)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

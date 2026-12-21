/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Checker
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Validate a split of the block masks and certify short-walk contradictions. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.RootedGraph

namespace DegreeFour

abbrev BlockId := Fin 6
abbrev Choices := BlockId → List (Fin 512)

def blockId (b c : Branch) : BlockId :=
  match b.val, c.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | 2, 3 => 5
  | _, _ => 0

def pack (b01 b02 b03 b12 b13 b23 : List (Fin 512)) : Choices
  | 0 => b01
  | 1 => b02
  | 2 => b03
  | 3 => b12
  | 4 => b13
  | 5 => b23

def asMask (m : Blocks) : BlockId → Fin 512
  | 0 => m.b01
  | 1 => m.b02
  | 2 => m.b03
  | 3 => m.b12
  | 4 => m.b13
  | 5 => m.b23

def placementChoices (p : List PlacedArc) : Choices :=
  let m := labelledMargin p
  pack (options m 0 1) (options m 0 2) (options m 0 3)
    (options m 1 2) (options m 1 3) (options m 2 3)

def Allowed (ch : Choices) (m : Blocks) : Prop := ∀ k, asMask m k ∈ ch k

def Excluded (ch : Choices) : Prop :=
  ∀ m, Allowed ch m → (∀ u, ExactRow (assemble m) u) → False

theorem mem_certChoices {m : Blocks} {p : List PlacedArc}
    (h : m ∈ allBlocks (labelledMargin p)) : Allowed (placementChoices p) m := by
  unfold allBlocks at h
  obtain ⟨b01, h01, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b02, h02, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b03, h03, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b12, h12, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b13, h13, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b23, h23, h⟩ := List.mem_flatMap.mp h
  change m ∈ [Blocks.mk b01 b02 b03 b12 b13 b23] at h
  obtain rfl := List.mem_singleton.mp h
  intro k
  fin_cases k
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13
  · exact h23

def restrictChoice (ch : Choices) (k : BlockId) (bit : Nat) (v : Bool) : Choices :=
  let filtered (j : BlockId) :=
    if j = k then (ch j).filter (fun m => m.val.testBit bit == v) else ch j
  pack (filtered 0) (filtered 1) (filtered 2) (filtered 3) (filtered 4) (filtered 5)

theorem restrictChoice_apply (ch : Choices) (k : BlockId) (bit : Nat) (v : Bool)
    (j : BlockId) : restrictChoice ch k bit v j =
      (if j = k then (ch j).filter (fun m => m.val.testBit bit == v) else ch j) := by
  fin_cases j <;> rfl

theorem allowed_restrict {ch : Choices} {m : Blocks} (h : Allowed ch m)
    (k : BlockId) (bit : Nat) :
    Allowed (restrictChoice ch k bit ((asMask m k).val.testBit bit)) m := by
  intro j
  rw [restrictChoice_apply]
  by_cases hj : j = k
  · subst j
    simpa using h k
  · simpa [hj] using h j

def certainEdge (ch : Choices) : Adjacency
  | .root, .head _ | .head _, .root => true
  | .head b, .leaf c _ | .leaf c _, .head b => b == c
  | .leaf b i, .leaf c j =>
      if b < c then (ch (blockId b c)).all (fun m => cell m i j)
      else if c < b then (ch (blockId c b)).all (fun m => cell m j i)
      else false
  | _, _ => false

theorem asMask_blockId (m : Blocks) {b c : Branch} (h : b < c) :
    asMask m (blockId b c) = m.get b c := by
  fin_cases b <;> fin_cases c <;> first | rfl | exact ((by decide : ¬ (_ < _)) h).elim

theorem certainEdge_correct {ch : Choices} {m : Blocks} (h : Allowed ch m) :
    ∀ u v, certainEdge ch u v = true → assemble m u v = true := by
  intro u v he
  cases u <;> cases v <;> try exact he
  rename_i b i c j
  by_cases hbc : b < c
  · simp only [certainEdge, ite_eq_left hbc] at he
    simp only [assemble, ite_eq_left hbc, ← asMask_blockId m hbc]
    exact List.all_eq_true.mp he _ (h (blockId b c))
  · by_cases hcb : c < b
    · simp only [certainEdge, ite_eq_right hbc, ite_eq_left hcb] at he
      simp only [assemble, ite_eq_right hbc, ite_eq_left hcb, ← asMask_blockId m hcb]
      exact List.all_eq_true.mp he _ (h (blockId c b))
    · simp [certainEdge, hbc, hcb] at he

def decode (n : Nat) : Vertex :=
  if n = 0 then .root
  else if n < 5 then .head (Fin.ofNat 4 (n - 1))
  else .leaf (Fin.ofNat 4 ((n - 5) / 3)) (Fin.ofNat 3 ((n - 5) % 3))

def walk (a : Adjacency) (u v : Vertex) : Option Vertex → Bool
  | none => a u v
  | some w => a u w && a v w

def asWalk (n : Nat) : Option Vertex :=
  if n = 17 then none else some (decode n)

def pathsCheck (a : Adjacency) (u v : Vertex) (paths : List (Option Vertex)) : Bool :=
  decide paths.Nodup && paths.all (walk a u v)

theorem score_eq_count_walk (a : Adjacency) (u v : Vertex) :
    score a u v = (none :: Vertex.vertices.map some).countP (walk a u v) := by
  unfold score
  rw [List.countP_cons, List.countP_map]
  cases ha : a u v <;> simp [walk, ha, Function.comp_def, Nat.add_comm]

theorem paths_lower_bound {ch : Choices} {m : Blocks} (h : Allowed ch m)
    {u v : Vertex} {paths : List (Option Vertex)}
    (hp : pathsCheck (certainEdge ch) u v paths = true) :
    paths.length ≤ score (assemble m) u v := by
  have hnd : paths.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have he : ∀ w ∈ paths, walk (assemble m) u v w = true := by
    intro w hw
    have h0 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 w hw
    cases w with
    | none => exact certainEdge_correct h u v h0
    | some w =>
      have e := Bool.and_eq_true_iff.mp h0
      exact Bool.and_eq_true_iff.mpr ⟨certainEdge_correct h u w e.1,
        certainEdge_correct h v w e.2⟩
  rw [score_eq_count_walk, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
  apply Nat.le_trans (Finset.card_le_card (t := (List.filter _ _).toFinset) ?_)
    (List.toFinset_card_le _)
  intro w hw
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨?_, he w (List.mem_toFinset.mp hw)⟩
  cases w with
  | none => simp
  | some w => simp [Vertex.mem_vertices]

inductive Certificate where
  | empty (k : BlockId)
  | triple (u v p q r : Nat)
  | double (u v w p q r s : Nat)
  | split (k : BlockId) (bit : Nat) (no yes : Certificate)

def verify (ch : Choices) : Certificate → Bool
  | .empty k => (ch k).isEmpty
  | .triple u v p q r =>
      let u := decode u
      let v := decode v
      u != v && pathsCheck (certainEdge ch) u v [asWalk p, asWalk q, asWalk r]
  | .double u v w p q r s =>
      let u := decode u
      let v := decode v
      let w := decode w
      u != v && u != w && v != w &&
        pathsCheck (certainEdge ch) u v [asWalk p, asWalk q] &&
        pathsCheck (certainEdge ch) u w [asWalk r, asWalk s]
  | .split k bit no yes =>
      verify (restrictChoice ch k bit false) no &&
        verify (restrictChoice ch k bit true) yes

theorem verify_sound {ch : Choices} {cert : Certificate}
    (h : verify ch cert = true) : Excluded ch := by
  induction cert generalizing ch with
  | empty k =>
    intro m hm _
    have hempty := List.isEmpty_iff.mp h
    simpa [hempty] using hm k
  | triple u v p q r =>
    intro m hm hrow
    simp only [verify, Bool.and_eq_true_iff, bne_iff_ne] at h
    have hs := paths_lower_bound hm h.2
    have hb := (hrow (decode u)).bound.1 (decode v) h.1.symm
    simp only [List.length_cons, List.length_nil] at hs
    omega
  | double u v w p q r s =>
    intro m hm hrow
    simp only [verify, Bool.and_eq_true_iff, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨huv, huw⟩, hvw⟩, hv⟩, hw⟩ := h
    have hs1 := paths_lower_bound hm hv
    have hs2 := paths_lower_bound hm hw
    exact hvw ((hrow (decode u)).bound.2 (decode v) (decode w) huv.symm huw.symm hs1 hs2)
  | split k bit no yes hn hy =>
    intro m hm hrow
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
    have hmask := allowed_restrict hm k bit
    cases he : (asMask m k).val.testBit bit
    · exact hn h0 m (he ▸ hmask) hrow
    · exact hy h1 m (he ▸ hmask) hrow

theorem split_excludes {ch : Choices} (k : BlockId) (bit : Nat)
    (hn : Excluded (restrictChoice ch k bit false))
    (hy : Excluded (restrictChoice ch k bit true)) : Excluded ch := by
  intro m hm hrow
  have hmask := allowed_restrict hm k bit
  cases he : (asMask m k).val.testBit bit
  · exact hn m (he ▸ hmask) hrow
  · exact hy m (he ▸ hmask) hrow

theorem cert_excludes {p : List PlacedArc} (h : Excluded (placementChoices p))
    {a : Adjacency} (ht : LabelledTree a)
    (hmargin : ∀ b i c, b ≠ c → compatible a b i c = labelledMargin p b i c)
    (hrow : ∀ u, ExactRow a u) : False := by
  obtain ⟨m, hm, rfl⟩ := mem_allBlocks ht hmargin
  exact h m (mem_certChoices hm) hrow

end DegreeFour

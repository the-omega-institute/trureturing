/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount
   digest: The minimum arc count of a connected DDMOG on eleven vertices is 18. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Connected DDMOGs of order 11

Question 1.15 of Aceska, Lort, Ripperger and Wilcher (arXiv:2611.10196v1).
A 17-arc candidate yields signed rows with one degree-four vertex. A complete
search, implemented with bit masks and checked in the kernel, excludes all such
connected candidates. A separate 18-arc witness attains the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest11

open scoped BigOperators
open AceskaLortRippergerSparsest14 DDMOGSparsest24

namespace Rows
private abbrev Vertex := Fin 11
private abbrev Row := List ℤ
private abbrev Assignment := List (Vertex × Row)
private abbrev Pools := List (Vertex × List Row)

private def vertices : List Vertex := List.finRange 11

private theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  simp [vertices]

private def entry (r : Row) (u : Vertex) : ℤ := r[u.val]?.getD 0

private def val (u : Vertex) : ℤ := (u.val : ℤ) + 1

private def Degree (vs : List Vertex) (r : Vertex → ℤ) : Nat :=
  vs.countP (fun u => r u != 0)

private def Balance (vs : List Vertex) (r : Vertex → ℤ) : ℤ :=
  (vs.map fun u => val u * r u).sum

private def signs (v u : Vertex) (k : Nat) : List ℤ :=
  if u = v ∨ k = 0 then [0] else [0, 1, -1]

/-- Fill coordinates, keeping the residual support size and weighted sum. -/
private def generate (v : Vertex) : List Vertex → Nat → ℤ → List Row
  | [], k, w => if k = 0 ∧ w = 0 then [[]] else []
  | u :: us, k, w =>
    (signs v u k).flatMap fun s =>
      (generate v us (k - if s = 0 then 0 else 1) (w - val u * s)).map (s :: ·)

private theorem generate_complete (v : Vertex) (r : Vertex → ℤ)
    (hr : ∀ u, r u = 0 ∨ r u = 1 ∨ r u = -1) (hdiag : r v = 0)
    (vs : List Vertex) :
    vs.map r ∈ generate v vs (Degree vs r) (Balance vs r) := by
  induction vs with
  | nil => simp [generate, Degree, Balance]
  | cons u us ih =>
    have hd : Degree (u :: us) r = Degree us r + (if r u = 0 then 0 else 1) := by
      by_cases h : r u = 0 <;> simp [Degree, h, Nat.add_comm]
    have hw : Balance (u :: us) r = val u * r u + Balance us r := by
      simp [Balance]
    have hsign : r u ∈ signs v u (Degree (u :: us) r) := by
      by_cases hu : u = v
      · subst u
        simp [signs, hdiag]
      · rcases hr u with hz | hp | hn
        · simp only [signs, hz]
          split <;> simp
        · simp [signs, hu, hd, hp]
        · simp [signs, hu, hd, hn]
    simp only [generate, List.mem_flatMap, List.map_cons]
    refine ⟨r u, hsign, List.mem_map.mpr ⟨us.map r, ?_, rfl⟩⟩
    rwa [hd, Nat.add_sub_cancel, hw, add_sub_cancel_left]

private def row (r : Vertex → ℤ) : Row := vertices.map r

@[simp] private theorem entry_row (r : Vertex → ℤ) (u : Vertex) : entry (row r) u = r u := by
  have h : u.val < (row r).length := by simp [row, vertices]
  rw [entry, List.getElem?_eq_getElem h]
  simp [row, vertices]

private def domain (high v : Vertex) : List Row :=
  generate v vertices (if v = high then 4 else 3) 0

private def compatible (v : Vertex) (r : Row) (u : Vertex) (s : Row) : Bool :=
  entry s v == -entry r u

private def restrict (v : Vertex) (r : Row) (ps : Pools) : Pools :=
  ps.map fun (u, options) => (u, options.filter (compatible v r u))

/-- Forward filtering against each selected row. Fuel bounds the number of remaining pools. -/
private def search : Nat → Pools → List Assignment
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, (v, options) :: rest =>
    options.flatMap fun r =>
      let remaining := restrict v r rest
      if remaining.any (fun p => p.2.isEmpty) then []
      else (search fuel remaining).map ((v, r) :: ·)

private theorem search_complete (a : Vertex → Vertex → ℤ)
    (hskew : ∀ u v, a u v = -a v u)
    (fuel : Nat) (ps : Pools) (hlen : ps.length ≤ fuel)
    (hpools : ∀ p ∈ ps, row (a p.1) ∈ p.2) :
    ps.map (fun p => (p.1, row (a p.1))) ∈ search fuel ps := by
  induction fuel generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [search]
    | cons p ps => simp at hlen
  | succ fuel ih =>
    rcases ps with _ | ⟨⟨v, options⟩, rest⟩
    · simp [search]
    · have hv := hpools (v, options) (by simp)
      let remaining := restrict v (row (a v)) rest
      have hrest : ∀ p ∈ remaining, row (a p.1) ∈ p.2 := by
        intro p hp
        obtain ⟨⟨u, choices⟩, hu, rfl⟩ := List.mem_map.mp hp
        exact List.mem_filter.mpr ⟨hpools (u, choices) (by simp [hu]),
          by simp [compatible, hskew u v]⟩
      have hnonempty : remaining.any (fun p => p.2.isEmpty) = false := by
        rw [List.any_eq_false]
        intro p hp
        simp [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (hrest p hp))]
      have hlen' : remaining.length ≤ fuel := by
        simpa [remaining, restrict] using hlen
      have hmap : remaining.map (fun p => (p.1, row (a p.1))) =
          rest.map (fun p => (p.1, row (a p.1))) := by
        simp [remaining, restrict, List.map_map, Function.comp_def]
      simp only [search, List.map_cons, List.mem_flatMap]
      refine ⟨row (a v), hv, ?_⟩
      change _ ∈ if remaining.any _ then [] else (search fuel remaining).map _
      simp only [hnonempty, Bool.false_eq_true, ite_false]
      exact List.mem_map.mpr ⟨_, by rw [← hmap]; exact ih _ hlen' hrest, rfl⟩

private def enumerate (high : Vertex) : List Assignment :=
  search 11 (vertices.map fun v => (v, domain high v))

/-- Every complete signed assignment satisfying the local constraints and skew symmetry occurs. -/
private theorem enumerate_complete (a : Vertex → Vertex → ℤ) (high : Vertex)
    (hsigns : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1)
    (hdiag : ∀ v, a v v = 0) (hskew : ∀ v u, a v u = -a u v)
    (hdeg : ∀ v, Degree vertices (a v) = if v = high then 4 else 3)
    (hbal : ∀ v, Balance vertices (a v) = 0) :
    vertices.map (fun v => (v, row (a v))) ∈ enumerate high := by
  unfold enumerate
  rw [show vertices.map (fun v => (v, row (a v))) =
      (vertices.map fun v => (v, domain high v)).map (fun p => (p.1, row (a p.1)))
    by simp [List.map_map, Function.comp_def]]
  apply search_complete a hskew 11
  · simp [vertices]
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    have h := generate_complete v (a v) (hsigns v) (hdiag v) vertices
    rwa [hdeg v, hbal v] at h

/-- Expand from vertex 0. The certificate checks closure of the resulting set. -/
private def reached (g : Assignment) : Nat → List Vertex
  | 0 => [0]
  | n + 1 =>
    let seen := reached g n
    vertices.filter fun u =>
      seen.contains u || g.any (fun (v, r) => seen.contains v && entry r u != 0)

private def properClosed (g : Assignment) (seen : List Vertex) : Bool :=
  seen.contains 0 &&
    vertices.any (fun u => !seen.contains u) &&
    g.all (fun (v, r) => !seen.contains v ||
      vertices.all (fun u => entry r u == 0 || seen.contains u))

private def disconnected (g : Assignment) : Bool := properClosed g (reached g 2)

private theorem exists_proper_closed (g : Assignment) (h : disconnected g = true) :
    ∃ seen : List Vertex, (0 : Vertex) ∈ seen ∧ (∃ u : Vertex, u ∉ seen) ∧
      ∀ v r, (v, r) ∈ g → v ∈ seen → ∀ u, entry r u ≠ 0 → u ∈ seen := by
  let seen := reached g 2
  have hc := h
  change properClosed g seen = true at hc
  simp only [properClosed, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨h₀, w, _, hw⟩, hclosed⟩ := hc
  refine ⟨seen, h₀, ⟨w, by simpa using hw⟩, ?_⟩
  intro v r hv hs u hu
  have hstep := hclosed (v, r) hv
  simp [hs] at hstep
  simpa [hu, List.contains_iff_mem] using hstep u (mem_vertices u)

namespace Masked

/-- One bit per row in the original domain order. -/
private def mask (keep : Row → Bool) : List Row → Nat
  | [] => 0
  | r :: rs => 2 * mask keep rs + (keep r).toNat

private def select (bits : Nat) : List Row → List Row
  | [] => []
  | r :: rs =>
    if bits == 0 then []
    else
      let rest := select (bits >>> 1) rs
      if bits.testBit 0 then r :: rest else rest

private structure Pool where
  vertex : Vertex
  rows : List Row
  allowed : Array (Nat × Nat × Nat)
  active : Nat

private def signMasks (rs : List Row) : Array (Nat × Nat × Nat) :=
  (vertices.map fun u =>
    (mask (fun r => entry r u == 0) rs,
     mask (fun r => entry r u == -1) rs,
     mask (fun r => entry r u == 1) rs)).toArray

private def prepare (v : Vertex) (rs : List Row) : Pool :=
  ⟨v, rs, signMasks rs, mask (fun _ => true) rs⟩

private def allowedBy (p : Pool) (v : Vertex) (r : Row) : Nat :=
  let masks := p.allowed[v.val]?.getD (0, 0, 0)
  let s := entry r p.vertex
  if s == 0 then masks.1 else if s == 1 then masks.2.1 else if s == -1 then masks.2.2
  else mask (compatible v r p.vertex) p.rows

/-- Stop as soon as a remaining vertex has an empty domain. -/
private def restrict (v : Vertex) (r : Row) : List Pool → Option (List Pool)
  | [] => some []
  | p :: ps =>
    let active := p.active &&& allowedBy p v r
    if active == 0 then none
    else (restrict v r ps).map (fun rest => {p with active} :: rest)

private def search : Nat → List Pool → List Assignment
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, p :: ps =>
    (select p.active p.rows).flatMap fun r =>
      match restrict p.vertex r ps with
      | none => []
      | some rest => (search fuel rest).map ((p.vertex, r) :: ·)

private def enumerate (high : Vertex) : List Assignment :=
  search 11 (vertices.map fun v => prepare v (domain high v))

private theorem select_zero (rs : List Row) : select 0 rs = [] := by
  cases rs <;> rfl

private theorem select_cons (bits : Nat) (r : Row) (rs : List Row) :
    select bits (r :: rs) =
      if bits.testBit 0 then r :: select (bits >>> 1) rs else select (bits >>> 1) rs := by
  by_cases h : bits = 0
  · subst bits
    simp [select, select_zero]
  · simp [select, h]

private theorem mask_head (keep : Row → Bool) (r : Row) (rs : List Row) :
    (mask keep (r :: rs)).testBit 0 = keep r := by
  cases h : keep r <;> simp [mask, h, Nat.testBit_zero]

private theorem mask_tail (keep : Row → Bool) (r : Row) (rs : List Row) :
    mask keep (r :: rs) >>> 1 = mask keep rs := by
  cases h : keep r <;> simp [mask, h, Nat.shiftRight_eq_div_pow]; omega

private theorem mask_lt (keep : Row → Bool) (rs : List Row) :
    mask keep rs < 2 ^ rs.length := by
  induction rs with
  | nil => simp [mask]
  | cons r rs ih =>
    cases h : keep r <;> simp only [mask, h, Bool.toNat, Bool.cond_false, Bool.cond_true, List.length_cons, Nat.pow_succ] <;> omega

private theorem select_mask (keep : Row → Bool) (rs : List Row) :
    select (mask keep rs) rs = rs.filter keep := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [select_cons, mask_head, mask_tail, ih]
    cases h : keep r <;> simp [h]

private theorem select_inter (bits : Nat) (keep : Row → Bool) (rs : List Row) :
    select (bits &&& mask keep rs) rs = (select bits rs).filter keep := by
  induction rs generalizing bits with
  | nil => rfl
  | cons r rs ih =>
    rw [select_cons, select_cons, Nat.testBit_and, Nat.shiftRight_and_distrib,
      mask_head, mask_tail, ih]
    cases bits.testBit 0 <;> cases h : keep r <;> simp [h]

private theorem select_eq_nil {bits : Nat} {rs : List Row} (hbound : bits < 2 ^ rs.length) :
    select bits rs = [] ↔ bits = 0 := by
  induction rs generalizing bits with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hbound
    simp [show bits = 0 by omega, select]
  | cons r rs ih =>
    rw [select_cons]
    have htail : bits >>> 1 < 2 ^ rs.length := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using hbound
    cases h : bits.testBit 0 with
    | true =>
      have hne : bits ≠ 0 := by
        intro hz
        simp [hz] at h
      simp [hne]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih htail, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hmod := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
      omega

private def Pool.Valid (p : Pool) : Prop :=
  p.active < 2 ^ p.rows.length ∧ p.allowed = signMasks p.rows

private def decode (p : Pool) : Vertex × List Row := (p.vertex, select p.active p.rows)

private theorem allowedBy_eq (p : Pool) (hp : p.Valid) (v : Vertex) (r : Row) :
    allowedBy p v r = mask (compatible v r p.vertex) p.rows := by
  have hv : v.val < vertices.length := by simp [vertices]
  have hget : vertices[v.val] = v := by simp [vertices]
  simp only [allowedBy, hp.2, signMasks, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hv, hget, Option.map_some, Option.getD_some]
  unfold compatible
  by_cases h0 : entry r p.vertex = 0
  · simp [h0]
  by_cases h1 : entry r p.vertex = 1
  · simp [h1]
  by_cases hn : entry r p.vertex = -1 <;> simp [h0, h1, hn]

private theorem restrict_valid (v : Vertex) (r : Row) {ps rest : List Pool}
    (hps : ∀ p ∈ ps, Pool.Valid p) (he : restrict v r ps = some rest) :
    ∀ p ∈ rest, Pool.Valid p := by
  induction ps generalizing rest with
  | nil =>
    simp [restrict] at he
    subst rest
    simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
    simp only [restrict] at he
    split at he
    · contradiction
    cases hrest : restrict v r ps with
    | none => simp [hrest] at he
    | some tail =>
      simp only [hrest, Option.map_some, Option.some.injEq] at he
      subst rest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left hp.1, hp.2⟩
      · exact ih htail hrest q hq

private def restrictList (v : Vertex) (r : Row) (ps : Pools) : Option Pools :=
  let filtered := Rows.restrict v r ps
  if filtered.any (fun p => p.2.isEmpty) then none else some filtered

private theorem restrict_eq (v : Vertex) (r : Row) (ps : List Pool)
    (hps : ∀ p ∈ ps, Pool.Valid p) :
    (restrict v r ps).map (List.map decode) = restrictList v r (ps.map decode) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
    let updated : Pool := {p with active := p.active &&& allowedBy p v r}
    have hdecoded : decode updated = (p.vertex,
        (decode p).2.filter (compatible v r p.vertex)) := by
      simp only [decode, updated, allowedBy_eq p hp v r, select_inter]
    have hnil : (decode updated).2.isEmpty = (updated.active == 0) := by
      have hbound : updated.active < 2 ^ updated.rows.length :=
        Nat.lt_of_le_of_lt Nat.and_le_left hp.1
      cases hs : (decode updated).2 with
      | nil =>
        have hz : updated.active = 0 := (select_eq_nil hbound).mp hs
        simp [hz]
      | cons a as =>
        have hz : updated.active ≠ 0 := by
          intro hz
          simp [decode, hz, select_zero] at hs
        simp [hz]
    have hraw : Rows.restrict v r ((p :: ps).map decode) =
        decode updated :: Rows.restrict v r (ps.map decode) := by
      change (p.vertex, (decode p).2.filter (compatible v r p.vertex)) ::
        Rows.restrict v r (ps.map decode) = _
      rw [hdecoded]
    change (if updated.active == 0 then none
      else (restrict v r ps).map (fun tail => updated :: tail)).map (List.map decode) = _
    unfold restrictList
    rw [hraw]
    simp only [List.any_cons, hnil]
    by_cases he : updated.active == 0
    · simp [he]
    · simp only [he, Bool.false_or, Bool.false_eq_true, ite_false]
      have ht := ih htail
      unfold restrictList at ht
      by_cases hall : (Rows.restrict v r (ps.map decode)).any (fun p => p.2.isEmpty)
      · simp only [hall, ite_true] at ht ⊢
        cases hr : restrict v r ps with
        | none => rfl
        | some tail => simp [hr] at ht
      · simp only [hall, Bool.false_eq_true, ite_false] at ht ⊢
        cases hr : restrict v r ps with
        | none => simp [hr] at ht
        | some tail =>
          simp only [hr, Option.map_some, Option.some.injEq] at ht
          exact congrArg (fun xs => some (decode updated :: xs)) ht

private theorem search_eq (fuel : Nat) (ps : List Pool) (hps : ∀ p ∈ ps, Pool.Valid p) :
    search fuel ps = Rows.search fuel (ps.map decode) := by
  induction fuel generalizing ps with
  | zero => cases ps <;> rfl
  | succ fuel ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
      unfold search
      simp only [List.map_cons, Rows.search]
      apply congrArg ((select p.active p.rows).flatMap)
      funext r
      change (match restrict p.vertex r ps with
        | none => []
        | some rest => (search fuel rest).map ((p.vertex, r) :: ·)) =
        (if (Rows.restrict p.vertex r (ps.map decode)).any (fun p => p.2.isEmpty)
         then [] else
           (Rows.search fuel (Rows.restrict p.vertex r (ps.map decode))).map
             ((p.vertex, r) :: ·))
      have he := restrict_eq p.vertex r ps htail
      unfold restrictList at he
      cases hr : restrict p.vertex r ps with
      | none =>
        rw [hr] at he
        simp only [Option.map_none] at he
        split at he
        · rename_i hall
          simp only [hall, ite_true]
        · contradiction
      | some rest =>
        rw [hr] at he
        simp only [Option.map_some] at he
        split at he
        · contradiction
        · rename_i hn
          simp only [Option.some.injEq] at he
          simp only [hn, Bool.false_eq_true, ite_false]
          rw [ih rest (restrict_valid p.vertex r htail hr), he]

/-- The bitmap search returns exactly the original list, in the original order. -/
private theorem enumerate_eq (high : Vertex) : enumerate high = Rows.enumerate high := by
  unfold enumerate Rows.enumerate
  rw [search_eq]
  · simp [List.map_map, Function.comp_def, decode, prepare, select_mask]
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨mask_lt _ _, rfl⟩

end Masked
end Rows

section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private def arcs : Finset (Fin 11 × Fin 11) :=
  {(0, 1), (0, 2), (1, 9), (1, 10), (2, 9), (3, 1),
   (3, 5), (4, 0), (4, 8), (5, 10), (6, 1), (6, 5),
   (7, 3), (7, 6), (8, 1), (8, 2), (9, 4), (10, 7)}

private def witness : Digraph (Fin 11) := ⟨fun u v => (u,v) ∈ arcs⟩

private def labels (v : Fin 11) : ℤ := (v.val : ℤ) + 1

private instance witness_adj_decidable : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 11 => (u,v) ∈ arcs))

private instance underlying_adj_decidable : DecidableRel witness.toSimpleGraphInclusive.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel witness.Adj).Adj)

private theorem witness_oriented : Std.Asymm witness.Adj := by
  apply asymm_def.mpr
  decide +kernel

private theorem labels_consecutive : IsConsecutiveLabeling labels := by
  let shift : ℕ ↪ ℤ := Nat.castEmbedding.trans (addLeftEmbedding 1)
  let shiftedFin : Fin 11 ↪ ℤ := Fin.valEmbedding.trans shift
  have image_eq : shiftedFin '' Set.univ = Set.Icc (1 : ℤ) (↑(11 : ℕ)) := by
    rw [← Finset.coe_univ, ← Finset.coe_map, ← Finset.coe_Icc,
      show shiftedFin = Fin.valEmbedding.trans shift from rfl, ← Finset.map_map,
      Fin.map_valEmbedding_univ, Nat.Iio_eq_range, Int.Icc_eq_finset_map,
      add_sub_cancel_right, Int.toNat_natCast]
  have labels_eq : (shiftedFin : Fin 11 → ℤ) = labels := by
    funext v
    change (1 : ℤ) + (v.val : ℤ) = (v.val : ℤ) + 1
    exact add_comm _ _
  have bijective := shiftedFin.injective.bijOn_image (s := Set.univ)
  rw [image_eq, labels_eq] at bijective
  simpa only [IsConsecutiveLabeling, Fintype.card_fin] using bijective

private def computableWeight (x : Fin 11) : ℤ :=
  (∑ y : Fin 11, if (y, x) ∈ arcs then labels y else 0) -
    (∑ y : Fin 11, if (x, y) ∈ arcs then labels y else 0)

private theorem witness_weights : ∀ x : Fin 11, weight witness labels x = 0 := by
  have hcomputed : ∀ x : Fin 11, computableWeight x = 0 := by decide +kernel
  intro x
  suffices weight witness labels x = computableWeight x from this.trans (hcomputed x)
  classical
  simp only [weight, computableWeight, Set.mem_ofPred_eq, witness]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (y, x) ∈ arcs <;> simp [h]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (x, y) ∈ arcs <;> simp [h]

private theorem witness_ddm : IsDDMLabeling witness labels := by
  exact ⟨labels_consecutive, 0, witness_weights⟩

private theorem witness_edges : edgeCount witness = 18 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_connected : witness.toSimpleGraphInclusive.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have h0 : witness.toSimpleGraphInclusive.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h1 : witness.toSimpleGraphInclusive.Reachable 0 1 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 1 from by decide +kernel).reachable
  have h2 : witness.toSimpleGraphInclusive.Reachable 0 2 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 2 from by decide +kernel).reachable
  have h4 : witness.toSimpleGraphInclusive.Reachable 0 4 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 4 from by decide +kernel).reachable
  have h3 : witness.toSimpleGraphInclusive.Reachable 0 3 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 3 from by decide +kernel).reachable
  have h6 : witness.toSimpleGraphInclusive.Reachable 0 6 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 6 from by decide +kernel).reachable
  have h8 : witness.toSimpleGraphInclusive.Reachable 0 8 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 8 from by decide +kernel).reachable
  have h9 : witness.toSimpleGraphInclusive.Reachable 0 9 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 9 from by decide +kernel).reachable
  have h10 : witness.toSimpleGraphInclusive.Reachable 0 10 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 10 from by decide +kernel).reachable
  have h5 : witness.toSimpleGraphInclusive.Reachable 0 5 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 5 from by decide +kernel).reachable
  have h7 : witness.toSimpleGraphInclusive.Reachable 0 7 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 7 from by decide +kernel).reachable
  intro v
  fin_cases v <;> assumption

end

section
open Rows
variable {V : Type} [Fintype V]

private theorem exists_labelEquiv {f : V → ℤ} (hcard : Fintype.card V = 11)
    (hf : IsConsecutiveLabeling f) :
    ∃ e : V ≃ Vertex, ∀ v, val (e v) = f v := by
  have hf' : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 11) := by
    simpa [IsConsecutiveLabeling, hcard] using hf
  have hl : Set.BijOn labels Set.univ (Set.Icc (1 : ℤ) 11) := by
    simpa [IsConsecutiveLabeling] using labels_consecutive
  let ef := hf'.equiv f
  let el := hl.equiv labels
  let e : V ≃ Vertex :=
    (Equiv.Set.univ V).symm.trans (ef.trans (el.symm.trans (Equiv.Set.univ Vertex)))
  refine ⟨e, fun v => ?_⟩
  exact congrArg Subtype.val (el.apply_symm_apply (ef ⟨v, Set.mem_univ _⟩))

open Classical in
private theorem exists_degree_four {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v)
    (hlabel : IsDDMLabeling D f) (hcount : edgeCount D = 17) :
    ∃ w : V, ∀ v, D.toSimpleGraphInclusive.degree v = if v = w then 4 else 3 := by
  let d := D.toSimpleGraphInclusive.degree
  have hpos (v : V) : 0 < f v := by
    have hv := (hlabel.1.mapsTo (Set.mem_univ v)).1
    omega
  have hinj : Function.Injective f :=
    fun _ _ h => hlabel.1.injOn (Set.mem_univ _) (Set.mem_univ _) h
  have hmin (v : V) : 3 ≤ d v :=
    three_le_degree hasymm hpos hinj v (hdegree v) (weight_eq_zero hlabel v)
  have hsum : ∑ v, d v = 34 := by
    change ∑ v, D.toSimpleGraphInclusive.degree v = 34
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← edgeCount_eq_card_edgeFinset D hasymm,
      hcount]
  let excess := fun v => d v - 3
  have hsplit : ∑ v, d v = ∑ v, (3 + excess v) :=
    Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hmin v)).symm)
  have hexcess : ∑ v, excess v = 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard] at hsplit
    simp only [nsmul_eq_mul] at hsplit
    omega
  obtain ⟨w, hw⟩ : ∃ w, 0 < excess w := by
    by_contra! h
    have hzero : ∑ v, excess v = 0 :=
      Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (h v))
    omega
  have htotal := Finset.sum_erase_add Finset.univ excess (Finset.mem_univ w)
  rw [hexcess] at htotal
  refine ⟨w, fun v => ?_⟩
  by_cases hv : v = w
  · subst v
    rw [ite_eq_left rfl]
    change 0 < d w - 3 at hw
    change (∑ x ∈ Finset.univ.erase w, excess x) + (d w - 3) = 1 at htotal
    change d w = 4
    omega
  · rw [ite_eq_right hv]
    have hle := Finset.single_le_sum (f := excess) (fun x _ => Nat.zero_le (excess x))
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    change d v - 3 ≤ _ at hle
    change d v = 3
    have hlow := hmin v
    omega

open Classical in
private noncomputable def signed (D : Digraph V) (v u : V) : ℤ :=
  (if D.Adj u v then 1 else 0) - (if D.Adj v u then 1 else 0)

omit [Fintype V] in
open Classical in
private theorem signed_ne_zero_iff {D : Digraph V} (hasymm : Std.Asymm D.Adj) (v u : V) :
    signed D v u ≠ 0 ↔ D.toSimpleGraphInclusive.Adj v u := by
  by_cases h : D.Adj v u
  · have hn := (asymm_def.mp hasymm h)
    simp [signed, underlying_adj_iff hasymm, h, hn]
  · by_cases hn : D.Adj u v <;> simp [signed, underlying_adj_iff hasymm, h, hn]

open Classical in
/-- A seventeen-arc orientation with no isolated vertices yields an enumerated assignment
whose entries recover the underlying adjacency relation. -/
private theorem seventeen_arcs_yields_signed_rows {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v)
    (hlabel : IsDDMLabeling D f) (hcount : edgeCount D = 17) :
    ∃ (e : V ≃ Vertex) (high : Vertex) (g : Assignment), g ∈ enumerate high ∧
      ∀ v : V, ∃ r : Row, (e v, r) ∈ g ∧
        ∀ u : V, entry r (e u) ≠ 0 ↔ D.toSimpleGraphInclusive.Adj v u := by
  obtain ⟨e, he⟩ := exists_labelEquiv hcard hlabel.1
  obtain ⟨w, hw⟩ := exists_degree_four hcard hasymm hdegree hlabel hcount
  let a : Vertex → Vertex → ℤ := fun v u => signed D (e.symm v) (e.symm u)
  have hsign : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1 := by
    intro v u
    unfold a signed
    split <;> split <;> decide
  have hdiag : ∀ v, a v v = 0 := fun v => sub_self _
  have hskew : ∀ v u, a v u = -a u v := by
    intro v u
    unfold a signed
    omega
  have hdegree' (v : Vertex) :
      Degree vertices (a v) = if v = e w then 4 else 3 := by
    have hcongr : (D.toSimpleGraphInclusive.neighborFinset (e.symm v)).card =
        (Finset.univ.filter (fun u => a v u ≠ 0)).card := by
      apply Finset.card_equiv e
      intro x
      simpa [a, SimpleGraph.mem_neighborFinset] using
        (signed_ne_zero_iff hasymm (e.symm v) x).symm
    have hp : (fun u => a v u != 0) = (fun u => decide (a v u ≠ 0)) := by
      funext u
      by_cases hz : a v u = 0 <;> simp [hz]
    have hsize : Degree vertices (a v) =
        (Finset.univ.filter (fun u => a v u ≠ 0)).card := by
      rw [Degree, hp, vertices, ← List.Nodup.card_eq_countP (List.nodup_finRange 11)]
      simp
    rw [hsize, ← hcongr, ← SimpleGraph.degree, hw]
    simp [Equiv.symm_apply_eq]
  have hbalance (v : Vertex) : Balance vertices (a v) = 0 := by
    rw [Balance, vertices, ← List.sum_toFinset _ (List.nodup_finRange 11),
      List.toFinset_finRange, ← e.sum_comp (fun u => val u * a v u)]
    simp only [he, a, Equiv.symm_apply_apply]
    have hz := weight_eq_zero hlabel (e.symm v)
    simpa only [weight, Set.mem_ofPred_eq, signed, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero] using hz
  refine ⟨e, e w, vertices.map (fun v => (v, row (a v))),
    enumerate_complete a (e w) hsign hdiag hskew hdegree' hbalance, ?_⟩
  intro v
  refine ⟨row (a (e v)), List.mem_map.mpr ⟨e v, by simp [vertices], rfl⟩, ?_⟩
  intro u
  simpa [a] using signed_ne_zero_iff hasymm v u

omit [Fintype V] in
private theorem walk_stays_in {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v, G.Adj u v → u ∈ S → v ∈ S) {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ _ hadj hu)

open Classical in
/-- A certificate excluding connected signed assignments excludes every 17-arc graph. -/
private theorem eighteen_le_edgeCount_of_certificate
    (certificate : ∀ high, (enumerate high).all disconnected = true) {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hconn : D.toSimpleGraphInclusive.Connected) (hlabel : IsDDMLabeling D f) :
    18 ≤ edgeCount D := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegree (v : V) := hconn.preconnected.degree_pos_of_nontrivial v
  have hlower := (three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  by_contra! hsmall
  have hcount : edgeCount D = 17 := by omega
  obtain ⟨e, high, g, hg, hrows⟩ :=
    seventeen_arcs_yields_signed_rows hcard hasymm hdegree hlabel hcount
  have hdisc := List.all_eq_true.mp (certificate high) g hg
  obtain ⟨seen, hzero, ⟨z, hz⟩, hclosed⟩ := exists_proper_closed g hdisc
  let S : Set V := {v | e v ∈ seen}
  have hstep (u v : V) (huv : D.toSimpleGraphInclusive.Adj u v) (hu : u ∈ S) : v ∈ S := by
    obtain ⟨r, hr, hadj⟩ := hrows u
    exact hclosed (e u) r hr hu (e v) ((hadj v).mpr huv)
  obtain ⟨p⟩ := hconn (e.symm 0) (e.symm z)
  have hstart : e.symm 0 ∈ S := by simpa [S] using hzero
  have hend := walk_stays_in hstep p hstart
  exact hz (by simpa [S] using hend)

end

namespace Rows
section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option cbv.maxSteps 6000000
private def expected : Vertex → Nat
  | 1 => 28
  | 3 | 5 | 7 => 20
  | 9 => 16
  | _ => 0

private def certifiedAssignments (assignments : List Assignment) (count : Nat) : Prop :=
  assignments.length = count ∧ assignments.all disconnected = true

-- Check the exact counts and closed subsets by reduction in the kernel.
private theorem case0 : certifiedAssignments (Masked.enumerate 0) 0 := by
  unfold certifiedAssignments; decide +kernel
private theorem case1 : certifiedAssignments (Masked.enumerate 1) 28 := by
  unfold certifiedAssignments; decide +kernel
private theorem case2 : certifiedAssignments (Masked.enumerate 2) 0 := by
  unfold certifiedAssignments; decide +kernel
private theorem case3 : certifiedAssignments (Masked.enumerate 3) 20 := by
  unfold certifiedAssignments; decide +kernel
private theorem case4 : certifiedAssignments (Masked.enumerate 4) 0 := by
  unfold certifiedAssignments; decide +kernel
private theorem case5 : certifiedAssignments (Masked.enumerate 5) 20 := by
  unfold certifiedAssignments; decide +kernel
private theorem case6 : certifiedAssignments (Masked.enumerate 6) 0 := by
  unfold certifiedAssignments; decide +kernel
private theorem case7 : certifiedAssignments (Masked.enumerate 7) 20 := by
  unfold certifiedAssignments; decide +kernel
private theorem case8 : certifiedAssignments (Masked.enumerate 8) 0 := by
  unfold certifiedAssignments; decide +kernel
private theorem case9 : certifiedAssignments (Masked.enumerate 9) 16 := by
  unfold certifiedAssignments; decide +kernel
private theorem case10 : certifiedAssignments (Masked.enumerate 10) 0 := by
  unfold certifiedAssignments; decide +kernel

private theorem masked_certificate (high : Vertex) :
    certifiedAssignments (Masked.enumerate high) (expected high) := by
  fin_cases high
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10

private theorem enumeration_certificate (high : Vertex) :
    certifiedAssignments (enumerate high) (expected high) := by
  rw [← Masked.enumerate_eq high]
  exact masked_certificate high

end
end Rows

/-- The minimum arc count of a connected DDMOG of order 11 is 18. -/
theorem connectedArcCounts11_isLeast :
    let count := fun D : Digraph (Fin 11) => edgeCount D
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 11)) (f : Fin 11 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 18 := by
  refine ⟨⟨witness, labels, witness_oriented, witness_connected, witness_ddm, witness_edges⟩, ?_⟩
  rintro _ ⟨D, f, hasymm, hconn, hlabel, rfl⟩
  exact eighteen_le_edgeCount_of_certificate (fun high => (Rows.enumeration_certificate high).2)
    (Fintype.card_fin 11) hasymm hconn hlabel

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest11

/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CoverSearch
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.no_balanced_four_cover; instance=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.sideTwoBranches
   digest: Sound pruning for noncongruent exact covers of the side-two hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry

/-! Sound pruning for noncongruent exact covers of the side-two hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry congruent_trans)

def move : List Symmetry → Cell → Cell
  | [], c => c
  | g :: gs, c => move gs (g.cell c)

private def turn : List Symmetry := [.mirror,.swap,.negate]

def hexMoves : List (List Symmetry) :=
  (List.range 6).flatMap fun k =>
    let rotations := (List.replicate k turn).flatten
    [rotations, rotations ++ [.swap]]

private theorem move_congruent (gs : List Symmetry) (cs : List Cell) :
    Congruent (realization cs.toFinset) (realization (cs.map (move gs)).toFinset) := by
  induction gs generalizing cs with
  | nil => exact ⟨Equiv.refl _, by simp [move], fun _ _ => rfl⟩
  | cons g gs ih =>
    have e : (cs.map g.cell).toFinset = cs.toFinset.map g.cell.toEmbedding := by
      ext c
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.toEmbedding_apply]
    have H : Congruent (realization cs.toFinset) (realization (cs.map g.cell).toFinset) := by
      rw [e, g.realization_map]
      exact g.congruent_image _
    exact congruent_trans H (by simpa only [List.map_map,move,Function.comp_def] using ih (cs.map g.cell))

def subsetCheck (xs ys : List Cell) : Bool :=
  xs.all fun c => decide (c ∈ ys)

private theorem subsetCheck_eq {xs ys : List Cell} :
    subsetCheck xs ys = true ↔ ∀ c ∈ xs, c ∈ ys := by
  simp [subsetCheck,List.all_eq_true]

def equalCheck (xs ys : List Cell) : Bool := subsetCheck xs ys && subsetCheck ys xs

private theorem equalCheck_sound {xs ys : List Cell} (h : equalCheck xs ys = true) :
    xs.toFinset = ys.toFinset := by
  have hh := Bool.and_eq_true_iff.mp h
  ext c
  simp only [List.mem_toFinset]
  exact ⟨subsetCheck_eq.mp hh.1 c, subsetCheck_eq.mp hh.2 c⟩

def sameGlobal (s t : List Cell) : Bool :=
  hexMoves.any fun gs => equalCheck (s.map (move gs)) t

theorem sameGlobal_sound {s t : List Cell} (h : sameGlobal s t = true) :
    Congruent (realization s.toFinset) (realization t.toFinset) := by
  obtain ⟨gs,_,he⟩ := List.any_eq_true.mp h
  exact equalCheck_sound he ▸ move_congruent gs s

def remainingAfter (remaining piece : List Cell) : List Cell :=
  remaining.filter fun c => !decide (c ∈ piece)

def eligible (c : Cell) (remaining : List Cell) (chosen : List (List Cell)) (q : List Cell) : Bool :=
  decide (c ∈ q) && subsetCheck q remaining && chosen.all (fun r => !sameGlobal q r)

def coverSearch (candidates : List (List Cell)) : Nat → List Cell → List (List Cell) → Bool
  | 0, remaining, _ => remaining.isEmpty
  | _+1, [], _ => false
  | n+1, c :: cs, chosen =>
    candidates.any fun q =>
      eligible c (c :: cs) chosen q &&
        coverSearch candidates n (remainingAfter (c :: cs) q) (q :: chosen)

theorem coverSearch_complete {p : Pieces4} (hp : Partitions 2 p) (hnc : Noncongruent p)
    (candidates : List (List Cell)) (hasCandidate : ∀ i, ∃ q ∈ candidates, q.toFinset = p i)
    (n : ℕ) (unused : Finset (Fin 4)) (remaining : List Cell) (chosen : List (List Cell))
    (hn : unused.card = n)
    (hremaining : ∀ c, c ∈ remaining ↔ ∃ i ∈ unused, c ∈ p i)
    (hchosen : ∀ q ∈ chosen, ∃ j ∉ unused, q.toFinset = p j) :
    coverSearch candidates n remaining chosen = true := by
  induction n generalizing unused remaining chosen with
  | zero =>
    have hu := Finset.card_eq_zero.mp hn
    subst unused
    cases remaining with
    | nil => rfl
    | cons c cs => simpa using (hremaining c).mp (List.mem_cons_self ..)
  | succ n ih =>
    cases remaining with
    | nil =>
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < unused.card by omega)
      obtain ⟨c,hc⟩ := hp.nonempty i
      exact (List.not_mem_nil ((hremaining c).mpr ⟨i,hi,hc⟩)).elim
    | cons c cs =>
      obtain ⟨i,hi,hci⟩ := (hremaining c).mp (List.mem_cons_self ..)
      obtain ⟨q,hQ,hq⟩ := hasCandidate i
      have qmem (d : Cell) : d ∈ q ↔ d ∈ p i := by rw [← hq,List.mem_toFinset]
      have nextMem (d : Cell) :
          d ∈ remainingAfter (c :: cs) q ↔ ∃ j ∈ unused.erase i, d ∈ p j := by
        simp only [remainingAfter,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,
          qmem,hremaining,Finset.mem_erase]
        constructor
        · rintro ⟨⟨j,hJ,hD⟩,hN⟩
          exact ⟨j,⟨fun e => hN (e ▸ hD),hJ⟩,hD⟩
        · rintro ⟨j,⟨hne,hJ⟩,hD⟩
          exact ⟨⟨j,hJ,hD⟩,fun hc => Finset.disjoint_left.mp (hp.disjoint hne) hD hc⟩
      have nextChosen : ∀ r ∈ q :: chosen, ∃ j ∉ unused.erase i, r.toFinset = p j := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨i, Finset.notMem_erase _ _, hq⟩
        · obtain ⟨j,hj,hjQ⟩ := hchosen r hr
          exact ⟨j,fun h => hj (Finset.mem_of_mem_erase h),hjQ⟩
      have he : eligible c (c :: cs) chosen q = true := by
        unfold eligible
        apply Bool.and_eq_true_iff.mpr
        constructor
        · exact Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true ((qmem c).mpr hci),
              subsetCheck_eq.mpr (fun d hd => (hremaining d).mpr ⟨i,hi,(qmem d).mp hd⟩)⟩
        · apply List.all_eq_true.mpr
          intro r hr
          cases hh : sameGlobal q r with
          | false => rfl
          | true =>
            obtain ⟨j,hj,hrQ⟩ := hchosen r hr
            have hhC := sameGlobal_sound hh
            rw [hq,hrQ] at hhC
            exact (hnc (show i ≠ j from fun h => hj (h ▸ hi)) hhC).elim
      apply List.any_eq_true.mpr
      refine ⟨q,hQ,Bool.and_eq_true_iff.mpr ⟨he,?_⟩⟩
      exact ih (unused.erase i) _ _ (by rw [Finset.card_erase_of_mem hi]; omega) nextMem nextChosen


/-- Checked initial branches of an exact-cover search. -/
structure CoverBranches (candidates : List (List Cell)) (depth : ℕ)
    (first : Cell) (rest : List Cell) where
  choices : List (List Cell)
  firstChecked : candidates.all (fun q =>
    !(decide (first ∈ q)) || decide (q ∈ choices)) = true
  exhausted : ∀ q ∈ choices,
    coverSearch candidates depth (remainingAfter (first :: rest) q) [q] = false

theorem CoverBranches.search_eq_false {candidates : List (List Cell)} {depth : ℕ}
    {first : Cell} {rest : List Cell} (certificate : CoverBranches candidates depth first rest) :
    coverSearch candidates (depth+1) (first :: rest) [] = false := by
  rw [coverSearch]
  apply List.any_eq_false.mpr
  intro q hq
  by_cases h : first ∈ q
  · have hF := List.all_eq_true.mp certificate.firstChecked q hq
    simp only [h,decide_true,Bool.not_true,Bool.false_or] at hF
    rw [certificate.exhausted q (of_decide_eq_true hF)]
    simp
  · simp [eligible,h]

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

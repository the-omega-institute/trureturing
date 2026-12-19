/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SlabFinite
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.convex_piece_is_slab; instance=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.sideTwoEnumeration
   digest: Connected-cell checks for axial slabs in the side-two hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabGeometry

/-! Connected-cell checks for axial slabs in the side-two hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)

def xy : List ℤ := [-2,-1,0,1]

theorem mem_xy {x : ℤ} : x ∈ xy ↔ -2 ≤ x ∧ x < 2 := by
  simp only [xy,List.mem_cons,List.not_mem_nil,or_false]
  omega

def baseCells : List Cell :=
  (xy.flatMap fun x => xy.flatMap fun y => [⟨x,y,false⟩,⟨x,y,true⟩]).filter
    fun c => decide ((hex 2).whole c)

theorem mem_baseCells {c : Cell} : c ∈ baseCells ↔ c ∈ (hex 2).cells := by
  rw [Bounds.mem_cells]
  simp only [baseCells,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,y,u⟩ := c
  have hx : x ∈ xy := mem_xy.mpr ⟨h.1, (by have hh := (show x+1 ≤ 2 from h.2.1); omega)⟩
  have hy : y ∈ xy := mem_xy.mpr ⟨h.2.2.1, (by have hh := (show y+1 ≤ 2 from h.2.2.2.1); omega)⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  cases u <;> simp

def intervalList : List (ℤ × ℤ) :=
  [(-2,-1),(-2,0),(-2,1),(-2,2),(-1,0),(-1,1),(-1,2),(0,1),(0,2),(1,2)]

theorem mem_intervalList {l u : ℤ} (hlo : -2 ≤ l) (hlt : l < u) (hhi : u ≤ 2) :
    (l,u) ∈ intervalList := by
  have hL : l ≤ 1 := by omega
  have hU : -1 ≤ u := by omega
  interval_cases l <;> interval_cases u <;> decide

def box (X Y S : ℤ × ℤ) : Bounds := ⟨X.1,X.2,Y.1,Y.2,S.1,S.2⟩

def slabCells (B : Bounds) : List Cell :=
  baseCells.filter fun c => decide (B.whole c)

theorem mem_slabCells {B : Bounds} {c : Cell} :
    c ∈ slabCells B ↔ c ∈ (hex 2).cells ∧ c ∈ B.cells := by
  simp only [slabCells,List.mem_filter,mem_baseCells,Bounds.mem_cells,decide_eq_true_eq]

theorem tight_indices {s : Finset Cell} (hs : s.Nonempty) (hsub : s ⊆ (hex 2).cells) :
    ∃ X ∈ intervalList, ∃ Y ∈ intervalList, ∃ S ∈ intervalList, tight s hs = box X Y S := by
  have whole (c : Cell) (hc : c ∈ s) := (Bounds.mem_cells _ _).mp (hsub hc)
  have axes (a : Axis) :
      -2 ≤ s.inf' hs a.lo ∧ s.inf' hs a.lo < s.sup' hs (fun c => a.lo c+1) ∧
        s.sup' hs (fun c => a.lo c+1) ≤ 2 := by
    refine ⟨Finset.le_inf' hs _ ?_, ?_, Finset.sup'_le hs _ ?_⟩
    · intro c hc
      have hw := whole c hc
      cases a
      · exact hw.1
      · exact hw.2.2.1
      · exact hw.2.2.2.2.1
    · obtain ⟨c,hc⟩ := hs
      have hlo := Finset.inf'_le a.lo hc
      have hhi := Finset.le_sup' (fun c => a.lo c+1) hc
      omega
    · intro c hc
      have hw := whole c hc
      cases a
      · exact hw.2.1
      · exact hw.2.2.2.1
      · exact hw.2.2.2.2.2
  refine ⟨(_, _), mem_intervalList (axes .x).1 (axes .x).2.1 (axes .x).2.2,
    (_, _), mem_intervalList (axes .y).1 (axes .y).2.1 (axes .y).2.2,
    (_, _), mem_intervalList (axes .sum).1 (axes .sum).2.1 (axes .sum).2.2, rfl⟩

def touches (known : List Cell) (c : Cell) : Bool :=
  known.any fun d => decide (adjacent d c)

def flood : Nat → List Cell → List Cell → List Cell
  | 0, known, _ => known
  | n+1, known, waiting =>
    match waiting.find? (touches known) with
    | none => known
    | some c => flood n (c :: known) (waiting.erase c)

def floodSlab : List Cell → List Cell
  | [] => []
  | c :: cs => flood 23 [c] cs

def connectedCheck (cs : List Cell) : Bool :=
  let reached := floodSlab cs
  cs.all fun c => decide (c ∈ reached)

private theorem flood_invariant (Q : Cell → Prop) (seed : Cell) (n : Nat)
    (known waiting : List Cell) (hv : ∀ c ∈ known, Q c ↔ Q seed)
    (step : ∀ c ∈ known, ∀ d ∈ waiting, adjacent c d → (Q c ↔ Q d))
    (remain : ∀ c ∈ waiting, ∀ d ∈ waiting, adjacent c d → (Q c ↔ Q d)) :
    ∀ c ∈ flood n known waiting, Q c ↔ Q seed := by
  induction n generalizing known waiting with
  | zero => exact hv
  | succ n ih =>
    rw [flood]
    generalize he : waiting.find? (touches known) = r
    cases r with
    | none => exact hv
    | some d =>
      have hd : d ∈ waiting := List.mem_of_find?_eq_some he
      have hTouch : touches known d = true := List.find?_some he
      obtain ⟨c,hc,hcd⟩ := List.any_eq_true.mp hTouch
      have hvd : Q d ↔ Q seed := (step c hc d hd (of_decide_eq_true hcd)).symm.trans (hv c hc)
      apply ih
      · intro e hE
        rw [List.mem_cons] at hE
        rcases hE with rfl|hE
        · exact hvd
        · exact hv _ hE
      · intro e hE f hF hC
        have hF' := List.mem_of_mem_erase hF
        rw [List.mem_cons] at hE
        rcases hE with rfl|hE
        · exact remain _ hd _ hF' hC
        · exact step _ hE _ hF' hC
      · intro e hE f hF hC
        exact remain _ (List.mem_of_mem_erase hE) _ (List.mem_of_mem_erase hF) hC

theorem connected_sound (cs : List Cell) (h : connectedCheck cs = true) (Q : Cell → Prop)
    (someTrue : ∃ c ∈ cs, Q c)
    (edge : ∀ c ∈ cs, ∀ d ∈ cs, adjacent c d → (Q c ↔ Q d)) :
    ∀ c ∈ cs, Q c := by
  cases cs with
  | nil => simp at someTrue
  | cons seed rest =>
    have hv := flood_invariant Q seed 23 [seed] rest
      (by intro c hc; rw [List.mem_singleton.mp hc])
      (by
        intro c hc d hd hD
        exact edge _ (by simp [List.mem_singleton.mp hc]) _ (List.mem_cons_of_mem _ hd) hD)
      (by intro c hc d hd hD; exact edge _ (List.mem_cons_of_mem _ hc) _ (List.mem_cons_of_mem _ hd) hD)
    have hh (c : Cell) (hc : c ∈ seed :: rest) : Q c ↔ Q seed :=
      hv _ (of_decide_eq_true (List.all_eq_true.mp h c hc))
    obtain ⟨d,hd,hQ⟩ := someTrue
    exact fun c hc => (hh c hc).mpr ((hh d hd).mp hQ)

theorem convex_slab {s : Finset Cell} (hs : s.Nonempty) (hsub : s ⊆ (hex 2).cells)
    (hv : Convex ℝ (realization s))
    (hconn : ∀ X ∈ intervalList, ∀ Y ∈ intervalList, ∀ S ∈ intervalList,
      connectedCheck (slabCells (box X Y S)) = true) :
    ∃ X ∈ intervalList, ∃ Y ∈ intervalList, ∃ S ∈ intervalList,
      (slabCells (box X Y S)).toFinset = s := by
  obtain ⟨X,hX,Y,hY,S,hS,he⟩ := tight_indices hs hsub
  refine ⟨X,hX,Y,hY,S,hS,?_⟩
  have herr : ∀ c ∈ slabCells (box X Y S), c ∈ (tight s hs).cells := by
    intro c hc
    rw [he]
    exact (mem_slabCells.mp hc).2
  apply Finset.Subset.antisymm
  · have hsome : ∃ c ∈ slabCells (box X Y S), c ∈ s := by
      have hnonempty := hs
      obtain ⟨c,hc⟩ := hnonempty
      exact ⟨c, mem_slabCells.mpr ⟨hsub hc, he ▸ subset_tight s hs hc⟩,hc⟩
    intro c hc
    exact connected_sound _ (hconn X hX Y hY S hS) (· ∈ s) hsome
      (fun u hu v hv' e => tight_edge hs hv (herr u hu) (herr v hv') e) c
      (List.mem_toFinset.mp hc)
  · intro c hc
    exact List.mem_toFinset.mpr (mem_slabCells.mpr ⟨hsub hc, he ▸ subset_tight s hs hc⟩)

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

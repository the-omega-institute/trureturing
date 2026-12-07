/- GID: D5/S3/Geometry/AngularReadouts/SplitPathSurvivors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SplitPathSurvivors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The consistent single selected incidences with completion edges off are the alternating-path witnesses, preserving matrix marks. -/
import D5.S3.Geometry.AngularReadouts.SplitPathGraph
import D5.S3.Geometry.AngularReadouts.SplitPathMatching

namespace D5.S3.Geometry.AngularReadouts.SplitPathSurvivors

open SplitPathGraph SplitPathMatching
open PermutationTiles (Grid)

set_option autoImplicit false

abbrev Bits (m : ℕ) := SplitPathGraph.Vertex m → Fin 3 → Bool

/-- Consistent choices of one incidence per vertex with the completion edges off. -/
structure Survives {m : ℕ} (x : Bits m) : Prop where
  agree : ∀ v i, x (SplitPathGraph.neighbor v i) i = x v i
  once : ∀ v, ∃! i, x v i = true
  gap : ∀ b i k, x (b,i,Sum.inr k) 2 = false
  first : ∀ b i, x (b,i,Sum.inl 0) 0 = false
  last : ∀ b i, x (b,i,Sum.inl (Fin.last (m+1))) 1 = false

variable {m : ℕ}

private theorem firstLeg_succ (b : Bool) (i : Fin (m+2)) (k : Fin (m+1)) :
    firstLeg (b,i,Sum.inl k.succ) = (b,i,Sum.inr k) := by
  simp [firstLeg]

private theorem secondLeg_castSucc (b : Bool) (i : Fin (m+2)) (k : Fin (m+1)) :
    secondLeg (b,i,Sum.inl k.castSucc) = (b,i,Sum.inr k) := by
  simp [secondLeg, k.isLt]

private theorem gap_unique (l r : Bool) :
    (∃! a : Fin 3, (![l,r,false] : Fin 3 → Bool) a = true) ↔ r = !l := by
  cases l <;> cases r <;> simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]

private theorem gap_second {x : Bits m} (h : Survives x)
    (b : Bool) (i : Fin (m+2)) (k : Fin (m+1)) :
    x (b,i,Sum.inr k) 1 = !(x (b,i,Sum.inr k) 0) := by
  apply (gap_unique _ _).mp
  have hv : (![x (b,i,Sum.inr k) 0, x (b,i,Sum.inr k) 1, false] : Fin 3 → Bool) =
      x (b,i,Sum.inr k) := by
    funext a
    fin_cases a <;> simp [h.gap]
  rw [hv]
  exact h.once _

/-- At an internal separator read the first leg of the terminal on the right.
    The right virtual separator is true, so its negation at the terminal is off. -/
private def directions (x : Bits m) (b : Bool) (i : Fin (m+2)) : Fin (m+2+1) → Bool :=
  Fin.lastCases true (fun j => x (b,i,Sum.inl j) 0)

@[simp] private theorem directions_castSucc (x : Bits m) (b : Bool) (i j : Fin (m+2)) :
    directions x b i j.castSucc = x (b,i,Sum.inl j) 0 := by
  simp [directions]

@[simp] private theorem directions_last (x : Bits m) (b : Bool) (i : Fin (m+2)) :
    directions x b i (Fin.last (m+2)) = true := by
  simp [directions]

private theorem directions_gap {x : Bits m} (h : Survives x)
    (b : Bool) (i : Fin (m+2)) (k : Fin (m+1)) :
    directions x b i k.succ.castSucc = x (b,i,Sum.inr k) 0 := by
  rw [directions_castSucc]
  exact h.agree (b,i,Sum.inr k) 0

private theorem directions_second {x : Bits m} (h : Survives x)
    (b : Bool) (i j : Fin (m+2)) :
    (!(directions x b i j.succ)) = x (b,i,Sum.inl j) 1 := by
  induction j using Fin.lastCases with
  | last => simpa using (h.last b i).symm
  | cast k =>
    rw [Fin.succ_castSucc, directions_gap h, ← gap_second h]
    exact h.agree (b,i,Sum.inr k) 1 |>.symm

private theorem pathOfBits {x : Bits m} (h : Survives x) (b : Bool) (i : Fin (m+2)) :
    PathMatching (directions x b i) (fun j => x (b,i,Sum.inl j) 2) where
  first := by
    rw [← Fin.castSucc_zero (n := m+2), directions_castSucc]
    exact h.first b i
  last := directions_last x b i
  terminal j := by
    rw [directions_castSucc, directions_second h]
    have hv : (![x (b,i,Sum.inl j) 0, x (b,i,Sum.inl j) 1, x (b,i,Sum.inl j) 2] :
        Fin 3 → Bool) = x (b,i,Sum.inl j) := by
      funext a
      fin_cases a <;> rfl
    rw [hv]
    exact h.once _

private def gridOfBits (x : Bits m) : Grid (m+2) where
  mark i j := x (false,i,Sum.inl j) 2
  hor := directions x false
  ver := directions x true

private theorem supports_gridOfBits {x : Bits m} (h : Survives x) :
    Supports (gridOfBits x) := by
  constructor
  · exact pathOfBits h false
  · intro i
    have mark_eq (j : Fin (m+2)) : x (false,j,Sum.inl i) 2 = x (true,i,Sum.inl j) 2 :=
      h.agree (true,i,Sum.inl j) 2
    simpa only [gridOfBits, mark_eq] using pathOfBits h true i

private def gridDirection (g : Grid (m+2)) (b : Bool) (i : Fin (m+2)) :
    Fin (m+2+1) → Bool := if b then g.ver i else g.hor i

private def gridMark (g : Grid (m+2)) (b : Bool) (i j : Fin (m+2)) : Bool :=
  if b then g.mark j i else g.mark i j

private theorem gridPath {g : Grid (m+2)} (h : Supports g) (b : Bool) (i : Fin (m+2)) :
    PathMatching (gridDirection g b i) (gridMark g b i) := by
  cases b
  · exact h.1 i
  · exact h.2 i

private def bitsOfGrid (g : Grid (m+2)) : Bits m
  | (b,i,Sum.inl j) =>
    ![gridDirection g b i j.castSucc, !(gridDirection g b i j.succ), gridMark g b i j]
  | (b,i,Sum.inr k) =>
    ![gridDirection g b i k.succ.castSucc, !(gridDirection g b i k.succ.castSucc), false]

private theorem bitsOfGrid_first {g : Grid (m+2)} (h : Supports g)
    (b : Bool) (i : Fin (m+2)) : bitsOfGrid g (b,i,Sum.inl 0) 0 = false := by
  simpa [bitsOfGrid] using (gridPath h b i).first

private theorem bitsOfGrid_last {g : Grid (m+2)} (h : Supports g)
    (b : Bool) (i : Fin (m+2)) :
    bitsOfGrid g (b,i,Sum.inl (Fin.last (m+1))) 1 = false := by
  simp [bitsOfGrid, (gridPath h b i).last]

private theorem bitsOfGrid_agree {g : Grid (m+2)} (h : Supports g)
    (v : Vertex m) (a : Fin 3) : bitsOfGrid g (neighbor v a) a = bitsOfGrid g v a := by
  rcases v with ⟨b,i,j|k⟩
  · fin_cases a
    · change bitsOfGrid g (firstLeg (b,i,Sum.inl j)) 0 = bitsOfGrid g (b,i,Sum.inl j) 0
      induction j using Fin.cases with
      | zero =>
        simp [firstLeg, bitsOfGrid_first h]
      | succ k =>
        rw [firstLeg_succ]
        rfl
    · change bitsOfGrid g (secondLeg (b,i,Sum.inl j)) 1 = bitsOfGrid g (b,i,Sum.inl j) 1
      induction j using Fin.lastCases with
      | last =>
        simp [secondLeg, bitsOfGrid_last h]
      | cast k =>
        rw [secondLeg_castSucc]
        rfl
    · cases b <;> rfl
  · fin_cases a <;> rfl

private theorem survives_bitsOfGrid {g : Grid (m+2)} (h : Supports g) :
    Survives (bitsOfGrid g) where
  agree := bitsOfGrid_agree h
  once := by
    rintro ⟨b,i,j|k⟩
    · exact (gridPath h b i).terminal j
    · exact (gap_unique _ _).mpr rfl
  gap _ _ _ := rfl
  first := bitsOfGrid_first h
  last := bitsOfGrid_last h

private theorem bits_grid_bits {x : Bits m} (h : Survives x) :
    bitsOfGrid (gridOfBits x) = x := by
  funext v a
  rcases v with ⟨b,i,j|k⟩
  · have mark_eq : gridMark (gridOfBits x) b i j = x (b,i,Sum.inl j) 2 := by
      cases b
      · rfl
      · exact h.agree (true,i,Sum.inl j) 2
    have dir_eq : gridDirection (gridOfBits x) b i = directions x b i := by
      cases b <;> rfl
    fin_cases a
    · change gridDirection (gridOfBits x) b i j.castSucc = x (b,i,Sum.inl j) 0
      rw [dir_eq, directions_castSucc]
    · change (!(gridDirection (gridOfBits x) b i j.succ)) = x (b,i,Sum.inl j) 1
      rw [dir_eq, directions_second h]
    · exact mark_eq
  · have dir_eq : gridDirection (gridOfBits x) b i = directions x b i := by
      cases b <;> rfl
    fin_cases a
    · change gridDirection (gridOfBits x) b i k.succ.castSucc = x (b,i,Sum.inr k) 0
      rw [dir_eq, directions_gap h]
    · change (!(gridDirection (gridOfBits x) b i k.succ.castSucc)) = x (b,i,Sum.inr k) 1
      rw [dir_eq, directions_gap h, gap_second h]
    · exact (h.gap b i k).symm

private theorem grid_bits_grid {g : Grid (m+2)} (h : Supports g) :
    gridOfBits (bitsOfGrid g) = g := by
  have dir_eq (b : Bool) (i : Fin (m+2)) :
      directions (bitsOfGrid g) b i = gridDirection g b i := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [(gridPath h b i).last]
    | cast j =>
      rw [directions_castSucc]
      rfl
  apply Grid.ext
  · rfl
  · exact funext (dir_eq false)
  · exact funext (dir_eq true)

/-- Surviving choices on the split graph give exactly the row and column path witnesses. -/
def survivorEquiv (m : ℕ) : {x : Bits m // Survives x} ≃ SplitPathMatching.Witness (m+2) where
  toFun x := ⟨gridOfBits x.val, supports_gridOfBits x.property⟩
  invFun g := ⟨bitsOfGrid g.val, survives_bitsOfGrid g.property⟩
  left_inv x := Subtype.ext (bits_grid_bits x.property)
  right_inv g := Subtype.ext (grid_bits_grid g.property)

/-- The grid mark is the selected incidence of the matrix edge at its row terminal. -/
@[simp] theorem survivorEquiv_mark (x : {x : Bits m // Survives x}) (i j : Fin (m+2)) :
    (survivorEquiv m x).val.mark i j = x.val (false,i,Sum.inl j) 2 := rfl

end D5.S3.Geometry.AngularReadouts.SplitPathSurvivors

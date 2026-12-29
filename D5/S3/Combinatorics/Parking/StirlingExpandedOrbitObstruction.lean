/- GID: D5/S3/Combinatorics/Parking/StirlingExpandedOrbitObstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingExpandedOrbitObstruction
   mirror-E: none(waiver:expanded-all-order-stirling-fibre-orbit)
   anchors: []
   utility: none
   digest: At every order at least six an actual two-word Stirling fibre has no path even with the translated block move. -/
import D5.S3.Combinatorics.Parking.StirlingForcedShell
import D5.S3.Combinatorics.Parking.StirlingExpandedOrbitSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingExpandedOrbitObstruction
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open StirlingOrbitSeed StirlingForcedShell StirlingExpandedOrbitSeed

/-- Add successive smallest-label shells to a seed word. -/
def iterWord (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | k+1 => shell (iterWord w k)

/-- The associated ordered displacement pattern, at order 6+k. -/
def iterDis : ℕ → List ℕ
  | 0 => expandedD
  | k+1 => 0 :: (iterDis k ++ [2*(6+k)+1])

theorem iterDis_zero_pattern (k : ℕ) : NoLateDoubleZero (iterDis k) := by
  induction k with
  | zero => exact expanded_zero_pattern
  | succ k ih =>
      exact zero_pattern_wrap ih (by omega)

theorem iterDis_tail (k : ℕ) : ∃ P : List ℕ, iterDis k = P ++ [2*(6+k)-1] := by
  cases k with
  | zero => exact ⟨[0,0,1,1,0,1,1,3,4,6,8], by decide⟩
  | succ k =>
      refine ⟨0 :: iterDis k, ?_⟩
      simp [iterDis]
      omega

private theorem shell_inj {u v : List ℕ} (h : shell u = shell v) : u = v := by
  change 1 :: (u.map (fun x => x+1) ++ [1]) =
    1 :: (v.map (fun x => x+1) ++ [1]) at h
  have hm := List.append_cancel_right (List.cons.inj h).2
  have h' := congrArg (List.map (fun x : ℕ => x-1)) hm
  simpa [List.map_map, Function.comp_def] using h'

/-- The actual displacement fibre has exactly the two iterated seed words. -/
theorem iter_fibre_exact (k : ℕ) (w : List ℕ) :
    IsStirling (6+k) w ∧ dis w = iterDis k ↔
      w = iterWord expandedA k ∨ w = iterWord expandedB k := by
  induction k generalizing w with
  | zero => exact expanded_fibre_exact w
  | succ k ih =>
      obtain ⟨P,hP⟩ := iterDis_tail k
      have hstep : (IsStirling (6+k+1) w ∧ dis w = iterDis (k+1)) ↔
          ∃ u, IsStirling (6+k) u ∧ dis u = iterDis k ∧ w = shell u :=
        shell_fibre_iff (by omega) hP (iterDis_zero_pattern k)
      change (IsStirling (6+k+1) w ∧ dis w = iterDis (k+1)) ↔
        w = shell (iterWord expandedA k) ∨ w = shell (iterWord expandedB k)
      rw [hstep]
      constructor
      · rintro ⟨u,hu,hd,rfl⟩
        rcases (ih u).mp ⟨hu,hd⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · obtain ⟨hu,hd⟩ := (ih (iterWord expandedA k)).mpr (Or.inl rfl)
          exact ⟨_,hu,hd,rfl⟩
        · obtain ⟨hu,hd⟩ := (ih (iterWord expandedB k)).mpr (Or.inr rfl)
          exact ⟨_,hu,hd,rfl⟩

/-- The two recursively specified actual vertices are distinct at every order. -/
theorem iter_seeds_distinct (k : ℕ) : iterWord expandedA k ≠ iterWord expandedB k := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro he
    exact ih (shell_inj he)

/-- Every expanded move whose endpoints both remain in the actual iterated fibre is trivial. -/
theorem iter_fibre_move_rigid (k : ℕ) (u v : List ℕ)
    (hu : IsStirling (6+k) u ∧ dis u = iterDis k)
    (hv : IsStirling (6+k) v ∧ dis v = iterDis k)
    (hm : ExpandedMove (6+k) u v) : u=v := by
  induction k generalizing u v with
  | zero => exact expanded_seed_move_rigid u v hu hv hm
  | succ k ih =>
      obtain ⟨P,hP⟩ := iterDis_tail k
      have hsu : (IsStirling (6+k+1) u ∧ dis u = iterDis (k+1)) ↔
          ∃ x, IsStirling (6+k) x ∧ dis x = iterDis k ∧ u = shell x :=
        shell_fibre_iff (by omega) hP (iterDis_zero_pattern k)
      have hsv : (IsStirling (6+k+1) v ∧ dis v = iterDis (k+1)) ↔
          ∃ x, IsStirling (6+k) x ∧ dis x = iterDis k ∧ v = shell x :=
        shell_fibre_iff (by omega) hP (iterDis_zero_pattern k)
      obtain ⟨a,ha,had,rfl⟩ := hsu.mp hu
      obtain ⟨b,hb,hbd,rfl⟩ := hsv.mp hv
      by_contra hne
      have hn : a ≠ b := fun he => hne (congrArg shell he)
      have hmove := shell_expandedMove_reflect (6+k) a b ha hb hn hm
      exact hn (ih a b ⟨ha,had⟩ ⟨hb,hbd⟩ hmove)

/-- Actual directed move restricted to the given order and displacement fibre. -/
def MoveAt (m : ℕ) (d u v : List ℕ) : Prop :=
    (IsStirling m u ∧ dis u = d) ∧ (IsStirling m v ∧ dis v = d) ∧
      ExpandedMove m u v

/-- Undirected graph adjacency for a prescribed displacement fibre. -/
def EdgeAt (m : ℕ) (d u v : List ℕ) : Prop :=
    MoveAt m d u v ∨ MoveAt m d v u

def FibreEdge (k : ℕ) (u v : List ℕ) : Prop :=
    EdgeAt (6+k) (iterDis k) u v

/-- Even a finite sequence of the four allowed moves in the fibre cannot change words. -/
theorem iter_fibre_path_rigid (k : ℕ) {u v : List ℕ}
    (h : Relation.ReflTransGen (FibreEdge k) u v) : u=v := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rcases hs with hs | hs
      · exact ih.trans (iter_fibre_move_rigid k _ _ hs.1 hs.2.1 hs.2.2)
      · exact ih.trans (iter_fibre_move_rigid k _ _ hs.1 hs.2.1 hs.2.2).symm

/-- For every k, the actual two vertices at order 6+k are disconnected. -/
theorem infinite_orbit_obstruction (k : ℕ) :
    (∀ w : List ℕ, IsStirling (6+k) w ∧ dis w = iterDis k ↔
      w = iterWord expandedA k ∨ w = iterWord expandedB k) ∧
    iterWord expandedA k ≠ iterWord expandedB k ∧
    ¬ Relation.ReflTransGen (FibreEdge k) (iterWord expandedA k) (iterWord expandedB k) := by
  refine ⟨iter_fibre_exact k, iter_seeds_distinct k, ?_⟩
  intro hp
  exact iter_seeds_distinct k (iter_fibre_path_rigid k hp)

/-- At every order m≥5 some actual two-word fibre has distinct connected components,
even after making the graph explicitly undirected. -/
theorem every_order_disconnected (m : ℕ) (hm : 6 ≤ m) :
    ∃ d u v : List ℕ, (∀ w, IsStirling m w ∧ dis w = d ↔ w = u ∨ w = v) ∧
      u ≠ v ∧ ¬ Relation.ReflTransGen (EdgeAt m d) u v := by
  let k := m-6
  have he : m = 6+k := by dsimp [k]; omega
  rw [he]
  exact ⟨iterDis k,iterWord expandedA k,iterWord expandedB k,infinite_orbit_obstruction k⟩

#print axioms every_order_disconnected
#print axioms iterDis_zero_pattern
#print axioms iterDis_tail
#print axioms iter_fibre_exact
#print axioms iter_seeds_distinct
#print axioms iter_fibre_move_rigid
#print axioms iter_fibre_path_rigid
#print axioms infinite_orbit_obstruction

end D5.S3.Combinatorics.Parking.StirlingExpandedOrbitObstruction

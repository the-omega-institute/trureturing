/- GID: D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed
   mirror-E: none(waiver:expanded-orbit-seed)
   anchors: []
   utility: none
   digest: Exact order-six Stirling fibre and unguarded six-position block move reflection. -/
import D5.S3.Combinatorics.Parking.StirlingForcedShell
import D5.S3.Combinatorics.Parking.StirlingShellMoveReflection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingExpandedOrbitSeed

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open StirlingOrbitSeed StirlingForcedShell

def expandedA : List ℕ := [1,2,2,3,6,6,4,5,5,4,3,1]
def expandedB : List ℕ := [2,6,6,2,1,3,4,5,5,4,3,1]
def expandedD : List ℕ := [0,0,1,1,0,1,1,3,4,6,8,11]

private theorem bounded {n : ℕ} {w : List ℕ} (h : IsStirling n w) :
    ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  have hc : 0 < w.count x := List.count_pos_iff.mpr hx
  rw [h.2.1 x] at hc
  by_contra hn
  simp [hn] at hc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Exact finite reflection using the actual displacement-pruned search. -/
theorem expanded_search_exact :
    (search 6 expandedD []).filter (stirlingCheck 6) = [expandedA, expandedB] := by
  decide

/-- The entire actual order-six fibre of the new seed. -/
theorem expanded_fibre_exact (w : List ℕ) :
    IsStirling 6 w ∧ dis w = expandedD ↔ w = expandedA ∨ w = expandedB := by
  constructor
  · rintro ⟨h, hd⟩
    have hm : w ∈ search 6 expandedD [] :=
      mem_search_of_disAux_eq (bounded h) (by rw [disAux_empty, hd])
    have hf : w ∈ (search 6 expandedD []).filter (stirlingCheck 6) :=
      List.mem_filter.mpr ⟨hm, stirlingCheck_complete h⟩
    rw [expanded_search_exact] at hf
    simpa using hf
  · rintro (rfl | rfl)
    · constructor
      · apply stirlingCheck_sound
        · intro x hx
          simp [expandedA] at hx
          omega
        · decide
      · decide
    · constructor
      · apply stirlingCheck_sound
        · intro x hx
          simp [expandedB] at hx
          omega
        · decide
      · decide

/-- The seed pair has no direct natural move in either direction. -/
theorem expanded_no_raw_move :
    expandedB ∉ rawMoves 6 expandedA ∧ expandedA ∉ rawMoves 6 expandedB := by
  decide

theorem expanded_zero_pattern : NoLateDoubleZero expandedD := by
  intro x hx hs
  have hm : x ∈ expandedD := hs.subset (by simp)
  have hb : x ≤ 11 := by simp [expandedD] at hm; omega
  have hfin : ∀ y : Fin 12, 0 < y.val → ¬ List.Sublist [y.val,0,0] expandedD := by
    decide
  exact hfin ⟨x,by omega⟩ hx hs

/-- Both translated six-position patterns. -/
def blockLeft (k : ℕ) : List ℕ := [k+1,k+2,k+2,k+3,k+5,k+5]
def blockRight (k : ℕ) : List ℕ := [k+2,k+5,k+5,k+2,k+1,k+3]

def AvoidTranslated (w : List ℕ) : Prop :=
  ∀ k : ℕ, ¬ List.IsInfix (blockLeft k) w ∧ ¬ List.IsInfix (blockRight k) w

/-- No translated six-position block occurs in either literal seed. -/
theorem expanded_avoid : AvoidTranslated expandedA ∧ AvoidTranslated expandedB := by
  have hA : ∀ k : Fin 7, ¬ List.IsInfix (blockLeft k.val) expandedA ∧
    ¬ List.IsInfix (blockRight k.val) expandedA := by decide
  have hB : ∀ k : Fin 7, ¬ List.IsInfix (blockLeft k.val) expandedB ∧
    ¬ List.IsInfix (blockRight k.val) expandedB := by decide
  constructor
  · intro k
    by_cases hk : k < 7
    · exact hA ⟨k,hk⟩
    · constructor
      · intro h
        have hm : k+1 ∈ expandedA := h.sublist.subset (by simp [blockLeft])
        simp [expandedA] at hm
        omega
      · intro h
        have hm : k+1 ∈ expandedA := h.sublist.subset (by simp [blockRight])
        simp [expandedA] at hm
        omega
  · intro k
    by_cases hk : k < 7
    · exact hB ⟨k,hk⟩
    · constructor
      · intro h
        have hm : k+1 ∈ expandedB := h.sublist.subset (by simp [blockLeft])
        simp [expandedB] at hm
        omega
      · intro h
        have hm : k+1 ∈ expandedB := h.sublist.subset (by simp [blockRight])
        simp [expandedB] at hm
        omega

/-- Unguarded substitution relation. The guarded move is a subrelation. -/
def BlockMove (u v : List ℕ) : Prop :=
  ∃ k pre post,
    (u = pre ++ blockLeft k ++ post ∧ v = pre ++ blockRight k ++ post) ∨
    (u = pre ++ blockRight k ++ post ∧ v = pre ++ blockLeft k ++ post)

/-- Moving in a translated-block direction has a literal occurrence as source. -/
theorem avoid_no_blockMove {u v : List ℕ} (h : AvoidTranslated u) :
    ¬ BlockMove u v := by
  rintro ⟨k, pre, post, hm | hm⟩
  · exact (h k).1 ⟨pre,post,hm.1.symm⟩
  · exact (h k).2 ⟨pre,post,hm.1.symm⟩

private theorem map_pred_succ (w : List ℕ) :
    (w.map (fun x => x+1)).map (fun x => x-1) = w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons]
    rw [ih]
    simp

private theorem map_pred_left (k : ℕ) (hk : 0 < k) :
    (blockLeft k).map (fun x => x-1) = blockLeft (k-1) := by
  have h1 : k+1-1 = k-1+1 := by omega
  have h2 : k+2-1 = k-1+2 := by omega
  have h3 : k+3-1 = k-1+3 := by omega
  have h5 : k+5-1 = k-1+5 := by omega
  simp only [blockLeft,List.map_cons,List.map_nil,h1,h2,h3,h5]

private theorem map_pred_right (k : ℕ) (hk : 0 < k) :
    (blockRight k).map (fun x => x-1) = blockRight (k-1) := by
  have h1 : k+1-1 = k-1+1 := by omega
  have h2 : k+2-1 = k-1+2 := by omega
  have h3 : k+3-1 = k-1+3 := by omega
  have h5 : k+5-1 = k-1+5 := by omega
  simp only [blockRight,List.map_cons,List.map_nil,h1,h2,h3,h5]

private theorem strip_shell {u pre pat post : List ℕ} {a b : ℕ}
    (h : shell u = a :: (pre ++ pat ++ post ++ [b])) :
    u.map (fun x => x+1) = pre ++ pat ++ post := by
  change 1 :: (u.map (fun x => x+1) ++ [1]) = _ at h
  exact List.append_inj_left' (List.cons.inj h).2 rfl

private theorem shell_block_forward_reflect {u v pre post : List ℕ} {k : ℕ}
    (hpos : ∀ x ∈ u, 0 < x)
    (hu : shell u = pre ++ blockLeft k ++ post)
    (hv : shell v = pre ++ blockRight k ++ post) :
    BlockMove u v := by
  cases pre with
  | nil =>
    have h₁ := congrArg List.head? hu
    have h₂ := congrArg List.head? hv
    simp [shell,blockLeft] at h₁
    simp [shell,blockRight] at h₂
  | cons a pre =>
    cases he : post.reverse with
    | nil =>
      have hp : post = [] := by simpa using congrArg List.reverse he
      rw [hp] at hu
      have hh := congrArg (fun w : List ℕ => w.reverse.head?) hu
      simp [shell,blockLeft,List.reverse_append] at hh
    | cons b rev =>
      have hp : post = rev.reverse ++ [b] := by
        simpa [List.reverse_cons] using congrArg List.reverse he
      have hu' : shell u = a :: (pre ++ blockLeft k ++ rev.reverse ++ [b]) := by
        simpa [hp,List.append_assoc] using hu
      have hv' : shell v = a :: (pre ++ blockRight k ++ rev.reverse ++ [b]) := by
        simpa [hp,List.append_assoc] using hv
      have htU := strip_shell hu'
      have htV := strip_shell hv'
      have hmin : k+1 ∈ u.map (fun x => x+1) := by
        rw [htU]
        simp [blockLeft]
      obtain ⟨x,hx,heq⟩ := List.mem_map.mp hmin
      have hk : 0 < k := by have := hpos x hx; omega
      have hU := congrArg (List.map (fun x => x-1)) htU
      have hV := congrArg (List.map (fun x => x-1)) htV
      simp only [map_pred_succ,List.map_append,map_pred_left k hk] at hU
      simp only [map_pred_succ,List.map_append,map_pred_right k hk] at hV
      exact ⟨k-1,pre.map (fun x => x-1),rev.reverse.map (fun x => x-1),Or.inl ⟨hU,hV⟩⟩

/-- Even an unguarded translated-block move between shells reflects to an inner move. -/
theorem shell_blockMove_reflect {u v : List ℕ}
    (hu : ∀ x ∈ u, 0 < x) (hv : ∀ x ∈ v, 0 < x)
    (h : BlockMove (shell u) (shell v)) : BlockMove u v := by
  rcases h with ⟨k,pre,post,hm | hm⟩
  · exact shell_block_forward_reflect hu hm.1 hm.2
  · obtain ⟨j,p,s,hh | hh⟩ := shell_block_forward_reflect hv hm.2 hm.1
    · exact ⟨j,p,s,Or.inr ⟨hh.2,hh.1⟩⟩
    · exact ⟨j,p,s,Or.inl ⟨hh.2,hh.1⟩⟩

/-- Expanded generator: the three raw natural moves or the unguarded block rewrite. -/
def ExpandedMove (n : ℕ) (u v : List ℕ) : Prop :=
  v ∈ rawMoves n u ∨ BlockMove u v

/-- Every within-fibre move of the expanded type at the actual order-six seed is trivial. -/
theorem expanded_seed_move_rigid (u v : List ℕ)
    (hu : IsStirling 6 u ∧ dis u = expandedD)
    (hv : IsStirling 6 v ∧ dis v = expandedD)
    (hm : ExpandedMove 6 u v) : u = v := by
  rcases (expanded_fibre_exact u).mp hu with rfl | rfl
  · rcases hm with hm | hm
    · rcases (expanded_fibre_exact v).mp hv with rfl | rfl
      · rfl
      · exact False.elim (expanded_no_raw_move.1 hm)
    · exact False.elim (avoid_no_blockMove expanded_avoid.1 hm)
  · rcases hm with hm | hm
    · rcases (expanded_fibre_exact v).mp hv with rfl | rfl
      · exact False.elim (expanded_no_raw_move.2 hm)
      · rfl
    · exact False.elim (avoid_no_blockMove expanded_avoid.2 hm)

/-- All four expanded moves between different smallest-label shells reflect inward. -/
theorem shell_expandedMove_reflect (n : ℕ) (u v : List ℕ)
    (hu : IsStirling n u) (hv : IsStirling n v) (hne : u ≠ v)
    (hm : ExpandedMove (n+1) (shell u) (shell v)) : ExpandedMove n u v := by
  rcases hm with hm | hm
  · exact Or.inl (StirlingShellMoveReflection.shell_raw_move_reflect n u v hu hne hm)
  · have hp : ∀ x ∈ u, 0 < x := by
      intro x hx
      have := bounded hu x hx
      omega
    have hq : ∀ x ∈ v, 0 < x := by
      intro x hx
      have := bounded hv x hx
      omega
    exact Or.inr (shell_blockMove_reflect hp hq hm)

#print axioms expanded_search_exact
#print axioms expanded_fibre_exact
#print axioms expanded_no_raw_move
#print axioms expanded_zero_pattern
#print axioms expanded_avoid
#print axioms avoid_no_blockMove
#print axioms shell_blockMove_reflect
#print axioms expanded_seed_move_rigid
#print axioms shell_expandedMove_reflect

end D5.S3.Combinatorics.Parking.StirlingExpandedOrbitSeed


/- GID: D5/S3/Combinatorics/Parking/StirlingOrbitSeed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingOrbitSeed
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Exact Stirling displacement seed fibre and symbolic interior shell projection. -/
import D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingOrbitSeed

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

/-- Displacement readout from an arbitrary occupied list, using the actual parking step. -/
def disAux : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | p :: ps, occ =>
      let s := firstFree occ p
      (s - p) :: disAux ps (s :: occ)

theorem disAux_zip (w occ : List ℕ) :
    disAux w occ = List.zipWith (fun s p => s - p) (parkAux w occ) w := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux, parkAux, ih]

theorem disAux_empty (w : List ℕ) : disAux w [] = dis w := by
  exact disAux_zip w []

private theorem mem_range_one (v n : ℕ) :
    v ∈ List.range' 1 n ↔ 1 ≤ v ∧ v ≤ n := by
  have general (s m : ℕ) : v ∈ List.range' s m ↔ s ≤ v ∧ v < s + m := by
    induction m generalizing s with
    | zero => simp
    | succ m ih =>
      rw [show List.range' s (m+1) = s :: List.range' (s+1) m from rfl]
      simp only [List.mem_cons, ih]
      omega
  rw [general]
  omega

/-- Enumerate only preferences matching each prescribed displacement as it is read. -/
def search (n : ℕ) : List ℕ → List ℕ → List (List ℕ)
  | [], _ => [[]]
  | d :: ds, occ =>
      (List.range' 1 n).flatMap (fun p =>
        let s := firstFree occ p
        if s - p = d then (search n ds (s :: occ)).map (List.cons p) else [])

/-- The pruned search is complete for the actual displacement readout and bounded preferences. -/
theorem mem_search_of_disAux_eq {n : ℕ} {w occ D : List ℕ}
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n) (h : disAux w occ = D) :
    w ∈ search n D occ := by
  induction w generalizing occ D with
  | nil =>
    have hD : D = [] := h.symm
    subst D
    simp [disAux, search]
  | cons p ps ih =>
    cases D with
    | nil => simp [disAux] at h
    | cons d ds =>
      have hp := hb p (by simp)
      have hps : ∀ x ∈ ps, 1 ≤ x ∧ x ≤ n := by
        intro x hx
        exact hb x (by simp [hx])
      change (firstFree occ p - p) :: disAux ps (firstFree occ p :: occ) = d :: ds at h
      obtain ⟨he, ht⟩ := List.cons.inj h
      simp only [search, List.mem_flatMap]
      refine ⟨p, (mem_range_one p n).mpr hp, ?_⟩
      rw [ite_eq_left he]
      exact List.mem_map.mpr ⟨ps, ih hps ht, rfl⟩

private theorem bounded_labels_of_stirling {n : ℕ} {w : List ℕ}
    (h : IsStirling n w) : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  have hc : 0 < w.count x := List.count_pos_iff.mpr hx
  rw [h.2.1 x] at hc
  by_contra hbad
  simp [hbad] at hc

/-- Finite test for the literal Stirling conditions, on a bounded preference list. -/
def stirlingCheck (n : ℕ) (w : List ℕ) : Bool :=
  decide (w.length = 2*n) &&
    ((List.range' 1 n).all (fun v => decide (w.count v = 2)) &&
     (List.range' 1 n).all (fun v =>
       (List.range' 1 n).all (fun u => decide (u ≤ v → ¬ List.Sublist [v,u,v] w))))

theorem stirlingCheck_complete {n : ℕ} {w : List ℕ}
    (h : IsStirling n w) : stirlingCheck n w = true := by
  simp only [stirlingCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.1, ?_, ?_⟩
  · intro v hv
    rw [h.2.1 v, ite_eq_left ((mem_range_one v n).mp hv)]
  · intro v _ u _ huv
    exact h.2.2 v u huv

theorem stirlingCheck_sound {n : ℕ} {w : List ℕ}
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n) (h : stirlingCheck n w = true) :
    IsStirling n w := by
  simp only [stirlingCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    by_cases hv : 1 ≤ v ∧ v ≤ n
    · rw [ite_eq_left hv]
      exact h.2.1 v ((mem_range_one v n).mpr hv)
    · rw [ite_eq_right hv]
      by_contra hne
      have hm : v ∈ w := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
      exact hv (hb v hm)
  · intro v u huv hs
    have hv : v ∈ w := hs.subset (by simp)
    have hu : u ∈ w := hs.subset (by simp)
    exact h.2.2 v ((mem_range_one v n).mpr (hb v hv))
      u ((mem_range_one u n).mpr (hb u hu)) huv hs

def seed₁ : List ℕ := [1,2,2,3,5,5,4,4,3,1]
def seed₂ : List ℕ := [2,5,5,2,1,3,4,4,3,1]
def seedDisplacement : List ℕ := [0,0,1,1,0,1,3,4,6,9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Exact finite reflection over the displacement-pruned search; no native oracle. -/
theorem seed_search_exact :
    (search 5 seedDisplacement []).filter (stirlingCheck 5) = [seed₁,seed₂] := by
  decide

/-- The actual order-five displacement fibre contains exactly the two seed words. -/
theorem seed_fibre_exact (w : List ℕ) :
    IsStirling 5 w ∧ dis w = seedDisplacement ↔ w = seed₁ ∨ w = seed₂ := by
  constructor
  · rintro ⟨h, hd⟩
    have hm : w ∈ search 5 seedDisplacement [] :=
      mem_search_of_disAux_eq (bounded_labels_of_stirling h) (by rw [disAux_empty, hd])
    have hf : w ∈ (search 5 seedDisplacement []).filter (stirlingCheck 5) :=
      List.mem_filter.mpr ⟨hm, stirlingCheck_complete h⟩
    rw [seed_search_exact] at hf
    simpa using hf
  · rintro (rfl | rfl)
    · constructor
      · apply stirlingCheck_sound
        · intro x hx
          simp [seed₁] at hx
          omega
        · decide
      · decide
    · constructor
      · apply stirlingCheck_sound
        · intro x hx
          simp [seed₂] at hx
          omega
        · decide
      · decide

/-- Global transposition of two designated labels. -/
def swapLabels (a b : ℕ) (w : List ℕ) : List ℕ :=
  w.map (fun x => if x = a then b else if x = b then a else x)

/-- Half-open interval from first to last occurrence, inclusive of both copies. -/
def intervalStart (w : List ℕ) (a : ℕ) : ℕ := w.idxOf a
def intervalStop (w : List ℕ) (a : ℕ) : ℕ := w.length - (w.reverse.idxOf a)

/-- Every reinsertion gap of the entire designated interval. -/
def relocateInterval (w : List ℕ) (a : ℕ) : List (List ℕ) :=
  let i := intervalStart w a
  let j := intervalStop w a
  let block := (w.drop i).take (j-i)
  let rest := w.take i ++ w.drop j
  (List.range (rest.length+1)).map (fun k => rest.take k ++ block ++ rest.drop k)

/-- Exchange two disjoint entire intervals in their left-to-right order. -/
def exchangeIntervals (w : List ℕ) (a b : ℕ) : List (List ℕ) :=
  let i := intervalStart w a
  let j := intervalStop w a
  let k := intervalStart w b
  let l := intervalStop w b
  if i < k ∧ j ≤ k then
    [w.take i ++ (w.drop k).take (l-k) ++ (w.drop j).take (k-j) ++
      (w.drop i).take (j-i) ++ w.drop l]
  else []

/-- Raw move endpoints; the orbit fibre keeps only endpoints still in the fibre. -/
def rawMoves (n : ℕ) (w : List ℕ) : List (List ℕ) :=
  let labels := List.range' 1 n
  (labels.flatMap (fun a => labels.map (fun b => swapLabels a b w))) ++
    (labels.flatMap (relocateInterval w)) ++
    (labels.flatMap (fun a => labels.flatMap (exchangeIntervals w a)))

/-- The two actual seed words cannot be directly connected even by unfiltered moves. -/
theorem seed_no_raw_move :
    seed₂ ∉ rawMoves 5 seed₁ ∧ seed₁ ∉ rawMoves 5 seed₂ := by
  decide

/-- Consequently no single nontrivial move within the actual seed fibre is possible. -/
theorem seed_fibre_move_rigid (u v : List ℕ)
    (hu : IsStirling 5 u ∧ dis u = seedDisplacement)
    (hv : IsStirling 5 v ∧ dis v = seedDisplacement)
    (hm : v ∈ rawMoves 5 u) : u = v := by
  rcases (seed_fibre_exact u).mp hu with rfl | rfl
  · rcases (seed_fibre_exact v).mp hv with rfl | rfl
    · rfl
    · exact False.elim (seed_no_raw_move.1 hm)
  · rcases (seed_fibre_exact v).mp hv with rfl | rfl
    · exact False.elim (seed_no_raw_move.2 hm)
    · rfl

private theorem freeFrom_spec (occ : List ℕ) (fuel start : ℕ)
    (hEnd : start + fuel ∉ occ) :
    start ≤ freeFrom fuel occ start ∧ freeFrom fuel occ start ∉ occ ∧
      ∀ s, start ≤ s → s < freeFrom fuel occ start → s ∈ occ := by
  induction fuel generalizing start with
  | zero =>
      simp only [freeFrom, Nat.add_zero] at hEnd ⊢
      exact ⟨le_rfl, hEnd, fun _ h₁ h₂ => ((Nat.not_lt_of_ge h₁) h₂).elim⟩
  | succ fuel ih =>
      by_cases hStart : start ∈ occ
      · rw [freeFrom, ite_eq_left hStart]
        have hNext : start + 1 + fuel ∉ occ := by
          rwa [show start + 1 + fuel = start + (fuel + 1) by omega]
        obtain ⟨hLower, hVacant, hSkipped⟩ := ih (start + 1) hNext
        refine ⟨by omega, hVacant, ?_⟩
        intro s hs hs'
        by_cases h : s = start
        · simpa only [h] using hStart
        · exact hSkipped s (by omega) hs'
      · rw [freeFrom, ite_eq_right hStart]
        exact ⟨le_rfl, hStart, fun _ h₁ h₂ => ((Nat.not_lt_of_ge h₁) h₂).elim⟩

/-- The literal parking function returns the first vacant spot. -/
theorem firstFree_least (occ : List ℕ) (p : ℕ) :
    p ≤ firstFree occ p ∧ firstFree occ p ∉ occ ∧
      ∀ s, p ≤ s → s < firstFree occ p → s ∈ occ := by
  apply freeFrom_spec
  intro hMem
  have hBound : p + (occBound occ p + 1) ≤ occBound occ p :=
    List.le_max_of_le' p hMem le_rfl
  omega

theorem firstFree_mem_congr (occ occ' : List ℕ) (p : ℕ)
    (h : ∀ x, x ∈ occ ↔ x ∈ occ') : firstFree occ p = firstFree occ' p := by
  obtain ⟨ha, va, sa⟩ := firstFree_least occ p
  obtain ⟨hb, vb, sb⟩ := firstFree_least occ' p
  apply le_antisymm
  · by_contra! hn
    exact vb ((h _).mp (sa _ hb hn))
  · by_contra! hn
    exact va ((h _).mpr (sb _ ha hn))

theorem disAux_mem_congr (w occ occ' : List ℕ)
    (h : ∀ x, x ∈ occ ↔ x ∈ occ') : disAux w occ = disAux w occ' := by
  induction w generalizing occ occ' with
  | nil => rfl
  | cons p ps ih =>
    simp only [disAux]
    rw [firstFree_mem_congr occ occ' p h]
    congr 1
    apply ih
    intro x
    simp [h x]

/-- Add the parked smallest label and translate all remaining spots. -/
def shiftOcc (occ : List ℕ) : List ℕ := 1 :: occ.map (fun x => x+1)

private theorem shift_mem (occ : List ℕ) (x : ℕ) (hx : 0 < x) :
    x+1 ∈ shiftOcc occ ↔ x ∈ occ := by
  unfold shiftOcc
  simp only [List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨y, hy, he⟩)
    · omega
    · have hxy : y = x := by omega
      simpa only [hxy] using hy
  · intro hx'
    exact Or.inr ⟨x,hx',rfl⟩

/-- Positive preferences park one position higher in a shifted occupied lot. -/
theorem firstFree_shift (occ : List ℕ) (p : ℕ) (hp : 0 < p) :
    firstFree (shiftOcc occ) (p+1) = firstFree occ p + 1 := by
  obtain ⟨ha, va, sa⟩ := firstFree_least occ p
  obtain ⟨hb, vb, sb⟩ := firstFree_least (shiftOcc occ) (p+1)
  have hVac : firstFree occ p+1 ∉ shiftOcc occ := by
    intro h
    exact va ((shift_mem occ _ (by omega)).mp h)
  apply le_antisymm
  · by_contra! hn
    exact hVac (sb _ (by omega) hn)
  · by_contra! hn
    have hpos : 0 < firstFree (shiftOcc occ) (p+1)-1 := by omega
    have hOld := sa (firstFree (shiftOcc occ) (p+1)-1) (by omega) (by omega)
    have hNew := (shift_mem occ _ hpos).mpr hOld
    have he : firstFree (shiftOcc occ) (p+1)-1+1 =
        firstFree (shiftOcc occ) (p+1) := by omega
    exact vb (he ▸ hNew)

/-- All interior displacements survive insertion of a new smallest parked preference. -/
theorem disAux_shift (w occ : List ℕ) (hpos : ∀ x ∈ w, 0 < x) :
    disAux (w.map (fun x => x+1)) (shiftOcc occ) = disAux w occ := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih =>
    have hp := hpos p (by simp)
    have hps : ∀ x ∈ ps, 0 < x := by
      intro x hx
      exact hpos x (by simp [hx])
    simp only [List.map_cons, disAux]
    rw [firstFree_shift occ p hp]
    have hocc : ∀ x, x ∈ (firstFree occ p+1) :: shiftOcc occ ↔
        x ∈ shiftOcc (firstFree occ p :: occ) := by
      intro x
      simp [shiftOcc, or_left_comm]
    rw [disAux_mem_congr _ _ _ hocc, ih _ hps]
    congr 1
    omega

theorem disAux_append_prefix (u v occ : List ℕ) :
    (disAux (u++v) occ).take u.length = disAux u occ := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux, ih]

def shell (w : List ℕ) : List ℕ := 1 :: (w.map (fun x => x+1) ++ [1])

/-- Exact actual interior prefix of the displacement readout after the smallest-label shell. -/
theorem shell_dis_prefix (w : List ℕ) (hpos : ∀ x ∈ w, 0 < x) :
    (dis (shell w)).take (w.length+1) = 0 :: dis w := by
  rw [← disAux_empty, ← disAux_empty]
  have hfirst : firstFree [] 1 = 1 := rfl
  change (disAux (1 :: (w.map (fun x => x+1) ++ [1])) []).take
    (w.length+1) = 0 :: disAux w []
  simp only [disAux, hfirst, Nat.sub_self, List.take_succ_cons]
  have hlen : w.length = (w.map (fun x => x+1)).length := by simp
  rw [hlen, disAux_append_prefix]
  exact congrArg (List.cons 0) (disAux_shift w [] hpos)

#print axioms disAux_zip
#print axioms disAux_empty
#print axioms mem_search_of_disAux_eq
#print axioms stirlingCheck_complete
#print axioms stirlingCheck_sound
#print axioms seed_search_exact
#print axioms seed_fibre_exact
#print axioms seed_no_raw_move
#print axioms seed_fibre_move_rigid
#print axioms firstFree_least
#print axioms firstFree_mem_congr
#print axioms disAux_mem_congr
#print axioms firstFree_shift
#print axioms disAux_shift
#print axioms disAux_append_prefix
#print axioms shell_dis_prefix

end D5.S3.Combinatorics.Parking.StirlingOrbitSeed

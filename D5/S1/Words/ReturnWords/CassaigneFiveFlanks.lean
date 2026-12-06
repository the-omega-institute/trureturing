/- GID: D5/S1/Words/ReturnWords/CassaigneFiveFlanks
   generality: G
   mirror-B: D5/B/S1/Words/ReturnWords/CassaigneFiveFlanks
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Four consecutive visits contain each used flank below the fivefold bound. -/
import D5.S1.Words.ReturnWords.CassaigneReturnGapBound

namespace D5.S1.Words.ReturnWords.CassaigneFiveFlanks

open D5.S1.Words.Complexity D5.S1.Words.ReturnWords.CassaigneReturnGapBound Set

variable {A : Type*}

/-- A positive occurrence of the prefix of `x`, indexed by the position of its left letter.
The actual factor starts at `s + 1`. -/
def PrefixVisit (u x : ℕ → A) (n s : ℕ) : Prop :=
  wordFactor u n (s + 1) = wordFactor x n 0

/-- The two surrounding letters at a start indexed by its left-letter position. -/
def flank (u : ℕ → A) (n s : ℕ) : A × A :=
  (u s, u (s + 1 + n))

def UsedFlank (u x : ℕ → A) (n : ℕ) (d : A × A) : Prop :=
  ∃ s, PrefixVisit u x n s ∧ flank u n s = d

/-- Some occurrence, including one at position zero, disagrees at the right letter. -/
def RightSpecialPrefix (u x : ℕ → A) (n : ℕ) : Prop :=
  ∃ p, wordFactor u n p = wordFactor x n 0 ∧ u (p + n) ≠ x n

private theorem prefixVisit_future {u x : ℕ → A} {n : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (S : ℕ) : ∃ t ≥ S, PrefixVisit u x n t := by
  obtain ⟨s, hs⟩ := hex
  obtain ⟨t, ht, he⟩ := future u hu n (s + 1) (S + 1)
  refine ⟨t - 1, by omega, ?_⟩
  change wordFactor u n (t - 1 + 1) = wordFactor x n 0
  rw [show t - 1 + 1 = t by omega]
  exact he.trans hs

/-- Enumerate the visits at or after the inclusive cut `S`, starting with index zero. -/
noncomputable def prefixVisits (u x : ℕ → A) (n : ℕ) (hu : UniformlyRecurrent u)
    (hex : ∃ s, PrefixVisit u x n s) (S : ℕ) : ℕ → ℕ :=
  visits (PrefixVisit u x n) (prefixVisit_future hu hex) S

section Visits

variable {u x : ℕ → A} {n S : ℕ} {hu : UniformlyRecurrent u}
variable {hex : ∃ s, PrefixVisit u x n s}

local notation "v" => prefixVisits u x n hu hex S

theorem prefixVisits_next (r : ℕ) :
    v r < v (r + 1) ∧ PrefixVisit u x n (v (r + 1)) ∧
      ∀ t, v r < t → t < v (r + 1) → ¬ PrefixVisit u x n t := by
  have h := firstAt_spec (prefixVisit_future hu hex) (v r + 1)
  exact ⟨h.1, h.2.1, fun t h₁ h₂ => h.2.2 t (by omega) h₂⟩

theorem prefixVisits_mono : StrictMono v :=
  strictMono_nat_of_lt_succ fun r => (prefixVisits_next r).1

theorem prefixVisits_mem (r : ℕ) : PrefixVisit u x n (v r) := by
  cases r with
  | zero => exact (firstAt_spec (prefixVisit_future hu hex) S).2.1
  | succ r => exact (prefixVisits_next r).2.1

theorem prefixVisits_ge_cut (r : ℕ) : S ≤ v r :=
  (firstAt_spec (prefixVisit_future hu hex) S).1.trans
    (prefixVisits_mono.monotone (Nat.zero_le r))

theorem prefixVisits_index {s : ℕ} (hs : S ≤ s) (hv : PrefixVisit u x n s) :
    ∃ r, v r = s :=
  visits_cover (prefixVisit_future hu hex) hs hv

theorem min_le_prefixVisit_gap {p q : ℕ} (hp : PrefixVisit u x n p)
    (hq : PrefixVisit u x n q) (hpq : p < q) : minGap u n ≤ q - p := by
  have h := min_le_gap (i := p + 1) (j := q + 1) (by omega) (hp.trans hq.symm)
  omega

private theorem prefixVisits_gap_le_max (r : ℕ) :
    v (r + 1) - v r ≤ maxGap u n := by
  have step := prefixVisits_next (hu := hu) (hex := hex) (S := S) r
  have h : Consecutive u n (v r + 1) (v (r + 1) + 1) := by
    refine ⟨by omega, (prefixVisits_mem r).trans step.2.1.symm, ?_⟩
    intro t h₁ h₂ he
    apply step.2.2 (t - 1) (by omega) (by omega)
    change wordFactor u n (t - 1 + 1) = wordFactor x n 0
    rw [show t - 1 + 1 = t by omega]
    exact he.trans (prefixVisits_mem r)
  have := gap_le_max hu h
  omega

private theorem prefixVisits_le_distance (r k : ℕ) :
    v (r + k) ≤ v r + k * maxGap u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgap : v (r + k + 1) - v (r + k) ≤ maxGap u n :=
      prefixVisits_gap_le_max (r + k)
    rw [Nat.succ_mul]
    change v (r + k + 1) ≤ v r + (k * maxGap u n + maxGap u n)
    omega

end Visits

/-- A single finite cut puts a representative of every used flank strictly in the past. -/
theorem exists_flank_cut {u x : ℕ → A} (hu : UniformlyRecurrent u) (n : ℕ) :
    ∃ S, ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d := by
  obtain ⟨L, hL⟩ := hu (n + 2)
  refine ⟨L + 1, fun d ⟨s, hvisit, hlabel⟩ => ?_⟩
  obtain ⟨t, _, ht, he⟩ := hL s 0
  have hcontext := disassemble_context he
  exact ⟨t, by omega, hcontext.1.trans hvisit, hcontext.2.trans hlabel⟩

theorem consecutive_flank_of {u x : ℕ → A} {n p q : ℕ}
    (hpq : p < q) (hp : PrefixVisit u x n p) (hq : PrefixVisit u x n q)
    (he : flank u n p = flank u n q)
    (hno : ∀ z, p < z → z < q → PrefixVisit u x n z → flank u n z ≠ flank u n p) :
    Consecutive u (n + 2) p q := by
  refine ⟨hpq, assemble_context (hp.trans hq.symm) (congrArg Prod.fst he)
    (congrArg Prod.snd he), ?_⟩
  intro z hz₁ hz₂ hz
  have hcontext := disassemble_context hz
  exact hno z hz₁ hz₂ (hcontext.1.trans hp) hcontext.2

/-- Under the strict gap comparison, every window of four consecutive visits after
the cut contains each used flank. The window includes both endpoints. -/
theorem all_flanks_in_four {u x : ℕ → A} {n S : ℕ} (hu : UniformlyRecurrent u)
    (hex : ∃ s, PrefixVisit u x n s)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n) (r : ℕ) {d : A × A}
    (hused : UsedFlank u x n d) :
    ∃ k ≤ 3, flank u n (prefixVisits u x n hu hex S (r + k)) = d := by
  let v := prefixVisits u x n hu hex S
  obtain ⟨t, ht, hvisit, hflank⟩ := hcut d hused
  by_contra! hmissing
  let T := {z | z < v r ∧ PrefixVisit u x n z ∧ flank u n z = d}
  have hT : T.Nonempty := ⟨t, ht.trans_le (prefixVisits_ge_cut r), hvisit, hflank⟩
  have hTb : BddAbove T := ⟨v r, fun z hz => hz.1.le⟩
  let l := sSup T
  have hl : l < v r ∧ PrefixVisit u x n l ∧ flank u n l = d := Nat.sSup_mem hT hTb
  have hlate (s : ℕ) : ∃ z ≥ s, PrefixVisit u x n z ∧ flank u n z = d := by
    obtain ⟨z, hz, he⟩ := future u hu (n + 2) t s
    have hcontext := disassemble_context he
    exact ⟨z, hz, hcontext.1.trans hvisit, hcontext.2.trans hflank⟩
  let e := firstAt (fun z => PrefixVisit u x n z ∧ flank u n z = d) hlate (v (r + 3) + 1)
  have he := firstAt_spec hlate (v (r + 3) + 1)
  change v (r + 3) + 1 ≤ e ∧ (PrefixVisit u x n e ∧ flank u n e = d) ∧
    (∀ z, v (r + 3) + 1 ≤ z → z < e → ¬ (PrefixVisit u x n z ∧ flank u n z = d)) at he
  have vm : StrictMono v := prefixVisits_mono
  have hvle : v r ≤ v (r + 3) := vm.monotone (by omega)
  have hcon : Consecutive u (n + 2) l e := by
    apply consecutive_flank_of (by omega) hl.2.1 he.2.1.1 (hl.2.2.trans he.2.1.2.symm)
    intro z hlz hze hzv hzl
    have hzd := hzl.trans hl.2.2
    by_cases hz₀ : z < v r
    · exact (not_le_of_gt hlz) (le_csSup hTb ⟨hz₀, hzv, hzd⟩)
    by_cases hz₁ : z ≤ v (r + 3)
    · obtain ⟨i, hi⟩ := prefixVisits_index (hex := hex)
        ((prefixVisits_ge_cut (hex := hex) r).trans (le_of_not_gt hz₀)) hzv
      change v i = z at hi
      have hri : r ≤ i := vm.le_iff_le.mp (by simpa only [hi] using le_of_not_gt hz₀)
      have hir : i ≤ r + 3 := vm.le_iff_le.mp (by simpa only [hi] using hz₁)
      exact hmissing (i - r) (by omega) (by
        change flank u n (v (r + (i - r))) = d
        rw [show r + (i - r) = i by omega, hi]
        exact hzd)
    · exact he.2.2 z (by omega) hze ⟨hzv, hzd⟩
  have hv₁ := vm (show r < r + 1 by omega)
  have hv₂ := vm (show r + 1 < r + 2 by omega)
  have hv₃ := vm (show r + 2 < r + 3 by omega)
  have h₁ : minGap u n ≤ v r - l :=
    min_le_prefixVisit_gap hl.2.1 (prefixVisits_mem r) hl.1
  have h₂ : minGap u n ≤ v (r + 1) - v r :=
    min_le_prefixVisit_gap (prefixVisits_mem r) (prefixVisits_mem (r + 1)) hv₁
  have h₃ : minGap u n ≤ v (r + 2) - v (r + 1) :=
    min_le_prefixVisit_gap (prefixVisits_mem (r + 1)) (prefixVisits_mem (r + 2)) hv₂
  have h₄ : minGap u n ≤ v (r + 3) - v (r + 2) :=
    min_le_prefixVisit_gap (prefixVisits_mem (r + 2)) (prefixVisits_mem (r + 3)) hv₃
  have h₅ : minGap u n ≤ e - v (r + 3) :=
    min_le_prefixVisit_gap (prefixVisits_mem (r + 3)) he.2.1.1 (by omega)
  have hmax : e - l ≤ maxGap u (n + 2) := gap_le_max hu hcon
  omega

/-- Equal right contexts give the same offsets through visit `K`, with both flank
letters aligned at each positive visit. The last right letter is included in the context. -/
theorem align_prefixVisits {u x : ℕ → A} {n S T r q K : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hcontext :
      PrefixVisit u x (n + K * maxGap u n + 1) (prefixVisits u x n hu hex S r))
    (hcontext' :
      PrefixVisit u x (n + K * maxGap u n + 1) (prefixVisits u x n hu hex T q)) :
    ∀ k ≤ K,
      prefixVisits u x n hu hex S (r + k) - prefixVisits u x n hu hex S r =
        prefixVisits u x n hu hex T (q + k) - prefixVisits u x n hu hex T q ∧
      (0 < k → flank u n (prefixVisits u x n hu hex S (r + k)) =
        flank u n (prefixVisits u x n hu hex T (q + k))) := by
  let v := prefixVisits u x n hu hex S
  let w := prefixVisits u x n hu hex T
  let D := K * maxGap u n
  have same : wordFactor u (n + D + 1) (v r + 1) = wordFactor u (n + D + 1) (w q + 1) :=
    hcontext.trans hcontext'.symm
  have vm : StrictMono v := prefixVisits_mono
  have wm : StrictMono w := prefixVisits_mono
  have char (i : ℕ) (hi : i < n + D + 1) :
      u (v r + 1 + i) = u (w q + 1 + i) := block_eq.mp same i hi
  have transport (f : ℕ) (hf : f ≤ D) :
      PrefixVisit u x n (v r + f) ↔ PrefixVisit u x n (w q + f) := by
    have he : wordFactor u n (v r + f + 1) = wordFactor u n (w q + f + 1) := by
      apply block_eq.mpr
      intro i hi
      simpa only [show v r + f + 1 + i = v r + 1 + (f + i) by omega,
        show w q + f + 1 + i = w q + 1 + (f + i) by omega] using char (f + i) (by omega)
    unfold PrefixVisit
    rw [he]
  have offsets (k : ℕ) (hk : k ≤ K) : v (r + k) - v r = w (q + k) - w q := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := ih (by omega)
      have hv := prefixVisits_next (hu := hu) (hex := hex) (S := S) (r + k)
      have hw := prefixVisits_next (hu := hu) (hex := hex) (S := T) (q + k)
      change v (r + k) < v (r + k + 1) ∧ PrefixVisit u x n (v (r + k + 1)) ∧
        (∀ t, v (r + k) < t → t < v (r + k + 1) → ¬ PrefixVisit u x n t) at hv
      change w (q + k) < w (q + k + 1) ∧ PrefixVisit u x n (w (q + k + 1)) ∧
        (∀ t, w (q + k) < t → t < w (q + k + 1) → ¬ PrefixVisit u x n t) at hw
      have hv₀ : v r ≤ v (r + k) := vm.monotone (by omega)
      have hw₀ : w q ≤ w (q + k) := wm.monotone (by omega)
      have hvD : v (r + k + 1) ≤ v r + D :=
        (vm.monotone (show r + k + 1 ≤ r + K by omega)).trans
          (prefixVisits_le_distance r K)
      have hwD : w (q + k + 1) ≤ w q + D :=
        (wm.monotone (show q + k + 1 ≤ q + K by omega)).trans
          (prefixVisits_le_distance q K)
      have hpw := (transport (v (r + k + 1) - v r) (by omega)).mp (by
        rw [show v r + (v (r + k + 1) - v r) = v (r + k + 1) by omega]
        exact hv.2.1)
      have hpv := (transport (w (q + k + 1) - w q) (by omega)).mpr (by
        rw [show w q + (w (q + k + 1) - w q) = w (q + k + 1) by omega]
        exact hw.2.1)
      have hle₁ : w (q + k + 1) ≤ w q + (v (r + k + 1) - v r) := by
        by_contra! h
        exact hw.2.2 _ (by omega) h hpw
      have hle₂ : v (r + k + 1) ≤ v r + (w (q + k + 1) - w q) := by
        by_contra! h
        exact hv.2.2 _ (by omega) h hpv
      simpa only [← Nat.add_assoc] using
        (show v (r + k + 1) - v r = w (q + k + 1) - w q by omega)
  intro k hk
  have hoff := offsets k hk
  refine ⟨hoff, fun hk₀ => ?_⟩
  let f := v (r + k) - v r
  have hv := vm (show r < r + k by omega)
  have hw := wm (show q < q + k by omega)
  have hf₀ : 0 < f := by dsimp [f]; omega
  have hbound : v (r + k) ≤ v r + D :=
    (vm.monotone (show r + k ≤ r + K by omega)).trans (prefixVisits_le_distance r K)
  have hf : f ≤ D := by dsimp [f]; omega
  have hfv : v r + f = v (r + k) := by dsimp [f]; omega
  have hfw : w q + f = w (q + k) := by dsimp [f]; omega
  apply Prod.ext
  · change u (v (r + k)) = u (w (q + k))
    simpa only [show v r + 1 + (f - 1) = v (r + k) by omega,
      show w q + 1 + (f - 1) = w (q + k) by omega] using char (f - 1) (by omega)
  · change u (v (r + k) + 1 + n) = u (w (q + k) + 1 + n)
    simpa only [show v r + 1 + (f + n) = v (r + k) + 1 + n by omega,
      show w q + 1 + (f + n) = w (q + k) + 1 + n by omega] using char (f + n) (by omega)


end D5.S1.Words.ReturnWords.CassaigneFiveFlanks

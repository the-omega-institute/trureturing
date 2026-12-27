/- GID: D5/S3/ConceptDynamics/Sufficiency/OrthantLocality
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/OrthantLocality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local full-orthant descent in any dimension is decided by one hole per neighbour block. -/

/-
admission_basis: escape-witness.
escape_witness: holeRadius_target (private), on the live path of realizable_iff_holeRadius: the
  hole condition at block 0 alone yields one common observer for the closed neighbourhood of every
  block J, through the reflection of the coordinates listed in J. The frozen realizes_iff gives
  only the hole condition block by block.
realizable_iff_holeRadius: proof_shape: content; consumer: holeRadius_iff_localityRadius_le,
  through which OrthantLocalityBounds obtains every radius bound.
holeRadius_iff_localityRadius_le: proof_shape: content (monotonicity and the diameter bound
  make the infimum attained); consumer: OrthantLocalityBounds.
Every private helper lies on the live path of one of these two theorems.
Direct frozen dependencies:
  D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.realizes_iff, HoleCondition, Local,
    target (state statement_id: sha256:f00b7d323674b623c27df08472bc3ac49bffd60c95d045e398ad4941cab2b34b).
  The d = 3 example uses D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.radius_iff and
    radius (state statement_id: sha256:13af085afbf087308f2ae90dd178b427bd85abda2dedd22baf99262b38715a11).
  All other dependencies are pinned Mathlib.
-/

module

public import D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality

/-! The cube `{0, …, 2n-1}^d` is cut into `2^d` orthant blocks of side `n`, labelled by
`J ∈ {0,1}^d`. A state is a bit on every cell; its full-block readout at `J` says that every cell
of block `J` carries `1`, and the coarse map takes on each label the disjunction of the readout
over the closed Hamming neighbourhood. A cell map is `r`-local when its value at `p` depends only
on the state in the Manhattan ball of radius `r` around `p`.

`realizable_iff_holeRadius` reduces the existence of an `r`-local map that intertwines the
readout with the coarse map to the hole condition at the single target block `0`: for one hole
in block `0` and one hole in each neighbour block `e_i`, some cell of block `0` sees all of them
within distance `r`. `holeRadius_iff_localityRadius_le` shows that the least such radius is
attained and that every larger radius works. For `d = 3` these definitions are those of
`WideOctantLocality`. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.OrthantLocality

open D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (HoleCondition Local target
  realizes_iff)

/-- A cell of `{0, …, 2n-1}^d`. -/
abbrev Cell (n d : ℕ) := Fin d → Fin (2 * n)

/-- A block label `J ∈ {0,1}^d`. -/
abbrev Label (d : ℕ) := Fin d → Bool

/-- A state assigns one bit to every cell. -/
abbrev State (n d : ℕ) := Cell n d → Bool

variable {n d : ℕ}

/-- The block of a cell: coordinate `k` of the label is `1` exactly when `q_k ≥ n`. -/
def blockOf (q : Cell n d) : Label d := fun k => decide (n ≤ (q k).val)

/-- The Manhattan distance between two cells. -/
def dist (p q : Cell n d) : ℕ := ∑ k, Nat.dist (p k).val (q k).val

/-- The cells within Manhattan distance `r` of `p`. -/
def sensing (r : ℕ) (p : Cell n d) : Set (Cell n d) := {q | dist p q ≤ r}

/-- The full-block readout: every cell of block `J` carries `1`. -/
def full (x : State n d) (J : Label d) : Prop := ∀ q, blockOf q = J → x q = true

/-- The coarse map: some block in the closed Hamming neighbourhood of `J` is full. -/
def coarse (x : State n d) (J : Label d) : Prop := ∃ I, hammingDist J I ≤ 1 ∧ full x I

/-- `T` intertwines the full-block readout with the coarse map on every state. -/
def Commutes (T : State n d → State n d) : Prop := ∀ x J, full (T x) J ↔ coarse x J

/-- Some `r`-local cell map intertwines the full-block readout with the coarse map. -/
def Realizable (n d r : ℕ) : Prop :=
  ∃ T : State n d → State n d, Local (sensing r) T ∧ Commutes T

/-- The locality radius `r(n,d)`: the least `r` with `Realizable n d r`. -/
noncomputable def localityRadius (n d : ℕ) : ℕ := sInf {r | Realizable n d r}

/-- The unit label `e_i`. -/
def unitLabel (i : Fin d) : Label d := fun k => decide (k = i)

/-- The hole condition at block `0`: for every hole `h₀` of block `0` and holes `h i` of the
neighbour blocks `e_i`, some cell of block `0` lies within distance `r` of all of them. -/
def HoleRadius (n d r : ℕ) : Prop :=
  ∀ (h₀ : Cell n d) (h : Fin d → Cell n d), (∀ k, (h₀ k).val < n) →
    (∀ i, blockOf (h i) = unitLabel i) →
    ∃ p : Cell n d, (∀ k, (p k).val < n) ∧ dist p h₀ ≤ r ∧ ∀ i, dist p (h i) ≤ r

private theorem blockOf_eq_false_iff (q : Cell n d) :
    blockOf q = (fun _ => false) ↔ ∀ k, (q k).val < n := by
  constructor
  · intro h k
    have := congrFun h k
    simp only [blockOf, decide_eq_false_iff_not, not_le] at this
    exact this
  · intro h
    funext k
    simp only [blockOf, decide_eq_false_iff_not, not_le]
    exact h k

/-- Reflect the coordinates listed in `J`: `q_k ↦ 2n-1-q_k`. -/
private def refl (J : Label d) (q : Cell n d) : Cell n d :=
  fun k => if J k then ⟨2 * n - 1 - (q k).val, by have := (q k).isLt; omega⟩ else q k

private theorem refl_refl (J : Label d) (q : Cell n d) : refl J (refl J q) = q := by
  funext k
  apply Fin.ext
  have := (q k).isLt
  by_cases h : J k = true
  · simp [refl, h]; omega
  · simp [refl, h]

private theorem dist_refl (J : Label d) (p q : Cell n d) :
    dist (refl J p) (refl J q) = dist p q := by
  unfold dist
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (p k).isLt
  have := (q k).isLt
  unfold refl
  cases J k
  · simp
  · simp [Nat.dist]; omega

private theorem blockOf_refl (J : Label d) (q : Cell n d) (k : Fin d) :
    blockOf (refl J q) k = Bool.xor (J k) (blockOf q k) := by
  have := (q k).isLt
  unfold blockOf refl
  cases J k
  · simp
  · by_cases h : n ≤ (q k).val
    · simp [h]; omega
    · simp [h]; omega

/-- Change the coordinate `i` of a label. -/
private def flipAt (J : Label d) (i : Fin d) : Label d := fun k => if k = i then !J k else J k

private theorem hamming_le_one {J I : Label d} (h : hammingDist J I ≤ 1) :
    I = J ∨ ∃ i, I = flipAt J i := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact Or.inl (hammingDist_eq_zero.mp h0).symm
  · right
    unfold hammingDist at h1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    refine ⟨i, funext fun k => ?_⟩
    have hk : k ∈ ({i} : Finset (Fin d)) ↔ J k ≠ I k := by
      rw [← hi]; simp
    unfold flipAt
    by_cases hki : k = i
    · subst hki
      have hne : J k ≠ I k := hk.mp (by simp)
      simp only [↓reduceIte]
      cases hJ : J k <;> cases hI : I k <;> simp_all
    · have hne : ¬ J k ≠ I k := fun h => hki (by simpa using hk.mpr h)
      simp only [hki, ↓reduceIte]
      exact (not_not.mp hne).symm

private theorem hamming_flipAt (J : Label d) (i : Fin d) : hammingDist J (flipAt J i) ≤ 1 := by
  unfold hammingDist
  calc _ ≤ ({i} : Finset (Fin d)).card := Finset.card_le_card (fun k hk => by
        simp only [flipAt] at hk
        simp only [Finset.mem_singleton]
        by_contra h
        simp [h] at hk)
    _ = 1 := Finset.card_singleton i

private theorem flipAt_zero (i : Fin d) : flipAt (fun _ => false) i = unitLabel i := by
  funext k; simp [flipAt, unitLabel]

/-- The hole condition at block `0` gives one common observer for any holes of the closed
neighbourhood of any block `J`. -/
private theorem holeRadius_target {r : ℕ} (hR : HoleRadius n d r) (J : Label d)
    (g : Label d → Cell n d) (hg : ∀ I, hammingDist J I ≤ 1 → blockOf (g I) = I) :
    ∃ p, blockOf p = J ∧ ∀ I, hammingDist J I ≤ 1 → dist p (g I) ≤ r := by
  have hJ : blockOf (g J) = J := hg J (by simp)
  obtain ⟨p, hp0, hpd0, hpd⟩ := hR (refl J (g J)) (fun i => refl J (g (flipAt J i)))
    ((blockOf_eq_false_iff _).mp (by funext k; rw [blockOf_refl, hJ]; cases J k <;> rfl))
    (fun i => by
      funext k
      rw [blockOf_refl, hg _ (hamming_flipAt J i)]
      simp only [flipAt, unitLabel]
      by_cases hk : k = i <;> simp [hk])
  refine ⟨refl J p, ?_, fun I hI => ?_⟩
  · funext k; rw [blockOf_refl, (blockOf_eq_false_iff p).mpr hp0]; cases J k <;> rfl
  · rw [← refl_refl J (g I), dist_refl]
    rcases hamming_le_one hI with rfl | ⟨i, rfl⟩
    · exact hpd0
    · exact hpd i

/-- The neighbours of a block. -/
private abbrev Neighbor (J : Label d) := {I : Label d // hammingDist J I ≤ 1}

/-- The cells of a block, as output locations. -/
private abbrev Output (n : ℕ) (J : Label d) := {p : Cell n d // blockOf p = J}

/-- The input block of a neighbour. -/
private def block {J : Label d} (I : Neighbor J) : Set (Cell n d) := {q | blockOf q = I.1}

private theorem target_iff (J : Label d) (x : State n d) :
    target (block (n := n) (J := J)) x ↔ coarse x J := by
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨I.1, I.2, hI⟩
  · rintro ⟨I, hI, hf⟩
    exact ⟨⟨I, hI⟩, hf⟩

/-- An `r`-local intertwining map gives the general hole condition at every block. -/
private theorem holeCondition_of_realizable {r : ℕ} (J : Label d) (T : State n d → State n d)
    (hl : Local (sensing r) T) (hT : Commutes T) :
    HoleCondition (block (n := n) (J := J)) (fun p : Output n J => sensing r p.1) := by
  apply (realizes_iff _ _).mp
  refine ⟨fun x p => T x p.1, fun p x y h => hl p.1 x y h, fun x => ?_⟩
  constructor
  · intro h
    exact (target_iff J x).mpr ((hT x J).mp fun p hp => h ⟨p, hp⟩)
  · intro h p
    exact (hT x J).mpr ((target_iff J x).mp h) p.1 p.2

private theorem holeRadius_of_realizable {r : ℕ} (hT : Realizable n d r) : HoleRadius n d r := by
  classical
  obtain ⟨T, hl, hc⟩ := hT
  intro h₀ hh hb₀ hb
  replace hb₀ := (blockOf_eq_false_iff h₀).mpr hb₀
  have hC := holeCondition_of_realizable (fun _ => false) T hl hc
  let H : Set (Cell n d) := {q | q = h₀ ∨ ∃ i, q = hh i}
  have hcover : ∀ I : Neighbor (d := d) (fun _ => false), ∃ q ∈ block (n := n) I, q ∈ H := by
    rintro ⟨I, hI⟩
    rcases hamming_le_one hI with rfl | ⟨i, rfl⟩
    · exact ⟨h₀, hb₀, Or.inl rfl⟩
    · exact ⟨hh i, by change blockOf (hh i) = flipAt _ i; rw [hb i, flipAt_zero], Or.inr ⟨i, rfl⟩⟩
  obtain ⟨⟨p, hp⟩, hpH⟩ := hC H hcover
  have hne : ∀ i, unitLabel (d := d) i ≠ fun _ => false := fun i he => by
    have := congrFun he i; simp [unitLabel] at this
  refine ⟨p, (blockOf_eq_false_iff p).mp hp, ?_, fun i => ?_⟩
  · obtain ⟨q, hqB, hqH, hqN⟩ := hpH ⟨fun _ => false, by simp⟩
    change blockOf q = _ at hqB
    rcases hqH with rfl | ⟨i, rfl⟩
    · exact hqN
    · exact absurd (hb i ▸ hqB) (hne i)
  · obtain ⟨q, hqB, hqH, hqN⟩ := hpH ⟨unitLabel i, by rw [← flipAt_zero]; exact hamming_flipAt _ i⟩
    change blockOf q = _ at hqB
    rcases hqH with rfl | ⟨j, rfl⟩
    · exact absurd (hb₀ ▸ hqB).symm (hne i)
    · have hij : j = i := by
        have := congrFun (hb j ▸ hqB) j
        simpa [unitLabel] using this
      subst hij
      exact hqN

private theorem realizable_of_holeRadius {r : ℕ} (hR : HoleRadius n d r) : Realizable n d r := by
  classical
  have hC : ∀ J : Label d,
      HoleCondition (block (n := n) (J := J)) (fun p : Output n J => sensing r p.1) := by
    intro J H hH
    choose g hgB hgH using hH
    let g' : Label d → Cell n d := fun I =>
      if hI : hammingDist J I ≤ 1 then g ⟨I, hI⟩ else g ⟨J, by simp⟩
    have hg' : ∀ I (hI : hammingDist J I ≤ 1), g' I = g ⟨I, hI⟩ := fun I hI => by simp [g', hI]
    obtain ⟨p, hpJ, hpd⟩ := holeRadius_target hR J g'
      (fun I hI => by rw [hg' I hI]; exact hgB ⟨I, hI⟩)
    refine ⟨⟨p, hpJ⟩, fun I => ⟨g I, hgB I, hgH I, ?_⟩⟩
    have := hpd I.1 I.2
    rwa [hg' I.1 I.2] at this
  choose F hFl hFr using fun J => (realizes_iff _ _).mpr (hC J)
  let T : State n d → State n d := fun x p => F (blockOf p) x ⟨p, rfl⟩
  refine ⟨T, fun p x y h => hFl (blockOf p) ⟨p, rfl⟩ x y h, fun x J => ?_⟩
  have hfull : full (T x) J ↔ ∀ p : Output n J, F J x p = true := by
    constructor
    · rintro h ⟨p, hp⟩
      subst hp
      exact h p rfl
    · intro h q hq
      subst hq
      exact h ⟨q, rfl⟩
  rw [hfull, hFr J x, target_iff]

/-- **Hole criterion.** An `r`-local cell map intertwining the full-block readout with the coarse
map exists if and only if every hole tuple of the closed neighbourhood of block `0` is seen within
distance `r` from one cell of block `0`. -/
theorem realizable_iff_holeRadius (r : ℕ) : Realizable n d r ↔ HoleRadius n d r :=
  ⟨holeRadius_of_realizable, realizable_of_holeRadius⟩

private theorem holeRadius_mono {r r' : ℕ} (h : r ≤ r') (hR : HoleRadius n d r) :
    HoleRadius n d r' := by
  intro h₀ hh hb₀ hb
  obtain ⟨p, hp, hp0, hpd⟩ := hR h₀ hh hb₀ hb
  exact ⟨p, hp, hp0.trans h, fun i => (hpd i).trans h⟩

private theorem holeRadius_large : HoleRadius n d (d * (2 * n)) := by
  intro h₀ hh hb₀ hb
  have hbound : ∀ q : Cell n d, dist h₀ q ≤ d * (2 * n) := fun q => by
    unfold dist
    calc _ ≤ ∑ _k : Fin d, 2 * n := Finset.sum_le_sum fun k _ => by
            have := (h₀ k).isLt; have := (q k).isLt; simp only [Nat.dist]; omega
      _ = d * (2 * n) := by simp
  exact ⟨h₀, hb₀, hbound h₀, fun i => hbound (hh i)⟩

/-- **The least radius.** The hole condition holds at radius `r` exactly when
`r ≥ localityRadius n d`; in particular the least realizable radius is attained. -/
theorem holeRadius_iff_localityRadius_le (r : ℕ) :
    HoleRadius n d r ↔ localityRadius n d ≤ r := by
  have hne : {r | Realizable n d r}.Nonempty :=
    ⟨d * (2 * n), (realizable_iff_holeRadius _).mpr holeRadius_large⟩
  constructor
  · intro h; exact Nat.sInf_le ((realizable_iff_holeRadius r).mpr h)
  · intro h
    have hmem : Realizable n d (localityRadius n d) := Nat.sInf_mem hne
    exact holeRadius_mono h ((realizable_iff_holeRadius _).mp hmem)

/-- For `d = 3` the least radius is the width-`n` octant radius `2n - 1 + ⌊n/2⌋`. -/
example (n : ℕ) (hn : 0 < n) : localityRadius n 3 = WideOctantLocality.radius n := by
  have hw (r : ℕ) : Realizable n 3 r ↔ WideOctantLocality.radius n ≤ r :=
    WideOctantLocality.radius_iff hn r
  have hl (r : ℕ) : Realizable n 3 r ↔ localityRadius n 3 ≤ r :=
    (realizable_iff_holeRadius r).trans (holeRadius_iff_localityRadius_le r)
  exact le_antisymm ((hl _).mp ((hw _).mpr le_rfl)) ((hw _).mp ((hl _).mpr le_rfl))

end D5.S3.ConceptDynamics.Sufficiency.OrthantLocality

/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport
   mirror-E: none(waiver:literal-colored-flat-face-transport)
   anchors: []
   utility: none
   digest: Actual colored face transport flag monotonicity and persistent-vertex run bound. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Tactic

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPUnsaturatedFlagTransport
set_option autoImplicit false

abbrev Color := Fin 4
abbrev Flags := Color → Bool

/-- On a colored face f, flag h records the original edge at the
intersection of faces f and h. The unused flag f is false. -/
def flagCount (b : Flags) : ℕ :=
  (Finset.univ.filter fun h : Color => b h = true).card

/-- In a switch f → g, incoming wide edge {f,h} and outgoing wide
edge {g,k} are opposite; the marked anchor {f,g} is retained.
The old incoming wide flag is false in an unsaturated run. -/
def validFlagSwitch (f g h k : Color) (b : Flags) : Prop :=
  f ≠ g ∧ f ≠ h ∧ f ≠ k ∧ g ≠ h ∧ g ≠ k ∧ h ≠ k ∧
    b f = false ∧ b h = false

def switchFlags (f g _h k : Color) (b : Flags) : Flags :=
  fun i => if i=f then b g else if i=k then true else false

/-- For a stable one-flag face the unique flagged index is the
persistent vertex color; for a stable two-flag face use the unique
unflagged nonface index. -/
def persistentColor (f : Color) (b : Flags) (v : Color) : Prop :=
  v ≠ f ∧ ((flagCount b=1 ∧ b v=true) ∨ (flagCount b=2 ∧ b v=false))

/-- A run uses the literal colored face permutations of the actual
160-cell carrier. Each switch records flags of the incoming face,
the incoming wide partner h, and its opposite outgoing partner k.
The face color at the next index is the crossed outgoing face. -/
def actualFlagRun (n : ℕ) (cell : ℕ → ℕ) (face h k : ℕ → Color)
    (b : ℕ → Flags) : Prop :=
  (∀ i ≤ n, cell i < 160) ∧
  ∀ i < n, validFlagSwitch (face i) (face (i+1)) (h i) (k i) (b i) ∧
    b (i+1)=switchFlags (face i) (face (i+1)) (h i) (k i) (b i) ∧
    cell (i+1)=CFMPMixedSplice.faceMove (face (i+1)).val (cell i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem finiteSwitchFacts :
    ∀ (f g h k : Color) (b : Flags), validFlagSwitch f g h k b →
      switchFlags f g h k b g=false ∧
      flagCount b ≤ flagCount (switchFlags f g h k b) ∧
      flagCount b < 3 ∧
      0 < flagCount (switchFlags f g h k b) ∧
      (flagCount (switchFlags f g h k b)=flagCount b →
        (flagCount b=1 ∨ flagCount b=2) ∧
        (∃ v, persistentColor f b v) ∧
        ∀ v, persistentColor f b v →
          v ≠ g ∧ persistentColor g (switchFlags f g h k b) v) := by
  unfold validFlagSwitch switchFlags flagCount persistentColor
  decide +kernel

private theorem factsAt {n : ℕ} {cell : ℕ → ℕ} {face h k : ℕ → Color}
    {b : ℕ → Flags} (H : actualFlagRun n cell face h k b)
    {i : ℕ} (hi : i < n) :
    b (i+1) (face (i+1))=false ∧
    flagCount (b i) ≤ flagCount (b (i+1)) ∧
    flagCount (b i) < 3 ∧ 0 < flagCount (b (i+1)) ∧
    (flagCount (b (i+1))=flagCount (b i) →
      (flagCount (b i)=1 ∨ flagCount (b i)=2) ∧
      (∃ v, persistentColor (face i) (b i) v) ∧
      ∀ v, persistentColor (face i) (b i) v →
        v ≠ face (i+1) ∧ persistentColor (face (i+1)) (b (i+1)) v) := by
  have hs := H.2 i hi
  have hh := finiteSwitchFacts (face i) (face (i+1)) (h i) (k i) (b i) hs.1
  rw [←hs.2.1] at hh
  exact hh

private theorem countMono {n : ℕ} {cell : ℕ → ℕ} {face h k : ℕ → Color}
    {b : ℕ → Flags} (H : actualFlagRun n cell face h k b)
    (a z : ℕ) (haz : a ≤ z) (hzn : z ≤ n) :
    flagCount (b a) ≤ flagCount (b z) := by
  induction z generalizing a with
  | zero =>
    have e : a=0 := by omega
    subst a
    exact le_rfl
  | succ z ih =>
    by_cases e : a=z+1
    · subst a
      exact le_rfl
    · have ha : a ≤ z := by omega
      exact (ih a ha (by omega)).trans (factsAt H (show z < n by omega)).2.1

/-- The protected literal truncation-component root at vertex color v. -/
def truncationPaths (v : Color) : Array (ℕ × List ℕ) :=
  if v.val=0 then CFMPMixedSplice.path0 else
  if v.val=1 then CFMPMixedSplice.path1 else
  if v.val=2 then CFMPMixedSplice.path2 else CFMPMixedSplice.path3

def truncationRoot (v : Color) (t : ℕ) : ℕ :=
  ((truncationPaths v)[t]!).1

private theorem checkedBlock (v : Color) (q : Fin 8) :
    CFMPMixedSplice.checkComponents (truncationPaths v) v.val
      (if v.val=0 then [0,40] else [0]) (20*q.val)=true := by
  fin_cases v
  · fin_cases q
    · exact CFMPMixedSplice.paths0part0
    · exact CFMPMixedSplice.paths0part1
    · exact CFMPMixedSplice.paths0part2
    · exact CFMPMixedSplice.paths0part3
    · exact CFMPMixedSplice.paths0part4
    · exact CFMPMixedSplice.paths0part5
    · exact CFMPMixedSplice.paths0part6
    · exact CFMPMixedSplice.paths0part7
  · fin_cases q
    · exact CFMPMixedSplice.paths1part0
    · exact CFMPMixedSplice.paths1part1
    · exact CFMPMixedSplice.paths1part2
    · exact CFMPMixedSplice.paths1part3
    · exact CFMPMixedSplice.paths1part4
    · exact CFMPMixedSplice.paths1part5
    · exact CFMPMixedSplice.paths1part6
    · exact CFMPMixedSplice.paths1part7
  · fin_cases q
    · exact CFMPMixedSplice.paths2part0
    · exact CFMPMixedSplice.paths2part1
    · exact CFMPMixedSplice.paths2part2
    · exact CFMPMixedSplice.paths2part3
    · exact CFMPMixedSplice.paths2part4
    · exact CFMPMixedSplice.paths2part5
    · exact CFMPMixedSplice.paths2part6
    · exact CFMPMixedSplice.paths2part7
  · fin_cases q
    · exact CFMPMixedSplice.paths3part0
    · exact CFMPMixedSplice.paths3part1
    · exact CFMPMixedSplice.paths3part2
    · exact CFMPMixedSplice.paths3part3
    · exact CFMPMixedSplice.paths3part4
    · exact CFMPMixedSplice.paths3part5
    · exact CFMPMixedSplice.paths3part6
    · exact CFMPMixedSplice.paths3part7

private theorem fromCheckedBlock (p : Array (ℕ × List ℕ))
    (skip start i f : ℕ) (roots : List ℕ)
    (hc : CFMPMixedSplice.checkComponents p skip roots start=true)
    (hi : i < 20) (hf : f < 4) (hne : f ≠ skip) :
    (p[CFMPMixedSplice.faceMove f (start+i)]!).1=(p[start+i]!).1 := by
  unfold CFMPMixedSplice.checkComponents at hc
  have hrow := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  cases he : p[start+i]! with
  | mk r path =>
    simp only [he, Bool.and_eq_true_iff] at hrow
    have hlast : ([0,1,2,3].filter (· != skip)).all
        (fun g => (p[CFMPMixedSplice.faceMove g (start+i)]!).1 == r)=true := by
      tauto
    have hmem : f∈([0,1,2,3].filter (· != skip)) := by
      apply List.mem_filter.mpr
      constructor
      · simp only [List.mem_cons, List.mem_singleton]
        omega
      · exact bne_iff_ne.mpr hne
    simpa [he] using (beq_iff_eq.mp (List.all_eq_true.mp hlast f hmem))

private theorem rootStep (v f : Color) (t : ℕ) (ht : t < 160) (hne : f ≠ v) :
    truncationRoot v (CFMPMixedSplice.faceMove f.val t)=truncationRoot v t := by
  let q : Fin 8 := ⟨t/20, by omega⟩
  have hh := checkedBlock v q
  have h := fromCheckedBlock (truncationPaths v) v.val (20*q.val)
    (t%20) f.val (if v.val=0 then [0,40] else [0])
    hh (by omega) f.isLt (fun he=>hne (Fin.ext he))
  have he : 20*q.val+t%20=t := by
    dsimp [q]
    omega
  rw [he] at h
  exact h

/-- On a nonempty count-stable block of the actual colored run, one
vertex color persists in every selected face and is never crossed.
This is the exact finite flag mechanism behind the persistent
truncation-support obstruction. -/
theorem actual_flag_stable_block {n : ℕ} {cell : ℕ → ℕ}
    {face h k : ℕ → Color} {b : ℕ → Flags}
    (H : actualFlagRun n cell face h k b)
    (a z : ℕ) (haz : a < z) (hzn : z ≤ n)
    (hc : flagCount (b a)=flagCount (b z)) :
    ∃ v, persistentColor (face a) (b a) v ∧
      (∀ i : ℕ, a ≤ i → i < z → face (i+1) ≠ v) ∧
      (∀ i : ℕ, a ≤ i → i ≤ z → truncationRoot v (cell i)=truncationRoot v (cell a)) := by
  have hconst (i : ℕ) (ha : a ≤ i) (hi : i ≤ z) :
      flagCount (b i)=flagCount (b a) := by
    apply le_antisymm
    · exact (countMono H i z hi hzn).trans (le_of_eq hc.symm)
    · exact countMono H a i ha (hi.trans hzn)
  have hstep (i : ℕ) (ha : a ≤ i) (hi : i < z) :
      flagCount (b (i+1))=flagCount (b i) :=
    (hconst (i+1) (by omega) (by omega)).trans (hconst i ha hi.le).symm
  have hfirst := (factsAt H (show a < n by omega)).2.2.2.2
    (hstep a le_rfl haz)
  obtain ⟨v,hv⟩ := hfirst.2.1
  have carry : ∀ j : ℕ, a+j ≤ z → persistentColor (face (a+j)) (b (a+j)) v := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hv
    | succ j ih =>
      intro hj
      have hi : a+j < z := by omega
      have hs := (factsAt H (show a+j < n by omega)).2.2.2.2
        (hstep (a+j) (by omega) hi)
      have hp := hs.2.2 v (ih (by omega))
      simpa [Nat.add_assoc] using hp.2
  have avoid : ∀ i : ℕ, a ≤ i → i < z → face (i+1) ≠ v := by
    intro i ha hi
    have hp := carry (i-a) (by omega)
    have he : a+(i-a)=i := by omega
    rw [he] at hp
    have hs := (factsAt H (show i < n by omega)).2.2.2.2 (hstep i ha hi)
    exact (hs.2.2 v hp).1.symm
  have rootCarry : ∀ j : ℕ, a+j ≤ z →
      truncationRoot v (cell (a+j))=truncationRoot v (cell a) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hi : a+j < z := by omega
      have hcell := H.2 (a+j) (by omega)
      have hroot : truncationRoot v (cell (a+j+1))=truncationRoot v (cell (a+j)) := by
        rw [hcell.2.2]
        exact rootStep v (face (a+j+1)) (cell (a+j))
          (H.1 (a+j) (by omega)) (avoid (a+j) (by omega) hi)
      simpa [Nat.add_assoc] using hroot.trans (ih (by omega))
  refine ⟨v,hv,avoid,?_⟩
  intro i ha hi
  have h := rootCarry (i-a) (by omega)
  rw [show a+(i-a)=i by omega] at h
  exact h

/-- If every color-avoiding block of an actual unsaturated colored run
has at most B switches, the entire run has at most 2B+3 switches.
The geometric bound for a persistent-support block is a separate
hypothesis here, not a native assertion about developed geometry. -/
theorem actual_flag_run_length_bound {n B : ℕ} {cell : ℕ → ℕ}
    {face h k : ℕ → Color} {b : ℕ → Flags}
    (H : actualFlagRun n cell face h k b)
    (hB : ∀ a z : ℕ, a < z → z ≤ n →
      (∃ v, ∀ i : ℕ, a ≤ i → i < z → face (i+1) ≠ v) → z-a ≤ B) :
    n ≤ 2*B+3 := by
  have inc (a z : ℕ) (haz : a < z) (hzn : z ≤ n) (hgap : B < z-a) :
      flagCount (b a) < flagCount (b z) := by
    have hm := countMono H a z haz.le hzn
    by_contra! hn
    have he := le_antisymm hm hn
    obtain ⟨v,_,hv,_⟩ := actual_flag_stable_block H a z haz hzn he
    exact (not_lt_of_ge (hB a z haz hzn ⟨v,hv⟩)) hgap
  by_contra! hn
  have h1 : 0 < flagCount (b 1) :=
    (factsAt H (show 0 < n by omega)).2.2.2.1
  have h2 := inc 1 (B+2) (by omega) (by omega) (by omega)
  have h3 := inc (B+2) (2*B+3) (by omega) (by omega) (by omega)
  have hlt := (factsAt H (show 2*B+3 < n by omega)).2.2.1
  omega

#print axioms actual_flag_stable_block
#print axioms actual_flag_run_length_bound
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPUnsaturatedFlagTransport

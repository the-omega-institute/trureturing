/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/ColorProfiles
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/ColorProfiles
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Pure subadditivity profiles -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TriplePositivity
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory
import Mathlib.Logic.Equiv.Fin.Basic

/-! Pure subadditivity profiles -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- Disjoint color blocks, with the third new color last. -/
def colorJoin {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Finset (Fin (m + n)) := A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd m)

@[simp] theorem mem_colorJoin_left {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) (p : Fin m) : Fin.castAdd n p ∈ colorJoin A B ↔ p ∈ A := by
  simp only [colorJoin, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q,hq,he⟩ | ⟨q,_,he⟩)
    · have : q = p := Fin.ext (congrArg (fun z : Fin (m + n) => z.val) he); simpa [this] using hq
    · have := congrArg Fin.val he; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  · intro h; exact Or.inl ⟨p,h,rfl⟩

@[simp] theorem mem_colorJoin_right {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) (p : Fin n) : Fin.natAdd m p ∈ colorJoin A B ↔ p ∈ B := by
  simp only [colorJoin, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q,_,he⟩ | ⟨q,hq,he⟩)
    · have := congrArg Fin.val he; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    · have : q = p := Fin.ext (by have hv := congrArg (fun z : Fin (m + n) => z.val) he; simpa using hv)
      simpa [this] using hq
  · intro h; exact Or.inr ⟨p,h,rfl⟩

theorem colorJoin_ext {m n : ℕ} {X Y : Finset (Fin (m + n))}
    (hl : ∀ p, Fin.castAdd n p ∈ X ↔ Fin.castAdd n p ∈ Y)
    (hr : ∀ p, Fin.natAdd m p ∈ X ↔ Fin.natAdd m p ∈ Y) : X = Y := by
  ext p
  exact Fin.addCases hl hr p

@[simp] theorem colorJoin_compl {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    colorJoin Aᶜ Bᶜ = (colorJoin A B)ᶜ := by
  apply colorJoin_ext <;> intro p <;> simp

@[simp] theorem colorJoin_union {m n : ℕ} (A C : Finset (Fin m)) (B D : Finset (Fin n)) :
    colorJoin (A ∪ C) (B ∪ D) = colorJoin A B ∪ colorJoin C D := by
  apply colorJoin_ext <;> intro p <;> simp

@[simp] theorem colorJoin_empty (m n : ℕ) : colorJoin (∅ : Finset (Fin m)) (∅ : Finset (Fin n)) = ∅ := by simp [colorJoin]

@[simp] theorem colorJoin_univ (m n : ℕ) : colorJoin (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin n)) = Finset.univ := by
  apply colorJoin_ext <;> intro p <;> simp

theorem colorJoin_surjective {m n : ℕ} (X : Finset (Fin (m + n))) :
    ∃ A B, colorJoin A B = X := by
  refine ⟨Finset.univ.filter (fun p => Fin.castAdd n p ∈ X),
    Finset.univ.filter (fun p => Fin.natAdd m p ∈ X), ?_⟩
  apply colorJoin_ext <;> intro p <;> simp

@[simp] theorem colorJoin_disjoint {m n : ℕ} (A C : Finset (Fin m)) (B D : Finset (Fin n)) :
    Disjoint (colorJoin A B) (colorJoin C D) ↔ Disjoint A C ∧ Disjoint B D := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h; exact ⟨fun p hp hq => h (a := Fin.castAdd n p) (by simpa using hp) (by simpa using hq),
      fun p hp hq => h (a := Fin.natAdd m p) (by simpa using hp) (by simpa using hq)⟩
  · rintro ⟨hl,hr⟩ p
    exact Fin.addCases (fun q => by simpa using hl (a := q))
      (fun q => by simpa using hr (a := q)) p

theorem castAdd_one {m : ℕ} (p : Fin m) : Fin.castAdd 1 p = p.castSucc := rfl
theorem natAdd_one_zero (m : ℕ) : Fin.natAdd m (0 : Fin 1) = Fin.last m := rfl

/-- Split off the distinguished old color. -/
def oldCoalition (N : ℕ) (A : Finset (Fin N)) (b : Bool) : Finset (Fin (N + 1)) :=
  colorJoin A (if b then Finset.univ else ∅)

def newCoalition (N : ℕ) (A : Finset (Fin N)) (B : Finset (Fin 3)) : Finset (Fin (N + 3)) := colorJoin A B

@[simp] theorem mem_old_left (N : ℕ) (A : Finset (Fin N)) (b : Bool) (p : Fin N) :
    p.castSucc ∈ oldCoalition N A b ↔ p ∈ A := mem_colorJoin_left A _ p

@[simp] theorem mem_old_last (N : ℕ) (A : Finset (Fin N)) (b : Bool) :
    Fin.last N ∈ oldCoalition N A b ↔ b = true := by
  change (Fin.natAdd N (0 : Fin 1) ∈ colorJoin A (if b then Finset.univ else ∅)) ↔ _
  rw [mem_colorJoin_right]
  cases b <;> simp

@[simp] theorem oldCoalition_empty (N : ℕ) : oldCoalition N ∅ false = ∅ := colorJoin_empty N 1
@[simp] theorem oldCoalition_full (N : ℕ) : oldCoalition N Finset.univ true = Finset.univ := colorJoin_univ N 1
@[simp] theorem oldCoalition_single (N : ℕ) : oldCoalition N ∅ true = {Fin.last N} := by
  ext p
  refine Fin.lastCases ?_ (fun q => ?_) p
  · simp
  · simp [Fin.castSucc_ne_last]

@[simp] theorem oldCoalition_compl (N : ℕ) (A : Finset (Fin N)) (b : Bool) :
    oldCoalition N Aᶜ (!b) = (oldCoalition N A b)ᶜ := by
  ext p
  refine Fin.lastCases ?_ (fun q => ?_) p
  · cases b <;> simp
  · simp

@[simp] theorem oldCoalition_union (N : ℕ) (A C : Finset (Fin N)) (b d : Bool) :
    oldCoalition N (A ∪ C) (b || d) = oldCoalition N A b ∪ oldCoalition N C d := by
  cases b <;> cases d <;> simp [oldCoalition, ← colorJoin_union]

@[simp] theorem oldCoalition_disjoint (N : ℕ) (A C : Finset (Fin N)) (b d : Bool) :
    Disjoint (oldCoalition N A b) (oldCoalition N C d) ↔ Disjoint A C ∧ (b && d) = false := by
  cases b <;> cases d <;> simp [oldCoalition]

abbrev oldPart {N : ℕ} (X : Finset (Fin (N + 1))) : Finset (Fin N) :=
  Finset.univ.filter (fun p => p.castSucc ∈ X)

theorem oldCoalition_reconstruct {N : ℕ} (X : Finset (Fin (N + 1))) :
    oldCoalition N (oldPart X) (decide (Fin.last N ∈ X)) = X := by
  ext p
  refine Fin.lastCases ?_ (fun q => ?_) p
  · simp
  · simp [oldPart]

theorem oldCoalition_surjective {N : ℕ} (X : Finset (Fin (N + 1))) : ∃ A b, oldCoalition N A b = X :=
  ⟨_,_,oldCoalition_reconstruct X⟩

end

def coarseProfile {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) : CoarseProfile (Fin N) := fun A b => S (oldCoalition N A b)
def splitProfile {N : ℕ} (S : Finset (Fin (N + 3)) → ℝ) : TripleProfile (Fin N) := fun A B => S (newCoalition N A B)
def uncoarseProfile {N : ℕ} (r : CoarseProfile (Fin N)) (X : Finset (Fin (N + 1))) : ℝ := r (oldPart X) (decide (Fin.last N ∈ X))

@[simp] theorem coarseProfile_uncoarse {N : ℕ} (r : CoarseProfile (Fin N)) : coarseProfile (uncoarseProfile r) = r := by
  funext A b
  have hA : oldPart (oldCoalition N A b) = A := by ext p; simp [oldPart]
  have hb : decide (Fin.last N ∈ oldCoalition N A b) = b := by cases b <;> simp
  simp only [coarseProfile, uncoarseProfile, hA, hb]

@[simp] theorem uncoarseProfile_coarse {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) : uncoarseProfile (coarseProfile S) = S := by
  funext X; exact congrArg S (oldCoalition_reconstruct X)

/-- The full pure subadditivity cone, in the original graph coordinates. -/
public structure FullSAC {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ S X
  empty : S ∅ = 0
  pure : ∀ X, S Xᶜ = S X
  subadd : ∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y

public theorem entropy_fullSAC {N : ℕ} (G : GraphModel N) : FullSAC (entropy G) :=
  ⟨entropy_nonneg, entropy_empty, entropy_compl, fun X Y _ => entropy_subadd X Y⟩

theorem coarseProfile_sac {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ} (h : FullSAC S) : CoarseSAC (coarseProfile S) where
  nonneg A b := h.nonneg _
  empty := by simpa [coarseProfile] using h.empty
  pure A b := by simpa [coarseProfile] using h.pure (oldCoalition N A b)
  subadd A B b c hd hc := by
    have := h.subadd (oldCoalition N A b) (oldCoalition N B c) (by simp [hd,hc])
    simpa [coarseProfile] using this

theorem coarseSAC_iff {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) : CoarseSAC (coarseProfile S) ↔ FullSAC S := by
  refine ⟨?_, coarseProfile_sac⟩
  intro h
  constructor
  · intro X; obtain ⟨A,b,rfl⟩ := oldCoalition_surjective X; exact h.nonneg A b
  · simpa [coarseProfile] using h.empty
  · intro X; obtain ⟨A,b,rfl⟩ := oldCoalition_surjective X; simpa [coarseProfile] using h.pure A b
  · intro X Y hd
    obtain ⟨A,b,rfl⟩ := oldCoalition_surjective X
    obtain ⟨B,c,rfl⟩ := oldCoalition_surjective Y
    have hh := (oldCoalition_disjoint N A B b c).mp hd
    simpa [coarseProfile] using h.subadd A B b c hh.1 hh.2

theorem uncoarseProfile_sac {N : ℕ} {r : CoarseProfile (Fin N)} (h : CoarseSAC r) : FullSAC (uncoarseProfile r) :=
  (coarseSAC_iff _).mp (by simpa using h)

theorem splitProfile_sac {N : ℕ} {S : Finset (Fin (N + 3)) → ℝ} (h : FullSAC S) : TripleSAC (splitProfile S) where
  nonneg A B := h.nonneg _
  empty := by simpa [splitProfile,newCoalition] using h.empty
  pure A B := by simpa [splitProfile,newCoalition] using h.pure (newCoalition N A B)
  subadd A B C D hd he := by
    have := h.subadd (newCoalition N A C) (newCoalition N B D) (by simpa [newCoalition] using And.intro hd he)
    simpa [splitProfile,newCoalition] using this

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

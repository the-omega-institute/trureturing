/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveLayout
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Layout for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveGadgets
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveOccurrence
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum

set_option autoImplicit false

namespace Foucaud45946.Positive

/-- Mode 0 is an occurrence copy, mode 1 an A port, and mode 2 a B port. -/
abbrev RowTag := (Fin 3 × Fin 3) ⊕ (Fin 6 ⊕ (Fin 3 × Fin 9))

abbrev StaticTag := (Fin 1 ⊕ Fin 3) ⊕ (Fin 5 ⊕ (Fin 3 × Fin 10))

abbrev Row (m : ℕ) := Fin m × RowTag

/-- Right equality columns are separated from the columns local to a block. -/
abbrev Column (m : ℕ) := Slot m ⊕ (Fin m × StaticTag)

def port (mode position : Fin 3) : RowTag := .inl (mode, position)
def core (j : Fin 6) : RowTag := .inr (.inl j)
def legInternal (position : Fin 3) (j : Fin 9) : RowTag := .inr (.inr (position, j))

def original : StaticTag := .inl (.inl 0)
def leftEq (s : Fin 3) : StaticTag := .inl (.inr s)
def double (j : Fin 5) : StaticTag := .inr (.inl j)
def leg (s : Fin 3) (j : Fin 10) : StaticTag := .inr (.inr (s, j))

/-- Include the three external leg variables in the local numbering. -/
def legVariable (s : Fin 3) (j : Fin 12) : RowTag :=
  if h : j.val < 9 then legInternal s ⟨j.val, h⟩
  else if j = 9 then port 1 s
  else if j = 10 then port 2 s
  else core ⟨s.val, by omega⟩

def staticTable : StaticTag → Fin 3 → RowTag
  | .inl (.inl _), k => port 0 k
  | .inl (.inr s), k => port k s
  | .inr (.inl j), k => core (doubleTable j k)
  | .inr (.inr (s, j)), k => legVariable s (legTable j k)

def staticNeighbors (r : RowTag) : Finset StaticTag :=
  Finset.univ.filter (fun c => ∃ k : Fin 3, staticTable c k = r)

@[simp] theorem mem_staticNeighbors (r : RowTag) (c : StaticTag) :
    c ∈ staticNeighbors r ↔ ∃ k : Fin 3, staticTable c k = r := by
  simp [staticNeighbors]

def rightCount : RowTag → ℕ
  | .inl _ => 1
  | .inr _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem staticTable_injective (c : StaticTag) : Function.Injective (staticTable c) := by
  revert c
  change ∀ (c : StaticTag) (i j : Fin 3), staticTable c i = staticTable c j → i = j
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem staticNeighbors_card (r : RowTag) : (staticNeighbors r).card + rightCount r = 3 := by
  revert r
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem staticNeighbors_nonempty (r : RowTag) : (staticNeighbors r).Nonempty := by
  revert r
  decide +kernel

def rowTagNumber : RowTag ≃ Fin 42 :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr (Equiv.refl (Fin 6)) finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

def staticTagNumber : StaticTag ≃ Fin 39 :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

private def staticCode (r : RowTag) : List Bool :=
  List.ofFn (fun c : Fin 39 => decide (staticTagNumber.symm c ∈ staticNeighbors r))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
set_option maxSynthPendingDepth 32 in
private theorem staticCode_injective :
    ∀ i j : Fin 42,
      (staticCode (rowTagNumber.symm i) == staticCode (rowTagNumber.symm j)) = true → i = j := by
  decide +kernel

/-- The fixed columns distinguish all 42 rows of one block. -/
theorem staticNeighbors_injective : Function.Injective staticNeighbors := by
  intro r t h
  apply rowTagNumber.injective
  apply staticCode_injective
  simp [staticCode, h]

def rightPerm {m : ℕ} (step : Equiv.Perm (Slot m)) (mode : Fin 3) :
    Equiv.Perm (Slot m) :=
  if mode = 0 then step else Equiv.refl _

/-- Each column lists its three row addresses. Only the mode-zero right port is rewired. -/
def rowAt {m : ℕ} (step : Equiv.Perm (Slot m)) : Column m → Fin 3 → Row m
  | .inl s, k =>
    let next := rightPerm step k s
    (next.1, port k next.2)
  | .inr (b, c), k => (b, staticTable c k)

theorem rowAt_injective {m : ℕ} (step : Equiv.Perm (Slot m)) (c : Column m) :
    Function.Injective (rowAt step c) := by
  intro i j h
  rcases c with s | ⟨b, c⟩
  · have htag := congrArg Prod.snd h
    change port i (rightPerm step i s).2 = port j (rightPerm step j s).2 at htag
    exact congrArg Prod.fst (Sum.inl.inj htag)
  · exact staticTable_injective c (congrArg Prod.snd h)

def touch {m : ℕ} (step : Equiv.Perm (Slot m)) (r : Row m) (c : Column m) : Prop :=
  ∃ i : Fin 3, rowAt step c i = r

instance {m : ℕ} (step : Equiv.Perm (Slot m)) (r : Row m) (c : Column m) :
    Decidable (touch step r c) := by unfold touch; infer_instance

def rowNeighbors {m : ℕ} (step : Equiv.Perm (Slot m)) (r : Row m) : Finset (Column m) :=
  Finset.univ.filter (touch step r)

@[simp] theorem mem_rowNeighbors {m : ℕ} (step : Equiv.Perm (Slot m))
    (r : Row m) (c : Column m) : c ∈ rowNeighbors step r ↔ touch step r c := by
  simp [rowNeighbors]

@[simp] theorem touch_static {m : ℕ} (step : Equiv.Perm (Slot m))
    (b d : Fin m) (r : RowTag) (c : StaticTag) :
    touch step (b, r) (.inr (d, c)) ↔ d = b ∧ c ∈ staticNeighbors r := by
  simp [touch, rowAt, mem_staticNeighbors, Prod.mk.injEq, exists_and_left]

@[simp] theorem touch_right_port {m : ℕ} (step : Equiv.Perm (Slot m))
    (b : Fin m) (k s : Fin 3) (j : Slot m) :
    touch step (b, port k s) (.inl j) ↔ j = (rightPerm step k).symm (b, s) := by
  constructor
  · rintro ⟨i, h⟩
    have ht := Sum.inl.inj (congrArg Prod.snd h)
    have hi : i = k := congrArg Prod.fst ht
    subst i
    have hfirst : (rightPerm step k j).1 = b := congrArg Prod.fst h
    have hsecond : (rightPerm step k j).2 = s := congrArg Prod.snd ht
    have hj : rightPerm step k j = (b, s) := Prod.ext hfirst hsecond
    exact (Equiv.eq_symm_apply _).2 hj
  · intro h
    refine ⟨k, ?_⟩
    simp [rowAt, h]

@[simp] theorem touch_right_internal {m : ℕ} (step : Equiv.Perm (Slot m))
    (b : Fin m) (r : Fin 6 ⊕ (Fin 3 × Fin 9)) (j : Slot m) :
    ¬touch step (b, .inr r) (.inl j) := by
  rintro ⟨i, h⟩
  have hj := congrArg Prod.snd h
  cases hj

private def staticEmbedding {m : ℕ} (b : Fin m) : StaticTag ↪ Fin m × StaticTag :=
  ⟨fun c => (b, c), fun _ _ h => congrArg Prod.snd h⟩

private def rightNeighbors {m : ℕ} (step : Equiv.Perm (Slot m))
    (b : Fin m) : RowTag → Finset (Slot m)
  | .inl (k,s) => {(rightPerm step k).symm (b,s)}
  | .inr _ => ∅

private theorem rowNeighbors_split {m : ℕ} (step : Equiv.Perm (Slot m))
    (b : Fin m) (r : RowTag) :
    rowNeighbors step (b,r) =
      (rightNeighbors step b r).disjSum ((staticNeighbors r).map (staticEmbedding b)) := by
  ext c
  rcases c with j | ⟨d, c⟩
  · rcases r with ⟨k,s⟩ | r
    · rw [mem_rowNeighbors]
      change touch step (b,port k s) (.inl j) ↔
        Sum.inl j ∈ (rightNeighbors step b (port k s)).disjSum _
      rw [touch_right_port, Finset.inl_mem_disjSum]
      exact Finset.mem_singleton.symm
    · simp [rightNeighbors]
  · simp only [mem_rowNeighbors, touch_static, Finset.inr_mem_disjSum, Finset.mem_map]
    constructor
    · rintro ⟨rfl, hm⟩
      exact ⟨c, hm, rfl⟩
    · rintro ⟨c', hc', he⟩
      have h₁ : b = d := congrArg Prod.fst he
      have h₂ : c' = c := congrArg Prod.snd he
      exact ⟨h₁.symm, h₂ ▸ hc'⟩

theorem rowNeighbors_card {m : ℕ} (step : Equiv.Perm (Slot m)) (r : Row m) :
    (rowNeighbors step r).card = 3 := by
  obtain ⟨b,r⟩ := r
  rw [rowNeighbors_split, Finset.card_disjSum, Finset.card_map]
  have h : (rightNeighbors step b r).card = rightCount r := by
    rcases r with ⟨k,s⟩ | r <;> simp [rightNeighbors, rightCount]
  rw [h, Nat.add_comm]
  exact staticNeighbors_card r

theorem rows_separated {m : ℕ} (step : Equiv.Perm (Slot m)) {r s : Row m} (hne : r ≠ s) :
    ∃ c : Column m, ¬(touch step r c ↔ touch step s c) := by
  classical
  by_contra! h
  obtain ⟨b,r⟩ := r
  obtain ⟨d,s⟩ := s
  obtain ⟨c,hc⟩ := staticNeighbors_nonempty r
  have hr : touch step (b,r) (.inr (b,c)) := (touch_static step b b r c).2 ⟨rfl,hc⟩
  have he : b = d := ((touch_static step d b s c).1 ((h _).1 hr)).1
  subst d
  have hs : staticNeighbors r = staticNeighbors s := by
    ext c'
    simpa only [touch_static, true_and] using h (.inr (b,c'))
  exact hne (congrArg (Prod.mk b) (staticNeighbors_injective hs))

end Foucaud45946.Positive

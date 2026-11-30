/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ChosenSquareOrbitCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The low free-coordinate action bounds the chosen parity in three fully pure layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth

/-! Capacities of the chosen parity on the two-axis free squares in three pure layouts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenSquareOrbitCapacity

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip IsBalanced IsSwitching switchingVector)
open Q9IsotropicHuang (flipSign parity)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (maskWord lift chosenSupport mem_chosenSupport_iff bankVector)
open private fromSignedReal bankVector_sign bankRow_dvd_three from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private cubeParity cubeParity_ne_of_adj from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

abbrev Mask := Fin 16
abbrev Slice := Mask → ZMod 3

def maskParity (p : Mask) : Bool := cubeParity (maskWord p)

def maskFlip (p : Mask) (i : Fin 4) : Mask :=
  ⟨(p.val ^^^ (2 ^ i.val)) % 16, Nat.mod_lt _ (by decide)⟩

theorem maskWord_flip (p : Mask) (i : Fin 4) :
    maskWord (maskFlip p i) = flip (maskWord p) i := by
  have h : ∀ (q : Mask) (j k : Fin 4),
      maskWord (maskFlip q j) k = flip (maskWord q) j k := by decide
  exact funext (h p i)

/-- Coefficients are Lean's actual Huang coefficients, with a factor of -1 for each
false bit strictly before the flipped axis. -/
def row (v : Slice) (p : Mask) : ZMod 3 :=
  ∑ i : Fin 4, (flipSign i (maskWord p) : ZMod 3) * v (maskFlip p i)

private def masks : List Mask := List.finRange 16
private def axes : List (Fin 4) := List.finRange 4

private theorem mem_masks (p : Mask) : p ∈ masks := by simp [masks]
private theorem mem_axes (i : Fin 4) : i ∈ axes := by simp [axes]

/-- The three red layouts. Blue is the complement because all masks are pure. -/
inductive Layout where
  | first | second | third
  deriving DecidableEq

def Layout.red : Layout → List Mask
  | .first => [1, 2, 4, 9, 10, 12]
  | .second => [1, 2, 3, 5, 10, 12, 13, 14]
  | .third => [1, 2, 4, 7, 9, 10, 12, 15]

def Layout.blue (L : Layout) : List Mask := masks.filter (fun p => !L.red.contains p)

def Layout.crossCap : Layout → ℕ
  | .first | .second => 4
  | .third => 3

def Layout.pairCap (L : Layout) : ℕ := 2 * L.crossCap

private def sources (colour : List Mask) (b : Bool) : List Mask :=
  colour.filter (fun p => decide (maskParity p = b))

private def receivers (colour : List Mask) (b : Bool) : List Mask :=
  masks.filter (fun p => !colour.contains p && decide (maskParity p ≠ b))

/-- A slice is supported on its own colour and parity and satisfies the exterior rows
on the opposite parity. -/
structure Admissible (colour : List Mask) (b : Bool) (v : Slice) : Prop where
  zero_off : ∀ p, p ∉ colour ∨ maskParity p ≠ b → v p = 0
  exterior : ∀ p, p ∉ colour → maskParity p ≠ b → row v p = 0

/-- Transverse neighbours across an adjacent free pair cannot carry opposite colours. -/
def NoContact (v w : Slice) : Prop :=
  ∀ p i, v p ≠ 0 → w (maskFlip p i) = 0

private def support (v : Slice) : List Mask := masks.filter (fun p => decide (v p ≠ 0))

def weight (v : Slice) : ℕ := (support v).length

private def withValue (v : Slice) (p : Mask) (z : ZMod 3) : Slice :=
  fun q => if q = p then z else v q

private def assignments : List Mask → List Slice
  | [] => [fun _ => 0]
  | p :: rest => (assignments rest).flatMap fun v =>
      [withValue v p 0, withValue v p 1, withValue v p 2]

private theorem assignments_complete (S : List Mask) (v : Slice)
    (hz : ∀ p, p ∉ S → v p = 0) : v ∈ assignments S := by
  induction S generalizing v with
  | nil =>
    have hv : v = fun _ => 0 := funext fun p => hz p (by simp)
    simp [assignments, hv]
  | cons p rest ih =>
    let tail := withValue v p 0
    have ht : tail ∈ assignments rest := ih tail fun q hq => by
      by_cases h : q = p
      · simp [tail, withValue, h]
      · have h' : q ∉ p :: rest := by simp [h, hq]
        simp [tail, withValue, h, hz q h']
    have hv : withValue tail p (v p) = v := by
      funext q
      by_cases h : q = p <;> simp [tail, withValue, h]
    have hval : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    refine List.mem_flatMap.mpr ⟨tail, ht, ?_⟩
    rw [← hv]
    rcases hval (v p) with h | h | h <;> simp [h]

private def supportTable (colour : List Mask) (b : Bool) : List (List Mask) :=
  (((assignments (sources colour b)).filter fun v =>
    (receivers colour b).all (fun p => decide (row v p = 0))).map support).eraseDups

private theorem supportTable_complete {colour : List Mask} {b : Bool} {v : Slice}
    (h : Admissible colour b v) : support v ∈ supportTable colour b := by
  have hmem : v ∈ assignments (sources colour b) := assignments_complete _ _ fun p hp =>
    h.zero_off p (by
      by_cases hc : p ∈ colour
      · right
        simpa [sources, hc] using hp
      · exact Or.inl hc)
  have hr (p : Mask) (hp : p ∈ receivers colour b) : row v p = 0 := by
    simp [receivers, mem_masks] at hp
    exact h.exterior p hp.1 hp.2
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨v, List.mem_filter.mpr
    ⟨hmem, List.all_eq_true.mpr fun p hp => decide_eq_true (hr p hp)⟩, rfl⟩)

private def contactFree (S T : List Mask) : Bool :=
  S.all fun p => axes.all fun i => !(T.contains (maskFlip p i))

private theorem contactFree_support {v w : Slice} (h : NoContact v w) :
    contactFree (support v) (support w) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro i _
  have hv : v p ≠ 0 := by simpa [support, mem_masks] using hp
  simp [support, h p i hv]

private def capacityCheck (L : Layout) (b : Bool) : Bool :=
  (supportTable L.red b).all fun S =>
    (supportTable L.blue (!b)).all fun T =>
      !contactFree S T || decide (S.length + T.length ≤ L.crossCap)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem capacityCheck_passes (L : Layout) (b : Bool) :
    capacityCheck L b = true := by
  cases L <;> cases b <;> decide

theorem cross_capacity {L : Layout} {b : Bool} {v w : Slice}
    (hv : Admissible L.red b v) (hw : Admissible L.blue (!b) w)
    (h : NoContact v w) : weight v + weight w ≤ L.crossCap := by
  have hs := List.all_eq_true.mp (capacityCheck_passes L b) _ (supportTable_complete hv)
  have ht := List.all_eq_true.mp hs _ (supportTable_complete hw)
  change (!contactFree (support v) (support w) ||
    decide ((support v).length + (support w).length ≤ L.crossCap)) = true at ht
  rw [contactFree_support h] at ht
  simpa [weight] using ht

/-- The capacity of one adjacent pair of free words. -/
theorem pair_capacity {L : Layout} {b : Bool} {r₀ s₀ r₁ s₁ : Slice}
    (hr₀ : Admissible L.red b r₀) (hs₀ : Admissible L.blue b s₀)
    (hr₁ : Admissible L.red (!b) r₁) (hs₁ : Admissible L.blue (!b) s₁)
    (h₀ : NoContact r₀ s₁) (h₁ : NoContact r₁ s₀) :
    (weight r₀ + weight s₀) + (weight r₁ + weight s₁) ≤ L.pairCap := by
  have hlow := cross_capacity hr₀ hs₁ h₀
  have hhigh := cross_capacity hr₁ (show Admissible L.blue (!(!b)) s₀ by simpa using hs₀) h₁
  unfold Layout.pairCap
  omega

/-- The transverse parity required at a free word on the chosen total parity. -/
def sliceParity (top : Bool) (u : Q 5) : Bool := top + cubeParity u

theorem maskParity_eq_sliceParity (top : Bool) (u : Q 5) (p : Mask) :
    parity (lift u (maskWord p)) = top ↔ maskParity p = sliceParity top u := by
  change (∑ i, Fin.append u (maskWord p) i) = top ↔
    (∑ i, maskWord p i) = top + (∑ i, u i)
  rw [Fin.sum_univ_add (a := 5) (b := 4)]
  simp only [Fin.append_left, Fin.append_right]
  generalize (∑ i, u i) = a
  generalize (∑ i, maskWord p i) = b
  cases top <;> cases a <;> cases b <;> decide

theorem sliceParity_flip (top : Bool) (u : Q 5) (i : Fin 5) :
    sliceParity top (flip u i) = !sliceParity top u := by
  have hn := cubeParity_ne_of_adj (BalancedCriticalSpectrum.flip_adj u i)
  unfold sliceParity
  cases top <;> cases h₀ : cubeParity u <;> cases h₁ : cubeParity (flip u i) <;>
    simp_all <;> decide

def freeWeight (red blue : Q 5 → Slice) (u : Q 5) : ℕ := weight (red u) + weight (blue u)

/-- Each edge in the first free direction has the checked pair capacity. -/
theorem free_pair_capacity {L : Layout} {top : Bool} {red blue : Q 5 → Slice}
    (hr : ∀ u, Admissible L.red (sliceParity top u) (red u))
    (hb : ∀ u, Admissible L.blue (sliceParity top u) (blue u))
    (hcontact : ∀ u, NoContact (red u) (blue (flip u 0))) (u : Q 5) :
    freeWeight red blue u + freeWeight red blue (flip u 0) ≤ L.pairCap := by
  have hr' := hr (flip u 0)
  have hb' := hb (flip u 0)
  rw [sliceParity_flip] at hr' hb'
  exact pair_capacity (hr u) (hb u) hr' hb' (hcontact u)
    (by simpa using hcontact (flip u 0))

/-- The square generated by the first two free flips consists of two pairs in
the first free direction. The capacity is 16, 16, or 12 according to the layout. -/
theorem square_orbit_capacity {L : Layout} {top : Bool} {red blue : Q 5 → Slice}
    (hr : ∀ u, Admissible L.red (sliceParity top u) (red u))
    (hb : ∀ u, Admissible L.blue (sliceParity top u) (blue u))
    (hcontact : ∀ u, NoContact (red u) (blue (flip u 0))) (u : Q 5) :
    (freeWeight red blue u + freeWeight red blue (flip u 0)) +
      (freeWeight red blue (flip u 1) +
        freeWeight red blue (flip (flip u 1) 0)) ≤ 2 * L.pairCap := by
  have h₀ := free_pair_capacity hr hb hcontact u
  have h₁ := free_pair_capacity hr hb hcontact (flip u 1)
  omega

/-- The orbit under the commuting involutions in free directions zero and one. -/
def lowSquare (u : Q 5) : Finset (Q 5) :=
  {u, flip u 0} ∪ {flip u 1, flip (flip u 1) 0}

theorem lowSquare_flip_zero (u : Q 5) : lowSquare (flip u 0) = lowSquare u := by
  have h := BalancedCubeGirth.flip_comm u (0 : Fin 5) 1
  simp only [lowSquare, h, BalancedCriticalSpectrum.flip_flip]
  ext x
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

theorem lowSquare_flip_one (u : Q 5) : lowSquare (flip u 1) = lowSquare u := by
  simp [lowSquare, union_comm]

theorem sum_lowSquare (f : Q 5 → ℕ) (u : Q 5) :
    (∑ v ∈ lowSquare u, f v) =
      (f u + f (flip u 0)) + (f (flip u 1) + f (flip (flip u 1) 0)) := by
  have hnot (b : Bool) : b ≠ !b := by cases b <;> decide
  have hpair (v : Q 5) : v ≠ flip v 0 := by
    intro h
    exact hnot (v 0) (by simpa using congrFun h (0 : Fin 5))
  have hsame (v x : Q 5) (hx : x ∈ ({v, flip v 0} : Finset (Q 5))) : x 1 = v 1 := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · simp [BalancedCriticalSpectrum.flip]
  have hd : Disjoint ({u, flip u 0} : Finset (Q 5)) {flip u 1, flip (flip u 1) 0} := by
    refine disjoint_left.mpr fun x hx hy => hnot (u 1) ?_
    simpa using (hsame u x hx).symm.trans (hsame (flip u 1) x hy)
  rw [lowSquare, sum_union hd, sum_pair (hpair u), sum_pair (hpair (flip u 1))]

private def freePairEquiv : Q 4 × Bool ≃ Q 5 :=
  (Equiv.prodComm (Q 4) Bool).trans (Fin.consEquiv (fun _ : Fin 5 => Bool))

private theorem flip_first_cons (t : Q 4) :
    flip (Fin.cons false t) 0 = Fin.cons true t := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [BalancedCriticalSpectrum.flip, Fin.succ_ne_zero]

/-- The fixed-point-free first flip partitions the 32 free words into 16 pairs. -/
theorem sum_le_sixteen_mul_of_pair_bound (f : Q 5 → ℕ) (cap : ℕ)
    (h : ∀ u, f u + f (flip u 0) ≤ cap) :
    (∑ u, f u) ≤ 16 * cap := by
  classical
  rw [← Equiv.sum_comp freePairEquiv f, Fintype.sum_prod_type]
  calc
    (∑ t : Q 4, ∑ b : Bool, f (freePairEquiv (t, b))) ≤ ∑ _t : Q 4, cap := by
      refine Finset.sum_le_sum fun t _ => ?_
      simp only [freePairEquiv, Equiv.trans_apply, Equiv.prodComm_apply,
        Fintype.univ_bool, sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton]
      change f (Fin.cons true t) + f (Fin.cons false t) ≤ cap
      simpa [flip_first_cons, add_comm] using h (Fin.cons false t)
    _ = 16 * cap := by simp [show Fintype.card (Q 4) = 16 by decide]

/-- The 129-point chosen parity is impossible in each of the three layouts. -/
theorem total_chosen_le {L : Layout} {top : Bool} {red blue : Q 5 → Slice}
    (hr : ∀ u, Admissible L.red (sliceParity top u) (red u))
    (hb : ∀ u, Admissible L.blue (sliceParity top u) (blue u))
    (hcontact : ∀ u, NoContact (red u) (blue (flip u 0))) :
    (∑ u, freeWeight red blue u) ≤ 16 * L.pairCap := by
  exact sum_le_sixteen_mul_of_pair_bound _ _ (free_pair_capacity hr hb hcontact)

theorem no_129_chosen {L : Layout} {top : Bool} {red blue : Q 5 → Slice}
    (hr : ∀ u, Admissible L.red (sliceParity top u) (red u))
    (hb : ∀ u, Admissible L.blue (sliceParity top u) (blue u))
    (hcontact : ∀ u, NoContact (red u) (blue (flip u 0))) :
    (∑ u, freeWeight red blue u) ≠ 129 := by
  have hc := total_chosen_le hr hb hcontact
  have hcap : L.pairCap ≤ 8 := by cases L <;> decide
  omega

/-- The actual chosen points of a component over one free word. -/
def chosenAt (C : Finset (Q 9)) (top : Bool) (u : Q 5) : Finset Mask :=
  univ.filter fun p => lift u (maskWord p) ∈ C ∧ parity (lift u (maskWord p)) = top

noncomputable def chosenSlice (C : Finset (Q 9)) (σ : Q 9 → ℝ) (top : Bool) (u : Q 5) : Slice :=
  fun p => (fromSignedReal (bankVector C σ top (maskWord p) u) : ZMod 3)

theorem chosenSlice_ne_zero_iff {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (top : Bool) (u : Q 5) (p : Mask) :
    chosenSlice C σ top u p ≠ 0 ↔ p ∈ chosenAt C top u := by
  simp only [chosenAt, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have hn : bankVector C σ top (maskWord p) u ≠ 0 := by
      intro hz
      exact h (by norm_num [chosenSlice, hz, fromSignedReal])
    constructor
    · by_contra hc
      exact hn (by simp [bankVector, switchingVector, hc])
    · by_contra hp
      exact hn (by simp [bankVector, hp])
  · rintro ⟨hc, hp⟩
    have hn : bankVector C σ top (maskWord p) u ≠ 0 := by
      rcases hs.1 _ hc with h | h <;> simp [bankVector, switchingVector, hc, hp, h]
    rcases bankVector_sign hs top (maskWord p) u hn with h | h <;>
      norm_num [chosenSlice, fromSignedReal, h]

open scoped Classical in
theorem admissible_chosenSlice {C : Finset (Q 9)} {σ : Q 9 → ℝ} {top : Bool}
    {colour : List Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ)
    (hlayout : ∀ p, maskWord p ∈ chosenSupport C top → p ∈ colour) (u : Q 5) :
    Admissible colour (sliceParity top u) (chosenSlice C σ top u) := by
  constructor
  · intro p hp
    by_contra hn
    have h := (chosenSlice_ne_zero_iff hs top u p).mp hn
    simp only [chosenAt, mem_filter, mem_univ, true_and] at h
    exact hp.elim (fun hc => hc (hlayout p (mem_chosenSupport_iff.mpr ⟨u, h⟩)))
      (fun hb => hb ((maskParity_eq_sliceParity top u p).mp h.2))
  · intro p hp _
    have he : maskWord p ∉ chosenSupport C top := fun h => hp (hlayout p h)
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (bankRow_dvd_three hr hs u _ he)
    push_cast at hd
    simpa only [row, maskWord_flip, chosenSlice] using hd

theorem weight_chosenSlice {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (top : Bool) (u : Q 5) :
    weight (chosenSlice C σ top u) = (chosenAt C top u).card := by
  have hn : (support (chosenSlice C σ top u)).Nodup :=
    (List.nodup_finRange 16).filter _
  have he : (support (chosenSlice C σ top u)).toFinset = chosenAt C top u := by
    ext p
    simp [support, mem_masks, chosenSlice_ne_zero_iff hs top u p]
  rw [← he, List.toFinset_card_of_nodup hn]
  rfl

private theorem maskWord_injective : Function.Injective maskWord := by
  have h : ∀ p q : Mask, (∀ i : Fin 4, maskWord p i = maskWord q i) → p = q := by decide
  exact fun p q hpq => h p q (congrFun hpq)

private noncomputable def maskLiftEquiv : Q 5 × Mask ≃ Q 9 := by
  apply Equiv.ofBijective (fun x : Q 5 × Mask => lift x.1 (maskWord x.2))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Fintype.card_prod]⟩
  intro x y h
  apply Prod.ext
  · funext i
    simpa only [lift, Fin.append_left] using congrFun h (i.castAdd 4)
  · apply maskWord_injective
    funext i
    simpa only [lift, Fin.append_right] using congrFun h (Fin.natAdd 5 i)

theorem chosen_card_eq_sum (C : Finset (Q 9)) (top : Bool) :
    (C.filter (fun x => parity x = top)).card = ∑ u, (chosenAt C top u).card := by
  let f (x : Q 9) : ℕ := if x ∈ C ∧ parity x = top then 1 else 0
  have heq : (C.filter (fun x => parity x = top)).card = ∑ x, f x := by
    dsimp only [f]
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp
  rw [heq, ← Equiv.sum_comp maskLiftEquiv f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  change (∑ p : Mask, if lift u (maskWord p) ∈ C ∧ parity (lift u (maskWord p)) = top
    then 1 else 0) = _
  rw [Finset.sum_boole]
  rfl

/-- Membership of both chosen points would give an opposite-colour contact
across the first free flip and one transverse flip. -/
def NoChosenContact (R B : Finset (Q 9)) (top : Bool) : Prop :=
  ∀ (u : Q 5) (p : Mask) (i : Fin 4),
    p ∈ chosenAt R top u → maskFlip p i ∉ chosenAt B top (flip u 0)

private theorem noContact_chosenSlice {R B : Finset (Q 9)} {σ τ : Q 9 → ℝ} {top : Bool}
    (hs : IsSwitching R σ) (ht : IsSwitching B τ) (h : NoChosenContact R B top) (u : Q 5) :
    NoContact (chosenSlice R σ top u) (chosenSlice B τ top (flip u 0)) := by
  intro p i hp
  by_contra hb
  exact h u p i ((chosenSlice_ne_zero_iff hs top u p).mp hp)
    ((chosenSlice_ne_zero_iff ht top (flip u 0) (maskFlip p i)).mp hb)

def chosenWeight (R B : Finset (Q 9)) (top : Bool) (u : Q 5) : ℕ :=
  (chosenAt R top u).card + (chosenAt B top u).card

private theorem freeWeight_chosenSlice {R B : Finset (Q 9)} {σ τ : Q 9 → ℝ}
    (hs : IsSwitching R σ) (ht : IsSwitching B τ) (top : Bool) (u : Q 5) :
    freeWeight (chosenSlice R σ top) (chosenSlice B τ top) u = chosenWeight R B top u := by
  simp only [freeWeight, chosenWeight, weight_chosenSlice hs, weight_chosenSlice ht]

open scoped Classical in
/-- Capacity of the actual chosen points of two balanced cubic components
on each square of the two low free axes. -/
theorem chosen_square_capacity {L : Layout} {R B : Finset (Q 9)} {top : Bool}
    (hR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hred : ∀ p, maskWord p ∈ chosenSupport R top → p ∈ L.red)
    (hblue : ∀ p, maskWord p ∈ chosenSupport B top → p ∈ L.blue)
    (hcontact : NoChosenContact R B top) (u : Q 5) :
    (∑ v ∈ lowSquare u, chosenWeight R B top v) ≤ 2 * L.pairCap := by
  rw [sum_lowSquare]
  obtain ⟨σ, hs⟩ := hbR
  obtain ⟨τ, ht⟩ := hbB
  simpa only [freeWeight_chosenSlice hs ht] using
    square_orbit_capacity (admissible_chosenSlice hR hs hred)
      (admissible_chosenSlice hB ht hblue) (noContact_chosenSlice hs ht hcontact) u

open scoped Classical in
/-- These layouts have at most 128, 128, or 96 chosen points in total. -/
theorem chosen_total_capacity {L : Layout} {R B : Finset (Q 9)} {top : Bool}
    (hR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hred : ∀ p, maskWord p ∈ chosenSupport R top → p ∈ L.red)
    (hblue : ∀ p, maskWord p ∈ chosenSupport B top → p ∈ L.blue)
    (hcontact : NoChosenContact R B top) :
    (R.filter (fun x => parity x = top)).card + (B.filter (fun x => parity x = top)).card ≤
      16 * L.pairCap := by
  obtain ⟨σ, hs⟩ := hbR
  obtain ⟨τ, ht⟩ := hbB
  rw [chosen_card_eq_sum, chosen_card_eq_sum, ← Finset.sum_add_distrib]
  simpa only [freeWeight_chosenSlice hs ht, chosenWeight] using
    total_chosen_le (admissible_chosenSlice hR hs hred)
      (admissible_chosenSlice hB ht hblue) (noContact_chosenSlice hs ht hcontact)

open scoped Classical in
theorem no_129_component_chosen {L : Layout} {R B : Finset (Q 9)} {top : Bool}
    (hR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hred : ∀ p, maskWord p ∈ chosenSupport R top → p ∈ L.red)
    (hblue : ∀ p, maskWord p ∈ chosenSupport B top → p ∈ L.blue)
    (hcontact : NoChosenContact R B top) :
    (R.filter (fun x => parity x = top)).card + (B.filter (fun x => parity x = top)).card ≠
      129 := by
  have hc := chosen_total_capacity hR hB hbR hbB hred hblue hcontact
  have hcap : L.pairCap ≤ 8 := by cases L <;> decide
  omega

#print axioms capacityCheck_passes
#print axioms pair_capacity
#print axioms square_orbit_capacity
#print axioms no_129_chosen
#print axioms chosen_square_capacity
#print axioms chosen_total_capacity
#print axioms no_129_component_chosen

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenSquareOrbitCapacity

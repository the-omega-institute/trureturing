/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43Factors
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed transverse rows yield two red fields and one common blue mixed support. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneTransfer

/-! The red and blue transverse factors in thirteen-pure Case 43. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Factors

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (huangRow)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff_bankVector)
open Q9TransverseEdgeProfile (bank)
open Q9ModThreeTransverseCompression
  (transverseAction twistBanks freeTwist freeTwist_involutive bank_annihilation_iff)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_annihilation bankMod_ne_zero transverseAction_apply twistBanks_ne_zero
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

local notation "𝔽₃" => ZMod 3

def redSupport : Finset Mask := {0, 2, 3, 4, 5, 7, 8, 11, 13}
def blueSupport : Finset Mask := {0, 1, 3, 5, 6, 9, 10, 12, 14, 15}
def mixed : Finset Mask := {0, 3, 5}

/-- The two red parameters are the true-prefix values at masks 3 and 5.
The false-prefix gauge multiplies a mask's coefficient by `-1` for
each set bit in positions 1 and 3, using zero-based bit positions. -/
def redMode (x y : 𝔽₃) : Mask → 𝔽₃ :=
  ![x + y, 0, x - y, -x, x - y, y, 0, y - x, -(x + y), 0, 0, x, 0, -y, 0, 0]

private theorem sum_four (f : Fin 4 → 𝔽₃) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem row (a : Q 4 → 𝔽₃) (he : ∀ q, huangRow a q = a q) (p : Mask) :
    (flipSign 0 (cubeMask p) : 𝔽₃) * a (cubeMask (maskFlip p 0)) +
      (flipSign 1 (cubeMask p) : 𝔽₃) * a (cubeMask (maskFlip p 1)) +
      (flipSign 2 (cubeMask p) : 𝔽₃) * a (cubeMask (maskFlip p 2)) +
      (flipSign 3 (cubeMask p) : 𝔽₃) * a (cubeMask (maskFlip p 3)) = a (cubeMask p) := by
  simpa only [huangRow, ← decode_flip, sum_four] using he (cubeMask p)

/-- The exterior row at 1 determines the even bank at 0 from 3 and 5.
The six odd rows then recover the odd coefficients from the even banks. -/
theorem red_factors {a : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ redSupport → a (cubeMask p) = 0)
    (he : ∀ q, huangRow a q = a q) (p : Mask) :
    a (cubeMask p) = redMode (-a (cubeMask 3)) (a (cubeMask 5)) p := by
  let x := -a (cubeMask 3)
  let y := a (cubeMask 5)
  have hx : a (cubeMask 3) = -x := (neg_neg _).symm
  have hy : a (cubeMask 5) = y := rfl
  have h1 : a (cubeMask 0) + a (cubeMask 3) - a (cubeMask 5) = 0 := by
    simpa only [show maskFlip 1 0 = 0 from rfl, show maskFlip 1 1 = 3 from rfl,
      show maskFlip 1 2 = 5 from rfl, show maskFlip 1 3 = 9 from rfl,
      show (flipSign 0 (cubeMask 1) : 𝔽₃) = 1 by decide,
      show (flipSign 1 (cubeMask 1) : 𝔽₃) = 1 by decide,
      show (flipSign 2 (cubeMask 1) : 𝔽₃) = -1 by decide,
      hz 9 (by decide), hz 1 (by decide), mul_zero, one_mul, neg_one_mul, add_zero,
      sub_eq_add_neg] using row a he 1
  have h0 : a (cubeMask 0) = x + y := by
    dsimp only [x, y]
    linear_combination h1
  have double (t : 𝔽₃) : t + t = -t :=
    (by decide : ∀ t : 𝔽₃, t + t = -t) t
  have h2 : a (cubeMask 2) = x - y := by
    have h : a (cubeMask 3) - a (cubeMask 0) = a (cubeMask 2) := by
      simpa only [show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
        show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl,
        show (flipSign 0 (cubeMask 2) : 𝔽₃) = 1 by decide,
        show (flipSign 1 (cubeMask 2) : 𝔽₃) = -1 by decide,
        hz 6 (by decide), hz 10 (by decide), mul_zero, one_mul, neg_one_mul, add_zero,
        sub_eq_add_neg] using row a he 2
    calc
      a (cubeMask 2) = -x - (x + y) := by rw [← h, hx, h0]
      _ = -(x + x) - y := by ring
      _ = x - y := by rw [double, neg_neg]
  have h4 : a (cubeMask 4) = x - y := by
    have h : a (cubeMask 5) + a (cubeMask 0) = a (cubeMask 4) := by
      simpa only [show maskFlip 4 0 = 5 from rfl, show maskFlip 4 1 = 6 from rfl,
        show maskFlip 4 2 = 0 from rfl, show maskFlip 4 3 = 12 from rfl,
        show (flipSign 0 (cubeMask 4) : 𝔽₃) = 1 by decide,
        show (flipSign 2 (cubeMask 4) : 𝔽₃) = 1 by decide,
        hz 6 (by decide), hz 12 (by decide), mul_zero, one_mul, add_zero] using row a he 4
    calc
      a (cubeMask 4) = y + (x + y) := by rw [← h, hy, h0]
      _ = x + (y + y) := by ring
      _ = x - y := by rw [double, sub_eq_add_neg]
  have h7 : a (cubeMask 7) = y - x := by
    have h : a (cubeMask 5) + a (cubeMask 3) = a (cubeMask 7) := by
      simpa only [show maskFlip 7 0 = 6 from rfl, show maskFlip 7 1 = 5 from rfl,
        show maskFlip 7 2 = 3 from rfl, show maskFlip 7 3 = 15 from rfl,
        show (flipSign 1 (cubeMask 7) : 𝔽₃) = 1 by decide,
        show (flipSign 2 (cubeMask 7) : 𝔽₃) = 1 by decide,
        hz 6 (by decide), hz 15 (by decide), mul_zero, one_mul, zero_add,
        add_zero] using row a he 7
    simpa only [hx, hy, sub_eq_add_neg] using h.symm
  have h8 : a (cubeMask 8) = -(x + y) := by
    have h : -a (cubeMask 0) = a (cubeMask 8) := by
      simpa only [show maskFlip 8 0 = 9 from rfl, show maskFlip 8 1 = 10 from rfl,
        show maskFlip 8 2 = 12 from rfl, show maskFlip 8 3 = 0 from rfl,
        show (flipSign 3 (cubeMask 8) : 𝔽₃) = -1 by decide,
        hz 9 (by decide), hz 10 (by decide), hz 12 (by decide), mul_zero, neg_one_mul,
        zero_add] using row a he 8
    rw [← h, h0]
  have h11 : a (cubeMask 11) = x := by
    have h : -a (cubeMask 3) = a (cubeMask 11) := by
      simpa only [show maskFlip 11 0 = 10 from rfl, show maskFlip 11 1 = 9 from rfl,
        show maskFlip 11 2 = 15 from rfl, show maskFlip 11 3 = 3 from rfl,
        show (flipSign 3 (cubeMask 11) : 𝔽₃) = -1 by decide,
        hz 10 (by decide), hz 9 (by decide), hz 15 (by decide), mul_zero, neg_one_mul,
        zero_add] using row a he 11
    exact h.symm
  have h13 : a (cubeMask 13) = -y := by
    have h : -a (cubeMask 5) = a (cubeMask 13) := by
      simpa only [show maskFlip 13 0 = 12 from rfl, show maskFlip 13 1 = 15 from rfl,
        show maskFlip 13 2 = 9 from rfl, show maskFlip 13 3 = 5 from rfl,
        show (flipSign 3 (cubeMask 13) : 𝔽₃) = -1 by decide,
        hz 12 (by decide), hz 15 (by decide), hz 9 (by decide), mul_zero, neg_one_mul,
        zero_add] using row a he 13
    exact h.symm
  change a (cubeMask p) = redMode x y p
  by_cases hp : p ∈ redSupport
  · simp only [redSupport, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact hx
    · exact h4
    · exact hy
    · exact h7
    · exact h8
    · exact h11
    · exact h13
  · rw [hz p hp]
    fin_cases p <;> first | rfl | exact (hp (by decide)).elim

/-- The three mixed banks have only bank 1 as a blue neighbour.
Its incident signs determine all three mixed coefficients. -/
theorem blue_mixed_factors {a : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ blueSupport → a (cubeMask p) = 0)
    (he : ∀ q, huangRow a q = a q) :
    a (cubeMask 3) = a (cubeMask 0) ∧ a (cubeMask 5) = -a (cubeMask 0) := by
  have h0 : a (cubeMask 1) = a (cubeMask 0) := by
    simpa only [show maskFlip 0 0 = 1 from rfl, show maskFlip 0 1 = 2 from rfl,
      show maskFlip 0 2 = 4 from rfl, show maskFlip 0 3 = 8 from rfl,
      show (flipSign 0 (cubeMask 0) : 𝔽₃) = 1 by decide,
      hz 2 (by decide), hz 4 (by decide), hz 8 (by decide), mul_zero, one_mul,
      add_zero] using row a he 0
  have h3 : a (cubeMask 1) = a (cubeMask 3) := by
    simpa only [show maskFlip 3 0 = 2 from rfl, show maskFlip 3 1 = 1 from rfl,
      show maskFlip 3 2 = 7 from rfl, show maskFlip 3 3 = 11 from rfl,
      show (flipSign 1 (cubeMask 3) : 𝔽₃) = 1 by decide,
      hz 2 (by decide), hz 7 (by decide), hz 11 (by decide), mul_zero, one_mul,
      zero_add, add_zero] using row a he 3
  have h5 : -a (cubeMask 1) = a (cubeMask 5) := by
    simpa only [show maskFlip 5 0 = 4 from rfl, show maskFlip 5 1 = 7 from rfl,
      show maskFlip 5 2 = 1 from rfl, show maskFlip 5 3 = 13 from rfl,
      show (flipSign 2 (cubeMask 5) : 𝔽₃) = -1 by decide,
      hz 4 (by decide), hz 7 (by decide), hz 13 (by decide), mul_zero, neg_one_mul,
      zero_add, add_zero] using row a he 5
  exact ⟨h3.symm.trans h0, h5.symm.trans (congrArg (fun z : 𝔽₃ => -z) h0)⟩

/-- The modulo-three switching vector on the chosen even parity in each bank. -/
noncomputable abbrev chosenField (C : Finset (Q 9)) (σ : Q 9 → ℝ) :
    Q 4 → Q 5 → 𝔽₃ := bankMod C σ false

theorem chosenField_ne_zero {C : Finset (Q 9)} {σ : Q 9 → ℝ} (hs : IsSwitching C σ)
    (p : Q 4) (u : Q 5) :
    chosenField C σ p u ≠ 0 ↔ lift u p ∈ bank C transverse false p :=
  (bankMod_ne_zero hs false p u).trans (bankVector_ne_zero_iff_mem_bank hs false p u)

open Classical in
private theorem compressed_rows {C : Finset (Q 9)} {σ : Q 9 → ℝ} {S : Finset Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hS : chosenSupport C false = S.map cubeMask.toEmbedding)
    (u : Q 5) :
    (∀ p : Mask, p ∉ S → twistBanks (chosenField C σ) (cubeMask p) u = 0) ∧
    ∀ p, huangRow (fun q => twistBanks (chosenField C σ) q u) p =
      twistBanks (chosenField C σ) p u := by
  let a := chosenField C σ
  have he : ∀ r, transverseAction (twistBanks a) r = twistBanks a r :=
    (bank_annihilation_iff a).mp (bankMod_annihilation hr hs)
  have hz (p : Mask) (hp : p ∉ S) : twistBanks a (cubeMask p) = 0 := by
    by_contra hn
    have ha := (twistBanks_ne_zero a _).mp hn
    apply ha
    funext v
    by_contra hv
    have hm := (mem_chosenSupport_iff_bankVector hs).mpr
      ⟨v, (bankMod_ne_zero hs false (cubeMask p) v).mp hv⟩
    exact hp (by simpa [hS] using hm)
  refine ⟨fun p hp => congrFun (hz p hp) u, ?_⟩
  intro p
  simpa only [huangRow, transverseAction_apply] using congrFun (he p) u

private theorem twist_mixed (a : Q 4 → Q 5 → 𝔽₃) {p : Mask} (hp : p ∈ mixed) :
    twistBanks a (cubeMask p) = a (cubeMask p) := by
  have he : ∀ m ∈ mixed, cubeParity (cubeMask m) = false := by decide +kernel
  simp only [twistBanks, he p hp, Bool.false_eq_true, ite_false]

open Classical in
/-- The red chosen switching field is given by the two modes on the even banks
and by the free involution of that combination on the odd banks. -/
theorem red_chosen_fields {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching R σ) (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding) :
    ∃ x y : Q 5 → 𝔽₃, ∀ p : Mask,
      chosenField R σ (cubeMask p) =
        if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
        else fun u => redMode (x u) (y u) p := by
  let a := chosenField R σ
  let x : Q 5 → 𝔽₃ := fun u => -a (cubeMask 3) u
  let y : Q 5 → 𝔽₃ := a (cubeMask 5)
  refine ⟨x, y, fun p => ?_⟩
  have hfactor : twistBanks a (cubeMask p) = fun u => redMode (x u) (y u) p := by
    funext u
    obtain ⟨hz, he⟩ := compressed_rows hr hs hR u
    have h := red_factors hz he p
    change twistBanks a (cubeMask p) u =
      redMode (-(twistBanks a (cubeMask 3) u)) (twistBanks a (cubeMask 5) u) p at h
    rw [twist_mixed a (p := 3) (by decide), twist_mixed a (p := 5) (by decide)] at h
    exact h
  cases hp : cubeParity (cubeMask p) with
  | false =>
      simpa only [twistBanks, hp, Bool.false_eq_true, ite_false] using hfactor
  | true =>
      have hi := congrArg freeTwist hfactor
      simp only [twistBanks, hp, ite_true] at hi ⊢
      rw [freeTwist_involutive (a (cubeMask p))] at hi
      exact hi

open Classical in
/-- The common nonempty blue chosen mask is the support of a single field. -/
theorem blue_chosen_mask {B : Finset (Q 9)}
    (hr : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced B) (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) :
    ∃ f : Q 5 → 𝔽₃, f ≠ 0 ∧ ∀ p ∈ mixed, ∀ u,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) ↔ f u ≠ 0 := by
  obtain ⟨σ, hs⟩ := hb
  let a := chosenField B σ
  let f := a (cubeMask 0)
  have h0mem : cubeMask 0 ∈ chosenSupport B false := by
    rw [hB]
    exact mem_map.mpr ⟨0, by decide, rfl⟩
  obtain ⟨u₀, hu₀⟩ := (mem_chosenSupport_iff_bankVector hs).mp h0mem
  have hne : f ≠ 0 := by
    intro h
    exact ((bankMod_ne_zero hs false (cubeMask 0) u₀).mpr hu₀) (congrFun h u₀)
  have hfactor (u : Q 5) : a (cubeMask 3) u = f u ∧ a (cubeMask 5) u = -f u := by
    obtain ⟨hz, he⟩ := compressed_rows hr hs hB u
    have h := blue_mixed_factors hz he
    change twistBanks a (cubeMask 3) u = twistBanks a (cubeMask 0) u ∧
      twistBanks a (cubeMask 5) u = -(twistBanks a (cubeMask 0) u) at h
    rw [twist_mixed a (p := 0) (by decide), twist_mixed a (p := 3) (by decide),
      twist_mixed a (p := 5) (by decide)] at h
    exact h
  refine ⟨f, hne, fun p hp u => ?_⟩
  rw [← chosenField_ne_zero hs]
  simp only [mixed, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · change a (cubeMask 3) u ≠ 0 ↔ f u ≠ 0
    rw [(hfactor u).1]
  · change a (cubeMask 5) u ≠ 0 ↔ f u ≠ 0
    rw [(hfactor u).2, neg_ne_zero]

open Classical in
/-- Case 43 supplies a common blue chosen mask on 0, 3 and 5 and
two signed fields for all the red chosen banks. -/
theorem blue_mask_and_red_fields {R B : Finset (Q 9)}
    (hrR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hrB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) :
    (∃ f : Q 5 → 𝔽₃, f ≠ 0 ∧ ∀ p ∈ mixed, ∀ u,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) ↔ f u ≠ 0) ∧
    ∃ σ : Q 9 → ℝ, IsSwitching R σ ∧ ∃ x y : Q 5 → 𝔽₃, ∀ p : Mask,
      chosenField R σ (cubeMask p) =
        if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
        else fun u => redMode (x u) (y u) p := by
  obtain ⟨σ, hs⟩ := hbR
  exact ⟨blue_chosen_mask hrB hbB hB, σ, hs, red_chosen_fields hrR hs hR⟩

#print axioms red_factors
#print axioms blue_mixed_factors
#print axioms blue_mask_and_red_fields

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Factors

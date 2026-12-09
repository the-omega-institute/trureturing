/- GID: D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.native_counts; instance=D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.native_check
   digest: Endpoint fibres count the eligible depth-three octant schedules and their mirror pairs. -/

import D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Tauto

/-! Equal outer legs define fibres of a normalized endpoint key. Reflecting the
second pivot identifies the original mirror involution with pair reversal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue

open OctantEdgeSumFrame (Vertex)
open OctantLaunchLabelCollision (pivots eligibleSchedules mirrorSchedule exchangeXY)

section

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

def endpointPairs (pivots : Finset V) (reflect : V → V) (key : V → K) : Finset (V × V) :=
  (pivots ×ˢ pivots).filter fun p =>
    key p.1 = key p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ reflect p.1

private def fibre (pivots : Finset V) (key : V → K) (u : V) :=
  pivots.filter fun v => key v = key u

private def row (pivots : Finset V) (reflect : V → V) (key : V → K) (u : V) :=
  (((fibre pivots key u).erase u).erase (reflect u)).image fun v => (u,v)

private theorem decomposes (pivots : Finset V) (reflect : V → V) (key : V → K) :
    endpointPairs pivots reflect key = pivots.biUnion (row pivots reflect key) := by
  ext ⟨u,v⟩
  constructor
  · intro allowed
    have facts := Finset.mem_filter.mp allowed
    have both := Finset.mem_product.mp facts.1
    refine Finset.mem_biUnion.mpr ⟨u,both.1,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨v,?_,rfl⟩
    simp only [fibre, Finset.mem_erase, Finset.mem_filter]
    exact ⟨facts.2.2.2, facts.2.2.1, both.2, facts.2.1.symm⟩
  · intro found
    obtain ⟨x, hx, in_row⟩ := Finset.mem_biUnion.mp found
    obtain ⟨y,hy,equal⟩ := Finset.mem_image.mp in_row
    have first := congrArg Prod.fst equal
    have second := congrArg Prod.snd equal
    change x=u at first
    change y=v at second
    subst x
    subst y
    have facts : v ≠ reflect u ∧ v ≠ u ∧ v ∈ pivots ∧ key v = key u := by
      simpa only [fibre, Finset.mem_erase, Finset.mem_filter] using hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,facts.2.2.1⟩,
      facts.2.2.2.symm,facts.2.1,facts.1⟩

private theorem rows_disjoint (pivots : Finset V) (reflect : V → V) (key : V → K) :
    (pivots : Set V).PairwiseDisjoint (row pivots reflect key) := by
  intro u hu v hv different
  apply Finset.disjoint_left.mpr
  intro p up vp
  obtain ⟨x,_,a⟩ := Finset.mem_image.mp up
  obtain ⟨y,_,b⟩ := Finset.mem_image.mp vp
  exact different ((congrArg Prod.fst a).trans (congrArg Prod.fst b).symm)

private theorem row_count (pivots : Finset V) (reflect : V → V) (key : V → K)
    (closed : ∀ u ∈ pivots, key (reflect u) = key u → reflect u ∈ pivots) (u : V) (inside : u ∈ pivots) :
    (row pivots reflect key u).card =
      (fibre pivots key u).card - 1 -
        (if reflect u ≠ u ∧ key (reflect u) = key u then 1 else 0) := by
  unfold row
  rw [Finset.card_image_of_injective _ (by intro a b eq; exact congrArg Prod.snd eq)]
  have own : u ∈ fibre pivots key u := Finset.mem_filter.mpr ⟨inside,rfl⟩
  have equiv : reflect u ∈ (fibre pivots key u).erase u ↔
      reflect u ≠ u ∧ key (reflect u) = key u := by
    constructor
    · intro member
      obtain ⟨different, inFibre⟩ := Finset.mem_erase.mp member
      exact ⟨different, (Finset.mem_filter.mp inFibre).2⟩
    · rintro ⟨different, keepsKey⟩
      exact Finset.mem_erase.mpr
        ⟨different, Finset.mem_filter.mpr ⟨closed u inside keepsKey, keepsKey⟩⟩
  by_cases duplicate : reflect u ≠ u ∧ key (reflect u) = key u
  · rw [Finset.card_erase_of_mem (equiv.mpr duplicate), Finset.card_erase_of_mem own, ite_eq_left duplicate]
  · rw [Finset.erase_eq_of_notMem (fun h => duplicate (equiv.mp h)),
      Finset.card_erase_of_mem own, ite_eq_right duplicate, Nat.sub_zero]

/-- The reflection-adjusted endpoint relation is counted by one fibre row
per pivot. Each row excludes its own pivot and, when present, the separate
reflection of that pivot. -/
theorem equal_endpoint_count (pivots : Finset V) (reflect : V → V) (key : V → K)
    (closed : ∀ u ∈ pivots, key (reflect u) = key u → reflect u ∈ pivots) :
    (endpointPairs pivots reflect key).card =
      ∑ u ∈ pivots, ((pivots.filter fun v => key v = key u).card - 1 -
        (if reflect u ≠ u ∧ key (reflect u) = key u then 1 else 0)) := by
  rw [decomposes, Finset.card_biUnion (rows_disjoint pivots reflect key)]
  exact Finset.sum_congr rfl fun u hu => row_count pivots reflect key closed u hu

end

section

variable {V K : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq K]

def earlierEndpointPairs (pivots : Finset V) (reflect : V → V) (key : V → K) :
    Finset (V × V) :=
  (endpointPairs pivots reflect key).filter fun p => p.1 < p.2

omit [LinearOrder V] in
private theorem mirrored_membership (pivots : Finset V) (reflect : V → V) (key : V → K)
    (inv : Function.Involutive reflect) (p : V × V) :
    p.swap ∈ endpointPairs pivots reflect key ↔ p ∈ endpointPairs pivots reflect key := by
  rcases p with ⟨u,v⟩
  change (v,u) ∈ endpointPairs pivots reflect key ↔ (u,v) ∈ endpointPairs pivots reflect key
  simp only [endpointPairs, Finset.mem_filter, Finset.mem_product]
  have direction : u ≠ reflect v ↔ v ≠ reflect u := by
    constructor <;> intro notEqual equal
    · exact notEqual (by rw [equal, inv u])
    · exact notEqual (by rw [equal, inv v])
  simp only [direction, ne_comm]
  tauto

/-- Reflection pairs every admissible ordered pair with its reverse. The
lexicographically earlier pairs represent each orbit once. -/
theorem paired_endpoint_count (pivots : Finset V) (reflect : V → V) (key : V → K)
    (inv : Function.Involutive reflect) :
    (endpointPairs pivots reflect key).card = 2 * (earlierEndpointPairs pivots reflect key).card := by
  let earlier := earlierEndpointPairs pivots reflect key
  let later := earlier.image Prod.swap
  have partition : endpointPairs pivots reflect key = earlier ∪ later := by
    ext p
    rw [Finset.mem_union]
    constructor
    · intro member
      by_cases ascending : p.1 < p.2
      · exact Or.inl (Finset.mem_filter.mpr ⟨member,ascending⟩)
      · have different := (Finset.mem_filter.mp member).2.2.1
        have descending : p.2 < p.1 :=
          lt_of_le_of_ne (le_of_not_gt ascending) different
        have earlier_mirror : p.swap ∈ earlier :=
          Finset.mem_filter.mpr ⟨(mirrored_membership pivots reflect key inv p).mpr member,descending⟩
        exact Or.inr (Finset.mem_image.mpr ⟨p.swap,earlier_mirror,Prod.swap_swap p⟩)
    · rintro (before | after)
      · exact (Finset.mem_filter.mp before).1
      · obtain ⟨q, included, rfl⟩ := Finset.mem_image.mp after
        exact (mirrored_membership pivots reflect key inv q).mpr (Finset.mem_filter.mp included).1
  have no_overlap : Disjoint earlier later := by
    apply Finset.disjoint_left.mpr
    intro p before after
    obtain ⟨q, included, rfl⟩ := Finset.mem_image.mp after
    have lt₁ := (Finset.mem_filter.mp included).2
    have lt₂ := (Finset.mem_filter.mp before).2
    exact lt_asymm lt₁ lt₂
  have same_size : later.card = earlier.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  rw [partition, Finset.card_union_of_disjoint no_overlap, same_size, two_mul]

end

section

variable {V K : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq K]

/-- Count the endpoint fibres and remove the two excluded pivots locally
instead of enumerating the admissible ordered endpoint pairs. -/
def countByEndpointFibres (pivots : Finset V) (reflect : V → V) (key : V → K) : ℕ :=
  ∑ u ∈ pivots, ((pivots.filter fun v => key v = key u).card - 1 -
    (if reflect u ≠ u ∧ key (reflect u) = key u then 1 else 0))

/-- Verify a proposed pair of catalogue counts using only the pivot fibres
and the two-orientation relation. -/
def checksEndpointCounts (pivots : Finset V) (reflect : V → V) (key : V → K)
    (ordered paired : ℕ) : Bool :=
  decide (countByEndpointFibres pivots reflect key = ordered ∧ ordered = 2 * paired)

/-- The checker accepts precisely the actual ordered and paired counts for
any reflection-closed finite catalogue. -/
theorem checksEndpointCounts_iff (pivots : Finset V) (reflect : V → V) (key : V → K)
    (closed : ∀ u ∈ pivots, key (reflect u) = key u → reflect u ∈ pivots) (inv : Function.Involutive reflect)
    (ordered paired : ℕ) :
    checksEndpointCounts pivots reflect key ordered paired = true ↔
      (endpointPairs pivots reflect key).card = ordered ∧
      (earlierEndpointPairs pivots reflect key).card = paired := by
  unfold checksEndpointCounts countByEndpointFibres
  rw [decide_eq_true_eq, ← equal_endpoint_count pivots reflect key closed]
  have twice := paired_endpoint_count pivots reflect key inv
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by omega⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by omega⟩

end

section


private def key (u : Vertex) : ℚ := (u.x : ℚ)^2 / (u.sqNorm : ℚ)

private def reflectTarget (p : Vertex × Vertex) : Vertex × Vertex := (p.1, exchangeXY p.2)

private theorem targetInvolution : Function.Involutive reflectTarget := by
  rintro ⟨u,⟨x,y,z⟩⟩
  rfl

private def rayKey (u : Vertex) : ℚ × ℚ :=
  ((u.y : ℚ) / u.x, (u.z : ℚ) / u.x)

set_option maxRecDepth 20000 in
private theorem pivotFacts :
    (pivots.map rayKey).Nodup ∧
      pivots.all (fun u => decide (0 < u.x) &&
        pivots.any (fun v => decide (v = exchangeXY u))) = true := by
  decide +kernel

private theorem exchangeClosed {u : Vertex} (member : u ∈ pivots) : exchangeXY u ∈ pivots :=
  by
    have checks := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp pivotFacts.2 u member)
    obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp checks.2
    exact (of_decide_eq_true heq : v = exchangeXY u) ▸ hv

private theorem x_positive {u : Vertex} (member : u ∈ pivots) : 0 < u.x :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp pivotFacts.2 u member)).1

private theorem norm_positive {u : Vertex} (member : u ∈ pivots) : 0 < u.sqNorm := by
  have h := Nat.mul_pos (x_positive member) (x_positive member)
  change 0 < u.x * u.x + u.y * u.y + u.z * u.z
  omega

private theorem same_ray_iff {u v : Vertex} (hu : u ∈ pivots) (hv : v ∈ pivots) :
    (u.x * v.y = v.x * u.y ∧ u.x * v.z = v.x * u.z ∧ u.y * v.z = v.y * u.z) ↔ u = v := by
  refine ⟨?_, by rintro rfl; simp⟩
  rintro ⟨hy,hz,_⟩
  have up : (u.x : ℚ) ≠ 0 := by exact_mod_cast (x_positive hu).ne'
  have vp : (v.x : ℚ) ≠ 0 := by exact_mod_cast (x_positive hv).ne'
  apply List.inj_on_of_nodup_map pivotFacts.1 hu hv
  apply Prod.ext
  · apply (div_eq_div_iff up vp).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm (u.x) (v.y), Nat.mul_comm (v.x) (u.y)] using hy.symm :
      u.y * v.x = v.y * u.x)
  · apply (div_eq_div_iff up vp).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm (u.x) (v.z), Nat.mul_comm (v.x) (u.z)] using hz.symm :
      u.z * v.x = v.z * u.x)

private theorem norm_exchange (u : Vertex) : (exchangeXY u).sqNorm = u.sqNorm := by
  change u.y * u.y + u.x * u.x + u.z * u.z = u.x * u.x + u.y * u.y + u.z * u.z
  ac_rfl

private theorem exchange_involution : Function.Involutive exchangeXY := by
  rintro ⟨x,y,z⟩
  rfl

private theorem equal_outer_iff {u v : Vertex} (hu : u ∈ pivots) (hv : v ∈ pivots) :
    u.x * u.x * v.sqNorm = v.y * v.y * u.sqNorm ↔ key u = key (exchangeXY v) := by
  have up : (u.sqNorm : ℚ) ≠ 0 := by exact_mod_cast (norm_positive hu).ne'
  have vp : (v.sqNorm : ℚ) ≠ 0 := by exact_mod_cast (norm_positive hv).ne'
  unfold key
  rw [norm_exchange, div_eq_div_iff up vp]
  change _ ↔ (u.x : ℚ)^2 * v.sqNorm = (v.y : ℚ)^2 * u.sqNorm
  simp only [pow_two, ← Nat.cast_mul, Nat.cast_inj]

private theorem distinct_ray_test {u v : Vertex} (hu : u ∈ pivots) (hv : v ∈ pivots) :
    (u.x * v.y == v.x * u.y && u.x * v.z == v.x * u.z && u.y * v.z == v.y * u.z) = false ↔
      u ≠ v := by
  rw [← Bool.not_eq_true]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, same_ray_iff hu hv]

private theorem mem_eligible {u v : Vertex} :
    (u,v) ∈ eligibleSchedules ↔ u ∈ pivots ∧ v ∈ pivots ∧
      u ≠ v ∧ u ≠ exchangeXY v ∧ key u = key (exchangeXY v) := by
  have unfolded : (u,v) ∈ eligibleSchedules ↔ u ∈ pivots ∧ v ∈ pivots ∧
      ((!((u.x * v.y == v.x * u.y) && (u.x * v.z == v.x * u.z) && (u.y * v.z == v.y * u.z))) &&
       (!((u.x * (exchangeXY v).y == (exchangeXY v).x * u.y) &&
          (u.x * (exchangeXY v).z == (exchangeXY v).x * u.z) &&
          (u.y * (exchangeXY v).z == (exchangeXY v).y * u.z))) &&
       (u.x * u.x * v.sqNorm == v.y * v.y * u.sqNorm)) = true := by
    unfold eligibleSchedules
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨a,ha,b,⟨hb,checks⟩,rfl,rfl⟩
      exact ⟨ha,hb,checks⟩
    · rintro ⟨hu,hv,checks⟩
      exact ⟨u,hu,v,⟨hv,checks⟩,rfl,rfl⟩
  rw [unfolded]
  constructor
  · rintro ⟨hu,hv,checks⟩
    have tests := (Bool.and_eq_true _ _).mp checks
    have distinct := (Bool.and_eq_true _ _).mp tests.1
    exact ⟨hu,hv,
      (distinct_ray_test hu hv).mp ((Bool.not_eq_true' _).mp distinct.1),
      (distinct_ray_test hu (exchangeClosed hv)).mp ((Bool.not_eq_true' _).mp distinct.2),
      (equal_outer_iff hu hv).mp (beq_iff_eq.mp tests.2)⟩
  · rintro ⟨hu,hv,huv,hreflect,hkey⟩
    exact ⟨hu,hv,(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr
        ⟨(Bool.not_eq_true' _).mpr ((distinct_ray_test hu hv).mpr huv),
         (Bool.not_eq_true' _).mpr ((distinct_ray_test hu (exchangeClosed hv)).mpr hreflect)⟩,
       beq_iff_eq.mpr ((equal_outer_iff hu hv).mpr hkey)⟩⟩

set_option maxRecDepth 3000 in
/-- Reflecting just the ending pivot converts the original integer arc tests
into equality of normalized rational endpoint keys and two exclusions. -/
private theorem sameCatalogue :
    eligibleSchedules.toFinset.image reflectTarget =
      endpointPairs pivots.toFinset exchangeXY key := by
  ext ⟨u,v⟩
  have invol := exchange_involution v
  have image : (u,v) ∈ eligibleSchedules.toFinset.image reflectTarget ↔
      (u,exchangeXY v) ∈ eligibleSchedules := by
    constructor
    · intro member
      obtain ⟨p,hp,equal⟩ := Finset.mem_image.mp member
      have found := congrArg reflectTarget equal
      rw [targetInvolution p] at found
      have found' : p = (u,exchangeXY v) := found
      exact found' ▸ List.mem_toFinset.mp hp
    · intro member
      exact Finset.mem_image.mpr ⟨(u,exchangeXY v), List.mem_toFinset.mpr member,
        Prod.ext rfl invol⟩
  rw [image, mem_eligible, invol]
  simp only [endpointPairs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
  have mem : exchangeXY v ∈ pivots ↔ v ∈ pivots :=
    ⟨fun h => invol ▸ exchangeClosed h, exchangeClosed⟩
  have ne : u ≠ exchangeXY v ↔ v ≠ exchangeXY u := by
    constructor
    · rintro h rfl
      exact h (exchange_involution u).symm
    · rintro h rfl
      exact h (exchange_involution v).symm
  rw [mem,ne]
  constructor
  · rintro ⟨hu,hv,hreflect,hself,hkey⟩
    exact ⟨⟨hu,hv⟩,hkey,Ne.symm hself,hreflect⟩
  · rintro ⟨⟨hu,hv⟩,hkey,hself,hreflect⟩
    exact ⟨hu,hv,hreflect,Ne.symm hself,hkey⟩


end

section

private def orderKey (v : Vertex) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (v.x, toLex (v.y, v.z))

private theorem orderKey_injective : Function.Injective orderKey := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ eq
  exact congrArg (fun p => Vertex.mk (ofLex p).1 (ofLex (ofLex p).2).1 (ofLex (ofLex p).2).2) eq

private instance vertexOrder : LinearOrder Vertex := LinearOrder.lift' orderKey orderKey_injective

/-- The original schedules whose departure is lexicographically first in their mirror pair. -/
def canonicalSchedules : Finset (Vertex × Vertex) :=
  eligibleSchedules.toFinset.filter fun p => p.1 < (mirrorSchedule p).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem canonical_image :
    canonicalSchedules.image reflectTarget =
      earlierEndpointPairs pivots.toFinset exchangeXY key := by
  unfold earlierEndpointPairs
  have link := congrArg (fun items : Finset (Vertex × Vertex) =>
    items.filter fun p => p.1 < p.2) sameCatalogue
  refine Eq.trans ?_ link
  ext p
  simp only [canonicalSchedules, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨q,⟨inside,early⟩,rfl⟩
    exact ⟨⟨q,inside,rfl⟩,early⟩
  · rintro ⟨⟨q,inside,rfl⟩,early⟩
    exact ⟨q,⟨inside,early⟩,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The pivot-fibre checker accepts the native counts of 60 ordered schedules and 30 pairs. -/
theorem native_check :
    checksEndpointCounts pivots.toFinset exchangeXY key 60 30 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The native depth-three catalogue has 60 distinct schedules and 30 lexicographic
representatives of reflected-reverse pairs. -/
theorem native_counts :
    eligibleSchedules.toFinset.card = 60 ∧ canonicalSchedules.card = 30 := by
  have exchangeClosure : ∀ u ∈ pivots.toFinset,
      key (exchangeXY u) = key u → exchangeXY u ∈ pivots.toFinset :=
    fun _ hu _ => List.mem_toFinset.mpr (exchangeClosed (List.mem_toFinset.mp hu))
  have exchangeInvolution : Function.Involutive exchangeXY := by
    rintro ⟨x,y,z⟩
    rfl
  obtain ⟨oriented,paired⟩ := (checksEndpointCounts_iff pivots.toFinset exchangeXY key
    exchangeClosure exchangeInvolution 60 30).mp native_check
  have first := congrArg Finset.card sameCatalogue
  have second := congrArg Finset.card canonical_image
  have firstImage := Finset.card_image_of_injective eligibleSchedules.toFinset targetInvolution.injective
  have secondImage := Finset.card_image_of_injective canonicalSchedules targetInvolution.injective
  exact ⟨firstImage.symm.trans (first.trans oriented), secondImage.symm.trans (second.trans paired)⟩

end

end D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue

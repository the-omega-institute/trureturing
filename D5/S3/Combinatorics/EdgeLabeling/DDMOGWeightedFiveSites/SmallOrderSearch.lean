/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrderSearch
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrders.five_sites_small_order_profile; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrderSearch.check_small_profiles
   digest: Exhaustive packing and forced-walk checks for the sixteen-active five-site cases. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile

/-! Kernel replay of the five-site packings on the two original label intervals
that can support a sixteen-arc ornament through order seventeen. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites

open Finset
open private sum_lower remove_sum_lower sort_mem_choices sort_map_sum Triple Triple.mk
  Triple.first Triple.second Triple.last pairings pairings_complete signedOrders
  signedOrders_complete weightCode weightCode_or weightCode_shift trace from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile

private theorem sum_upper {B : Finset ℕ} {u d : ℕ} (card : B.card = d)
    (upper : ∀ x ∈ B, x ≤ u) :
    (∑ x ∈ B, x) + d * (d - 1) / 2 ≤ d * u := by
  let R := B.image (u - ·)
  have reflect (x : ℕ) (hx : x ∈ B) : u - x + x = u := by
    have := upper x hx
    omega
  have inj : Set.InjOn (u - ·) B := fun x hx y hy eq => by
    have := reflect x hx
    have := reflect y hy
    change u - x = u - y at eq
    omega
  have cardR : R.card = d := (card_image_of_injOn inj).trans card
  have lo := sum_lower (l := 0) cardR (fun _ _ => Nat.zero_le _)
  have sumR : (∑ x ∈ R, x) + (∑ x ∈ B, x) = d * u := by
    rw [sum_image inj, ← sum_add_distrib, sum_congr rfl reflect]
    simp [card]
  omega


/-- Four triples and a sorted quartet. The first and last quartet labels have the
same weight, opposite to the weight of the middle two labels. -/
private structure Packing where
  triples : List Triple
  quartet : List ℕ
  deriving DecidableEq

private def pairPool17 (n : ℕ) := List.range' (n + 1) (8 + (26 - 4 * n))
private def singletonPool17 (n : ℕ) := List.range' (n + 14 - (26 - 4 * n)) (4 + (26 - 4 * n))

private def quartetBalanced : List ℕ → Bool
  | [a, b, c, d] => a + d == b + c
  | _ => false

private def smallPackings (n : ℕ) : List Packing :=
  let pairSets := ((pairPool17 n).sublistsLen 8).filter (fun xs => xs.sum ≤ 4 * (n + 17) - 6)
  let lastSets := ((singletonPool17 n).sublistsLen 4).filter (fun xs => 8 * n + 36 ≤ xs.sum)
  pairSets.flatMap fun pairs => lastSets.flatMap fun zs =>
    if pairs.sum = zs.sum && !(zs.any pairs.contains) then
      let remaining := (List.range' (n + 1) 17).filter (fun x =>
        !(pairs.contains x || zs.contains x))
      let quartets := (remaining.sublistsLen 4).filter quartetBalanced
      (pairings pairs zs).flatMap fun ts => quartets.map (Packing.mk ts)
    else []

private def tripleEntries : List Triple → List ℤ → List (ℕ × ℤ)
  | t :: ts, s :: ss => [(Triple.first t, s), (Triple.second t, s), (Triple.last t, -s)] ++ tripleEntries ts ss
  | _, _ => []

private def entries (packing : Packing) (signs : List ℤ) (q : ℤ) : List (ℕ × ℤ) :=
  tripleEntries packing.triples signs ++ packing.quartet.zip [q, -q, -q, q]

/-- Store the weights in four-bit fields indexed by their actual labels.
The value zero marks the labels outside the active set. -/
private def weightTable : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (a, s) :: tail => ((8 + s).toNat <<< (4 * a)) ||| weightTable tail

private theorem weightTable_lookup (rows : List (ℕ × ℤ)) (a : ℕ) (s : ℤ)
    (consistent : ∀ r ∈ rows, r.1 = a → r.2 = s)
    (digits : ∀ r ∈ rows, (8 + r.2).toNat < 16) :
    weightCode (weightTable rows) a =
      if a ∈ rows.map Prod.fst then (8 + s).toNat else 0 := by
  induction rows with
  | nil => simp [weightTable, weightCode]
  | cons r tail ih =>
    rcases r with ⟨b, w⟩
    rw [weightTable, weightCode_or, weightCode_shift _ _ _ (digits (b, w) (by simp)),
      ih (fun r hr => consistent r (by simp [hr])) (fun r hr => digits r (by simp [hr]))]
    by_cases same : a = b
    · subst b
      have eq : w = s := consistent (a, w) (by simp) rfl
      simp [eq]
      split <;> simp
    · have memCons : a ∈ ((b, w) :: tail).map Prod.fst ↔ a ∈ tail.map Prod.fst := by
        rw [List.map_cons, List.mem_cons]
        exact or_iff_right same
      rw [ite_eq_right (Ne.symm same)]
      simp only [Nat.zero_or]
      split_ifs <;> simp_all

private def passesWalks (labels : List ℕ) : ℕ → Bool
  | 0 => false
  | packed + 1 =>
    labels.all fun a => labels.any fun b => a != b && trace (packed + 1) 32 a b

private def passesPacking (packing : Packing) (signs : List ℤ) (q : ℤ) : Bool :=
  let rows := entries packing signs q
  passesWalks (rows.map Prod.fst) (weightTable rows)

private def checkPacking (n : ℕ) (packing : Packing) : Bool :=
  let sites := List.range' 1 n
  sites.any fun q =>
    (signedOrders (sites.erase q) 0 4).any fun signs =>
      passesPacking packing signs q || passesPacking packing signs (-(q : ℤ))

private def searchSmall (n : ℕ) : Bool := (smallPackings n).any (checkPacking n)

private theorem passesWalks_of_perm {X : Type} [Nonempty X] (p : Equiv.Perm X)
    (L : X → ℕ) (w : X → ℤ) (rows : List (ℕ × ℤ))
    (injective : Function.Injective L) (fixed : ∀ x, p x ≠ x) (digon : ∀ x, p (p x) ≠ x)
    (bounded : ∀ x, -7 ≤ w x ∧ w x ≤ 7)
    (step : ∀ x : X, w x = (L (p.symm x) : ℤ) - L (p x))
    (exactRows : ∀ a s, (a, s) ∈ rows ↔ ∃ x, L x = a ∧ w x = s) :
    passesWalks (rows.map Prod.fst) (weightTable rows) = true := by
  have hit (a : ℕ) : a ∈ rows.map Prod.fst ↔ ∃ x, L x = a := by
    constructor
    · rintro ha
      obtain ⟨⟨b, s⟩, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, hx, _⟩ := (exactRows b s).mp hr
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact List.mem_map.mpr ⟨_, (exactRows (L x) (w x)).mpr ⟨x, rfl, rfl⟩, rfl⟩
  have lookup (x : X) : weightCode (weightTable rows) (L x) = (8 + w x).toNat := by
    rw [weightTable_lookup, ite_eq_left ((hit _).mpr ⟨x, rfl⟩)]
    · rintro ⟨a, s⟩ hr ha
      obtain ⟨y, hy, hs⟩ := (exactRows a s).mp hr
      have eq : y = x := injective (hy.trans ha)
      simpa [eq] using hs.symm
    · rintro ⟨a, s⟩ hr
      obtain ⟨y, _, rfl⟩ := (exactRows a s).mp hr
      have := bounded y
      simp only
      omega
  have nonzero : weightTable rows ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have h := lookup x
    have := bounded x
    intro eq
    simp [eq, weightCode] at h
    omega
  have walks (fuel : ℕ) (x : X) : trace (weightTable rows) fuel (L x) (L (p x)) = true := by
    induction fuel generalizing x with
    | zero => rfl
    | succ m ih =>
      have recurrence := step (p x)
      rw [p.symm_apply_apply] at recurrence
      have h₁ := bounded (p x)
      have h₂ := bounded (p (p x))
      have next : L x + 8 - (8 + w (p x)).toNat = L (p (p x)) := by omega
      have digit : (8 + w (p (p x))).toNat ≠ 0 := by omega
      have noLoop : L (p (p x)) ≠ L (p x) := fun e => fixed (p x) (injective e)
      have noDigon : L (p (p x)) ≠ L x := fun e => digon x (injective e)
      simp [trace, lookup, next, digit, noLoop, noDigon, ih]
  have test :
      (rows.map Prod.fst).all (fun a => (rows.map Prod.fst).any
        (fun b => a != b && trace (weightTable rows) 32 a b)) = true := by
    simp only [List.all_eq_true, List.any_eq_true, hit, Bool.and_eq_true, bne_iff_ne]
    rintro a ⟨x, rfl⟩
    exact ⟨L (p x), ⟨p x, rfl⟩, fun e => fixed x (injective e.symm), walks 32 x⟩
  cases h : weightTable rows with
  | zero => exact (nonzero h).elim
  | succ m => simpa only [h, passesWalks] using test

-- Four triples and a quartet occupy sixteen five-bit labels in each row.
private def decodeSmall (code : ℕ) : Packing :=
  let digit (i : ℕ) := (code / 32 ^ i) % 32
  ⟨(List.range 4).map (fun i => Triple.mk (digit (3 * i)) (digit (3 * i + 1)) (digit (3 * i + 2))),
    (List.range 4).map (fun i => digit (12 + i))⟩

private abbrev RejectedSmall (n : ℕ) :=
  {code : ℕ // checkPacking n (decodeSmall code) = false}

private theorem reject_small (n : ℕ) (cases : List (RejectedSmall n))
    (coverage : smallPackings n = cases.map (fun c => decodeSmall c.val)) :
    searchSmall n = false := by
  rw [searchSmall, coverage]
  apply List.any_eq_false.mpr
  intro t ht
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
  simp [c.property]

private theorem four_triple_pools {A B : Finset ℕ} {n k : ℕ}
    (ca : A.card = 8) (cb : B.card = 4) (base : 5 ≤ n) (small : k ≤ 17)
    (lo : ∀ a ∈ A, n + 1 ≤ a) (hi : ∀ b ∈ B, b ≤ n + k)
    (same : (∑ a ∈ A, a) = ∑ b ∈ B, b) :
    (n = 5 ∨ n = 6) ∧ 8 * n + 36 ≤ (∑ b ∈ B, b) ∧
      (∑ a ∈ A, a) ≤ 4 * (n + 17) - 6 ∧
      (∀ a ∈ A, a ∈ pairPool17 n) ∧ (∀ b ∈ B, b ∈ singletonPool17 n) := by
  have up (b : ℕ) (hb : b ∈ B) : b ≤ n + 17 := (hi b hb).trans (by omega)
  have low := sum_lower ca lo
  have high := sum_upper cb up
  norm_num [Nat.mul_add] at low high
  have profiles : n = 5 ∨ n = 6 := by omega
  refine ⟨profiles, by omega, by omega, ?_, ?_⟩
  · intro a ha
    have h := remove_sum_lower (d := 7) ca lo ha
    have := lo a ha
    rw [pairPool17, List.mem_range'_1]
    rcases profiles with rfl | rfl <;> norm_num [Nat.mul_add] at * <;> omega
  · intro b hb
    have h := sum_upper (B := B.erase b) (d := 3)
      (by simp [card_erase_of_mem hb, cb]) (fun x hx => up x (mem_of_mem_erase hx))
    rw [← add_sum_erase B (fun x => x) hb] at same
    have := up b hb
    rw [singletonPool17, List.mem_range'_1]
    rcases profiles with rfl | rfl <;> norm_num [Nat.mul_add] at * <;> omega

private theorem smallPackings_complete {n : ℕ} {A B : Finset ℕ}
    (ca : A.card = 8) (cb : B.card = 4)
    (smallA : ∀ a ∈ A, a ∈ pairPool17 n) (smallB : ∀ b ∈ B, b ∈ singletonPool17 n)
    (low : 8 * n + 36 ≤ (∑ b ∈ B, b)) (high : (∑ a ∈ A, a) ≤ 4 * (n + 17) - 6)
    (same : (∑ a ∈ A, a) = ∑ b ∈ B, b) (separate : Disjoint A B)
    (first second : ℕ → ℕ)
    (distinct : (B.sort.flatMap fun z => [first z, second z]).Nodup)
    (ordered : ∀ z ∈ B, first z < second z)
    (balance : ∀ z ∈ B, first z + second z = z)
    (within : ∀ z ∈ B, first z ∈ A ∧ second z ∈ A)
    (quartet : List ℕ) (qs : quartet.SortedLE) (qd : quartet.Nodup)
    (ql : quartet.length = 4) (qb : quartetBalanced quartet = true)
    (qmem : ∀ x ∈ quartet, x ∈ List.range' (n + 1) 17 ∧ x ∉ A ∧ x ∉ B) :
    Packing.mk (B.sort.map fun z => Triple.mk (first z) (second z) z) quartet ∈ smallPackings n := by
  let pairs := A.sort
  let zs := B.sort
  have ha : pairs ∈ (pairPool17 n).sublistsLen 8 := sort_mem_choices ca smallA
  have hb : zs ∈ (singletonPool17 n).sublistsLen 4 := sort_mem_choices cb smallB
  have haSum : pairs.sum = ∑ a ∈ A, a := by simpa [pairs] using sort_map_sum A id
  have hbSum : zs.sum = ∑ b ∈ B, b := by simpa [zs] using sort_map_sum B id
  have hz {z : ℕ} : z ∈ zs ↔ z ∈ B := Finset.mem_sort _
  have hx {x : ℕ} : x ∈ pairs ↔ x ∈ A := Finset.mem_sort _
  have eq : pairs.sum = zs.sum := by omega
  have sep : zs.any pairs.contains = false := by
    rw [List.any_eq_false]
    intro z hz'
    simp only [List.contains_iff_mem, hx]
    exact fun h => Finset.disjoint_left.mp separate h (hz.mp hz')
  have memPairings : (zs.map fun z => Triple.mk (first z) (second z) z) ∈ pairings pairs zs :=
    pairings_complete first second zs pairs distinct (fun z h => ordered z (hz.mp h))
      (fun z h => balance z (hz.mp h))
      (fun z h => ⟨hx.mpr (within z (hz.mp h)).1, hx.mpr (within z (hz.mp h)).2⟩)
  let remaining := (List.range' (n + 1) 17).filter (fun x =>
    !(pairs.contains x || zs.contains x))
  have qr : quartet ∈ remaining.sublistsLen 4 := by
    apply List.mem_sublistsLen.mpr
    refine ⟨List.sublist_of_subperm_of_sortedLE (List.subperm_of_subset qd ?_) qs ?_, ql⟩
    · intro a h
      obtain ⟨hr, hna, hnb⟩ := qmem a h
      simp [remaining, hr, hx, hz, hna, hnb]
    · exact List.sortedLE_iff_pairwise.mpr
        ((List.sortedLE_iff_pairwise.mp (List.sortedLE_range' _ _ _)).sublist List.filter_sublist)
  simp only [smallPackings, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  refine ⟨pairs, ⟨ha, by omega⟩, zs, ⟨hb, by omega⟩, ?_⟩
  simp only [eq, sep, decide_true, Bool.not_false, Bool.and_self, ite_true, List.mem_flatMap,
    List.mem_map, List.mem_filter]
  exact ⟨_, memPairings, quartet, ⟨qr, qb⟩, rfl⟩

private theorem search_accepts {n : ℕ} {packing : Packing}
    (hp : packing ∈ smallPackings n) (weights : List ℤ) (q : ℤ)
    (count : weights.length = 4) (total : weights.sum = 0)
    (distinct : (weights.map Int.natAbs).Nodup)
    (site : q.natAbs ∈ List.range' 1 n)
    (available : ∀ w ∈ weights, w.natAbs ∈ (List.range' 1 n).erase q.natAbs)
    (passes : passesPacking packing weights q = true) :
    searchSmall n = true := by
  have signs := signedOrders_complete weights ((List.range' 1 n).erase q.natAbs)
    distinct available
  rw [count, total] at signs
  rw [searchSmall, List.any_eq_true]
  refine ⟨packing, hp, List.any_eq_true.mpr ⟨q.natAbs, site,
    List.any_eq_true.mpr ⟨weights, signs, ?_⟩⟩⟩
  rw [Bool.or_eq_true]
  obtain eq | eq := Int.natAbs_eq q
  · exact Or.inl ((congrArg (fun s => passesPacking packing weights s = true) eq).mp passes)
  · exact Or.inr ((congrArg (fun s => passesPacking packing weights s = true) eq).mp passes)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private def packings5 : List (RejectedSmall 5) :=
  [⟨0x9460fb315571e8b4cda6, by decide +kernel⟩, ⟨0x9460fb35355aa8e34d87, by decide +kernel⟩,
    ⟨0x945eeb40d56a28b4cd87, by decide +kernel⟩, ⟨0x945eeb40d56268d3cd68, by decide +kernel⟩,
    ⟨0x9c60eb3cf56a28b4c986, by decide +kernel⟩, ⟨0x9c60eb353579a8c44967, by decide +kernel⟩,
    ⟨0x9ca0fb39156268d3c566, by decide +kernel⟩, ⟨0x9ca0fb353571e8c44566, by decide +kernel⟩,
    ⟨0x9458bb3cf56a28e34d49, by decide +kernel⟩, ⟨0x8c18bb3cf56a28e34d49, by decide +kernel⟩,
    ⟨0x9458bb391579a8d3cd49, by decide +kernel⟩, ⟨0x8c18bb391579a8d3cd49, by decide +kernel⟩,
    ⟨0x8bdabb40d571e8c44d49, by decide +kernel⟩, ⟨0x9c5abb3cf56268e34948, by decide +kernel⟩,
    ⟨0xa45cbb3cf56a26a4c986, by decide +kernel⟩, ⟨0xa45cbb3cf56266d34948, by decide +kernel⟩,
    ⟨0xa45cbb353579a6c3c948, by decide +kernel⟩, ⟨0x9c1cbb353579a8c44547, by decide +kernel⟩,
    ⟨0x9c1cbb315579a8d3c528, by decide +kernel⟩, ⟨0xac5ebb391469e6a4c986, by decide +kernel⟩,
    ⟨0xac5ebb353471a6c3c948, by decide +kernel⟩, ⟨0xa41ebb39156266d34547, by decide +kernel⟩,
    ⟨0xa41ebb315571e6d34528, by decide +kernel⟩, ⟨0x9c5edb40d571e8b4c948, by decide +kernel⟩,
    ⟨0xa460db391579a6a4c967, by decide +kernel⟩, ⟨0x8c1acb391579a6a4c967, by decide +kernel⟩,
    ⟨0x9c9acb391579a8b4c547, by decide +kernel⟩, ⟨0x9c9acb3cf55aa8e34528, by decide +kernel⟩,
    ⟨0xa45ecb40d56a26a4c967, by decide +kernel⟩, ⟨0x8bdccb40d56a26a4c967, by decide +kernel⟩,
    ⟨0x9c9eeb40d56a28b4c547, by decide +kernel⟩, ⟨0x9c9eeb40d55aa8d3c528, by decide +kernel⟩,
    ⟨0xac60cb3cf45a66d34948, by decide +kernel⟩, ⟨0xa4a0eb3cf56a26a4c566, by decide +kernel⟩,
    ⟨0xa49ccb3cf56a26a4c566, by decide +kernel⟩, ⟨0x941ccb3cf56a26a4c566, by decide +kernel⟩,
    ⟨0xa4a0eb353579a6b44547, by decide +kernel⟩, ⟨0xa49ccb353579a6b44547, by decide +kernel⟩,
    ⟨0x941ccb353579a6b44547, by decide +kernel⟩, ⟨0xa4a0eb3cf55aa6d34528, by decide +kernel⟩,
    ⟨0xa49ccb3cf55aa6d34528, by decide +kernel⟩, ⟨0x941ccb3cf55aa6d34528, by decide +kernel⟩,
    ⟨0x9c5ccb3cf56a28b4c146, by decide +kernel⟩, ⟨0xac9ecb391469e6a4c566, by decide +kernel⟩,
    ⟨0xac9ecb39145a66d34547, by decide +kernel⟩, ⟨0xac9ecb353471a6b44547, by decide +kernel⟩,
    ⟨0xa4e0fb353571e4a44566, by decide +kernel⟩, ⟨0x9c1ecb353571e4a44566, by decide +kernel⟩,
    ⟨0xa4a2fb353571e6b44146, by decide +kernel⟩, ⟨0xa45ecb353571e6b44146, by decide +kernel⟩,
    ⟨0xa4a2fb39155aa6d34127, by decide +kernel⟩, ⟨0xa45ecb39155aa6d34127, by decide +kernel⟩,
    ⟨0x9ca30b39155aa8d3bd26, by decide +kernel⟩, ⟨0x9ca30b35355aa8e33d07, by decide +kernel⟩,
    ⟨0xa49edb40d56266b44547, by decide +kernel⟩, ⟨0xa49edb40d55aa6c3c528, by decide +kernel⟩,
    ⟨0x8c1cdabcd46226a4c967, by decide +kernel⟩, ⟨0x8c1cdabcd45a66c3c948, by decide +kernel⟩,
    ⟨0xaca0db3cf46226a4c566, by decide +kernel⟩, ⟨0xa4dcdb3cf56264a44566, by decide +kernel⟩,
    ⟨0xa4dcdb3cf55aa4c34528, by decide +kernel⟩, ⟨0xa4dcdb315579a4b3c528, by decide +kernel⟩,
    ⟨0x945cdb3cf56266b44146, by decide +kernel⟩, ⟨0x945cdb315579a6b44127, by decide +kernel⟩,
    ⟨0x941edab8f46226a4c566, by decide +kernel⟩, ⟨0x941edab13471a6b44547, by decide +kernel⟩,
    ⟨0x941edaad5471a6c3c528, by decide +kernel⟩, ⟨0xacdedb39145a64c34547, by decide +kernel⟩,
    ⟨0xacdedb315471a4b3c528, by decide +kernel⟩, ⟨0x9c5edb39156264b3c146, by decide +kernel⟩,
    ⟨0x9c5edb39155aa4c34127, by decide +kernel⟩, ⟨0xa460db39155aa6c3bd26, by decide +kernel⟩,
    ⟨0xa460db315571e6b43d26, by decide +kernel⟩, ⟨0xad20fb353361e4a44566, by decide +kernel⟩,
    ⟨0xad1eeb353361e4a44566, by decide +kernel⟩, ⟨0xad20fb35335a24c34547, by decide +kernel⟩,
    ⟨0xad1eeb35335a24c34547, by decide +kernel⟩, ⟨0xad20fb315369a4b3c528, by decide +kernel⟩,
    ⟨0xad1eeb315369a4b3c528, by decide +kernel⟩, ⟨0x945eeab5145a66c3c146, by decide +kernel⟩,
    ⟨0x945eeab13469e6b44146, by decide +kernel⟩, ⟨0x945eeaad546226d34127, by decide +kernel⟩,
    ⟨0xace2fb35346224b3c146, by decide +kernel⟩, ⟨0xa4deeb31556a22b34127, by decide +kernel⟩,
    ⟨0x9c9eeb31556a22b34127, by decide +kernel⟩, ⟨0xaca2eb315469e6b43d26, by decide +kernel⟩,
    ⟨0xaca2eb31545a66d33d07, by decide +kernel⟩, ⟨0xa4e30b31556a24b3bd26, by decide +kernel⟩,
    ⟨0x9c60eb31556a24b3bd26, by decide +kernel⟩, ⟨0xa4e30b35355aa4c33d07, by decide +kernel⟩,
    ⟨0x9c60eb35355aa4c33d07, by decide +kernel⟩, ⟨0xa4a2fb35355aa6c3b906, by decide +kernel⟩,
    ⟨0x9460fb35355aa6c3b906, by decide +kernel⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem check5 : searchSmall 5 = false :=
  reject_small 5 packings5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private def packings6 : List (RejectedSmall 6) :=
  [⟨0x9ca30bb93679eab55188, by decide +kernel⟩, ⟨0x9ca30bbd1662aae3d169, by decide +kernel⟩,
    ⟨0x9c9eebc0f66a6ab55188, by decide +kernel⟩, ⟨0x945eebc0f66a6ab55188, by decide +kernel⟩,
    ⟨0x9c9eebc0f662aad45169, by decide +kernel⟩, ⟨0x945eebc0f662aad45169, by decide +kernel⟩,
    ⟨0xa4a0ebbd166a6ab54d87, by decide +kernel⟩, ⟨0xa4a0ebb55679eac4cd68, by decide +kernel⟩,
    ⟨0xa4a0ebb17679ead44d49, by decide +kernel⟩, ⟨0x9460fbb5567228b4cd87, by decide +kernel⟩,
    ⟨0x9460fbb93662a8d3cd68, by decide +kernel⟩, ⟨0x9460fbb1767228d3cd49, by decide +kernel⟩,
    ⟨0xa4e30bb93662aad44967, by decide +kernel⟩, ⟨0xa4e0fbb93662aad44967, by decide +kernel⟩,
    ⟨0xa4e30bb556722ac4c967, by decide +kernel⟩, ⟨0xa4e0fbb556722ac4c967, by decide +kernel⟩,
    ⟨0xa4e30bb1766a6ae3c948, by decide +kernel⟩, ⟨0xa4e0fbb1766a6ae3c948, by decide +kernel⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem check6 : searchSmall 6 = false :=
  reject_small 6 packings6 (by decide +kernel)

private theorem check_small_profiles : searchSmall 5 = false ∧ searchSmall 6 = false :=
  ⟨check5, check6⟩


private theorem tripleEntries_map (zs : List ℕ) (first second : ℕ → ℕ) (sign : ℕ → ℤ) :
    tripleEntries (zs.map fun z => Triple.mk (first z) (second z) z) (zs.map sign) =
      zs.flatMap fun z => [(first z, sign z), (second z, sign z), (z, -sign z)] := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, tripleEntries, List.flatMap_cons, ih]


end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites

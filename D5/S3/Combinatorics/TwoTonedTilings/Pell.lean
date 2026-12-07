/- GID: D5/S3/Combinatorics/TwoTonedTilings/Pell
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TwoTonedTilings/Pell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-toned tiling sum counts Pell words of the shifted index. -/

import D5.S3.Combinatorics.TwoTonedTilings.Carrier
import D5.S1.Recurrence.PellCompanionGcd

/-! A bijection for the corrected form of Davis and Simay, Proposition 3.45. -/

namespace D5.S3.Combinatorics.TwoTonedTilings.Pell

open D5.S1.Recurrence.PellCompanionGcd (P)


/-- Mark the end of each white tile with `true`, and append the free tail in
`false`. With zero free tail the word is empty or ends in `true`. -/
def bits : White → Nat → List Bool
  | [], tail => List.replicate tail false
  | a :: ws, tail => List.replicate a false ++ (true :: bits ws tail)

private def prependFalse : White × Nat → White × Nat
  | ([], tail) => ([], tail + 1)
  | (a :: ws, tail) => ((a + 1) :: ws, tail)

private def prependTrue (x : White × Nat) : White × Nat := (0 :: x.1, x.2)

/-- Read the white tile ends and the free tail. -/
def readBits : List Bool → White × Nat
  | [] => ([], 0)
  | false :: bs => prependFalse (readBits bs)
  | true :: bs => prependTrue (readBits bs)

private def writeBits (x : White × Nat) : List Bool := bits x.1 x.2

@[simp] private theorem writeBits_prependFalse (x : White × Nat) :
    writeBits (prependFalse x) = false :: writeBits x := by
  rcases x with ⟨_ | ⟨a, ws⟩, tail⟩ <;>
    simp [writeBits, prependFalse, bits, List.replicate_succ]

@[simp] private theorem writeBits_prependTrue (x : White × Nat) :
    writeBits (prependTrue x) = true :: writeBits x := rfl

@[simp] private theorem writeBits_readBits (bs : List Bool) : writeBits (readBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [readBits, ih]

private theorem readBits_replicate (a : Nat) (bs : List Bool) :
    readBits (List.replicate a false ++ bs) = (prependFalse^[a]) (readBits bs) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, readBits, ih, Function.iterate_succ_apply']

private theorem prependFalse_iter_nil (a : Nat) :
    (prependFalse^[a]) ([], 0) = ([], a) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [Function.iterate_succ_apply', ih, prependFalse]

private theorem prependFalse_iter_cons (k a : Nat) (ws : White) (tail : Nat) :
    (prependFalse^[k]) (a :: ws, tail) = ((a + k) :: ws, tail) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, prependFalse, Nat.add_assoc]

@[simp] private theorem readBits_writeBits (x : White × Nat) :
    readBits (writeBits x) = x := by
  rcases x with ⟨ws, tail⟩
  change readBits (bits ws tail) = (ws, tail)
  induction ws with
  | nil =>
    simpa only [bits, List.append_nil, readBits] using
      (readBits_replicate tail []).trans (prependFalse_iter_nil tail)
  | cons a ws ih =>
    simp [bits, readBits_replicate, readBits, ih, prependTrue, prependFalse_iter_cons]

/-- A composition with a free tail corresponds to an arbitrary binary word. -/
def binaryEquiv : (White × Nat) ≃ List Bool where
  toFun := writeBits
  invFun := readBits
  left_inv := readBits_writeBits
  right_inv := writeBits_readBits

@[simp] theorem bits_length (ws : White) (tail : Nat) :
    (bits ws tail).length = whiteLength ws + tail := by
  induction ws with
  | nil => simp [bits, whiteLength]
  | cons a ws ih => simp [bits, whiteLength_cons, ih]; omega

@[simp] private theorem binaryEquiv_length (x : White × Nat) :
    (binaryEquiv x).length = whiteLength x.1 + x.2 :=
  bits_length x.1 x.2

/-- Two white blocks supply either a domino-free word or the two binary blocks
on either side of one domino. When both compositions are nonempty, each supplies
one cell of the domino. -/
def pack : White × White → List Bool × Option (List Bool)
  | ([], ws) => (bits ws 0, none)
  | (a :: ws, []) => (bits ws (a + 1), none)
  | (a :: ws, b :: zs) => (bits ws a, some (bits zs b))

private def unpack : List Bool × Option (List Bool) → White × White
  | (bs, none) =>
      match readBits bs with
      | (ws, 0) => ([], ws)
      | (ws, a + 1) => (a :: ws, [])
  | (bs, some cs) =>
      let (ws, a) := readBits bs
      let (zs, b) := readBits cs
      (a :: ws, b :: zs)

@[simp] private theorem readBits_bits (ws : White) (tail : Nat) :
    readBits (bits ws tail) = (ws, tail) := readBits_writeBits (ws, tail)

private theorem bits_readBits (bs : List Bool) :
    bits (readBits bs).1 (readBits bs).2 = bs := writeBits_readBits bs

/-- Pack and unpack are mutually inverse, including when either composition is empty. -/
def pairEquiv : (White × White) ≃ List Bool × Option (List Bool) where
  toFun := pack
  invFun := unpack
  left_inv := by
    rintro ⟨_ | ⟨a, ws⟩, _ | ⟨b, zs⟩⟩ <;> simp [pack, unpack]
  right_inv := by
    rintro ⟨bs, _ | cs⟩
    · have h := bits_readBits bs
      rcases hbs : readBits bs with ⟨ws, _ | tail⟩ <;> simpa [pack, unpack, hbs] using h
    · have hb := bits_readBits bs
      have hc := bits_readBits cs
      rcases hbs : readBits bs with ⟨ws, a⟩
      rcases hcs : readBits cs with ⟨zs, b⟩
      simp_all [pack, unpack]

private def optionalBlockWeight (x : Option (List Bool)) : Nat :=
  x.elim 0 (fun bs => 2 + bs.length)

private theorem pairEquiv_weight (x : White × White) :
    (pairEquiv x).1.length + optionalBlockWeight (pairEquiv x).2 =
      whiteLength x.1 + whiteLength x.2 := by
  rcases x with ⟨_ | ⟨a, ws⟩, _ | ⟨b, zs⟩⟩ <;>
    simp [pairEquiv, pack, optionalBlockWeight, whiteLength] <;> omega

private def doubleList : List (α × α) → List α
  | [] => []
  | (a, b) :: pairs => a :: b :: doubleList pairs

private def pairList : List α → Option α × List (α × α)
  | [] => (none, [])
  | [a] => (some a, [])
  | a :: b :: xs =>
    match pairList xs with
    | (none, pairs) => (none, (a, b) :: pairs)
    | (some c, pairs) => (some a, (b, c) :: pairs)

private def optionalCons (first : Option α) (rest : List α) : List α :=
  first.elim rest (· :: rest)

private theorem pairList_doubleList (pairs : List (α × α)) :
    pairList (doubleList pairs) = (none, pairs) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,b⟩; simp [doubleList, pairList, ih]

private theorem pairList_cons_doubleList (a : α) (pairs : List (α × α)) :
    pairList (a :: doubleList pairs) = (some a, pairs) := by
  induction pairs generalizing a with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨b,c⟩; simp [doubleList, pairList, ih]

private theorem optionalCons_pairList : ∀ xs : List α,
    optionalCons (pairList xs).1 (doubleList (pairList xs).2) = xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    have ih := optionalCons_pairList xs
    rcases h : pairList xs with ⟨_ | c, ps⟩ <;>
      simp_all [pairList, doubleList, optionalCons]

private theorem length_doubleList (pairs : List (α × α)) :
    (doubleList pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [doubleList, ih]
    omega

private theorem mass_doubleList (weight : α → Nat) (pairs : List (α × α)) :
    mass weight (doubleList pairs) = mass (fun p => weight p.1 + weight p.2) pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [doubleList, ih, Nat.add_assoc]

/-- The two initial white compositions and pairs of further compositions, each
accompanied by the excess length of one required trailing white tile. -/
abbrev Grouped := (White × White) × List ((White × Nat) × (White × Nat))

private def blockWeight (x : White × Nat) : Nat := 2 + (whiteLength x.1 + x.2)

/-- Length after converting both red/required-white pairs in each group to dominoes. -/
def groupedWeight (x : Grouped) : Nat :=
  whiteLength x.1.1 + whiteLength x.1.2 + mass blockWeight (doubleList x.2)

private def wordWeight : Option Bool → Nat := separatedWeight (fun _ => 1) 2

/-- A Pell word is a list of two colors of monomer and uncolored dominoes.
The length is measured in cells. -/
def PellWord (n : Nat) := {xs : List (Option Bool) // mass wordWeight xs = n}

private def writeSections (x : Grouped) : Sections Bool :=
  let (bs, first) := pairEquiv x.1
  (bs, optionalCons first ((doubleList x.2).map binaryEquiv))

private def readSections (x : Sections Bool) : Grouped :=
  let (first, pairs) := pairList x.2
  (pairEquiv.symm (x.1, first),
    pairs.map fun p => (binaryEquiv.symm p.1, binaryEquiv.symm p.2))

private theorem map_doubleList (f : α → β) (pairs : List (α × α)) :
    (doubleList pairs).map f = doubleList (pairs.map fun p => (f p.1, f p.2)) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [doubleList, ih]

private def groupedSections : Grouped ≃ Sections Bool where
  toFun := writeSections
  invFun := readSections
  left_inv := by
    rintro ⟨x, pairs⟩
    cases h : pairEquiv x with
    | mk bs first =>
      have hx : pairEquiv.symm (bs, first) = x := by rw [← h]; simp
      cases first <;>
        simp [writeSections, readSections, h, hx, optionalCons, map_doubleList,
          pairList_doubleList, pairList_cons_doubleList, List.map_map, Function.comp_def]
  right_inv := by
    rintro ⟨bs, rest⟩
    have h := optionalCons_pairList rest
    rcases hp : pairList rest with ⟨first, pairs⟩
    simp_all [writeSections, readSections, ← map_doubleList, List.map_map, Function.comp_def]

private def writePell : Grouped ≃ List (Option Bool) :=
  groupedSections.trans (sectionsEquiv Bool)

private theorem writePell_weight (x : Grouped) :
    mass wordWeight (writePell x) = groupedWeight x := by
  have h := pairEquiv_weight x.1
  rcases hp : pairEquiv x.1 with ⟨bs, first⟩
  simp only [hp] at h
  change mass wordWeight (join (writeSections x).1 (writeSections x).2) = _
  rw [wordWeight, join_mass]
  simp only [writeSections, hp, mass_one, groupedWeight]
  have hm : mass (fun xs : List Bool => 2 + xs.length) ((doubleList x.2).map binaryEquiv) =
      mass blockWeight (doubleList x.2) := by
    rw [mass_map]
    congr 1
    funext p
    change 2 + (binaryEquiv p).length = blockWeight p
    rw [binaryEquiv_length, blockWeight]
  cases first <;> simp [optionalCons, optionalBlockWeight, hm] at h ⊢ <;> omega

/-- The encoding and reconstruction preserve the total number of cells. -/
def groupedPellEquiv (n : Nat) : {x : Grouped // groupedWeight x = n} ≃ PellWord n :=
  writePell.subtypeEquiv fun x => by rw [writePell_weight]
private def fromGrouped (x : Grouped) : List (Option Nat) :=
  let bs := (doubleList x.2).unzip
  join x.1.1 (x.1.2 :: bs.1) ++ bs.2.map some

private theorem sum_zip_mass (weight : α → Nat) (xs : List α) (ys : List Nat)
    (h : xs.length = ys.length) :
    mass (fun p : α × Nat => weight p.1 + p.2) (xs.zip ys) = mass weight xs + ys.sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih ys h]
      omega

private theorem groupedLength (x : Grouped) :
    mass tileWeight (fromGrouped x) = groupedWeight x + 1 := by
  rcases x with ⟨⟨first, second⟩, pairs⟩
  let bs := doubleList pairs
  have hzip := sum_zip_mass (fun ws => 1 + whiteLength ws) bs.unzip.1 bs.unzip.2
    (by simp)
  rw [List.zip_unzip] at hzip
  change mass tileWeight (join first (second :: bs.unzip.1) ++ bs.unzip.2.map some) =
    whiteLength first + whiteLength second + mass blockWeight bs + 1
  rw [length_append_tail, tileWeight, join_mass, mass_succ, mass_cons]
  have hblock : mass blockWeight bs =
      bs.length + mass (fun p : White × Nat => (1 + whiteLength p.1) + p.2) bs := by
    induction bs with
    | nil => rfl
    | cons p bs ih => simp [blockWeight, ih]; omega
  have htail : bs.unzip.2.length = bs.length := by simp
  rw [hblock, hzip, htail]
  change whiteLength first + (1 + whiteLength second +
    mass (fun ws => 1 + whiteLength ws) bs.unzip.1) + (bs.length + bs.unzip.2.sum) = _
  omega

private theorem fromGrouped_reds (x : Grouped) :
    redCount (fromGrouped x) = 2 * x.2.length + 1 := by
  rw [fromGrouped, redCount_append, reds_join]
  simp [length_doubleList]

private theorem fromGrouped_suffix (x : Grouped) :
    hasWhiteSuffix (2 * x.2.length) (fromGrouped x) := by
  exact ⟨_, _, by simp [length_doubleList], rfl⟩

/-- The literal domain of the sum, indexed only by feasible values of `i`. -/
def Summands (n : Nat) :=
  Σ i : Fin (n / 4 + 1), Tiling (2 * (i : Nat)) (2 * (i : Nat) + 1) (n - 4 * (i : Nat))

private theorem groupedWeight_bound (x : Grouped) : 4 * x.2.length ≤ groupedWeight x := by
  have h : ∀ bs : List (White × Nat), 2 * bs.length ≤ mass blockWeight bs := by
    intro bs
    induction bs with
    | nil => simp
    | cons p bs ih => simp [blockWeight]; omega
  have hb := h (doubleList x.2)
  rw [length_doubleList] at hb
  simp only [groupedWeight]
  omega

private def recoverTiling {n : Nat} (x : {x : Grouped // groupedWeight x = n}) :
    Summands n := by
  have hle := groupedWeight_bound x.val
  rw [x.property] at hle
  have hidx : x.val.2.length < n / 4 + 1 := by omega
  refine ⟨⟨x.val.2.length, hidx⟩, ⟨fromGrouped x.val, fromGrouped_reds x.val, ?_,
    fromGrouped_suffix x.val⟩⟩
  rw [groupedLength, x.property]
  omega

private def toGrouped (s : Nat) (xs : List (Option Nat)) : Grouped :=
  let (start, tail) := cutSuffix s xs
  let (first, rest) := split start
  ((first, rest.headD []), (pairList (rest.tail.zip tail)).2)

private theorem toGrouped_fromGrouped (x : Grouped) :
    toGrouped (2 * x.2.length) (fromGrouped x) = x := by
  rcases x with ⟨⟨first, second⟩, pairs⟩
  have hs : (doubleList pairs).unzip.2.length = 2 * pairs.length := by
    simp [length_doubleList]
  rw [← hs]
  simp only [toGrouped, fromGrouped, cutSuffix_append, split_join,
    List.headD_cons, List.tail_cons, List.zip_unzip, pairList_doubleList]

private theorem toGrouped_spec {i : Nat} {xs : List (Option Nat)}
    (hr : redCount xs = 2 * i + 1) (hs : hasWhiteSuffix (2 * i) xs) :
    fromGrouped (toGrouped (2 * i) xs) = xs ∧ (toGrouped (2 * i) xs).2.length = i := by
  obtain ⟨start, tail, htail, rfl⟩ := hs
  rw [redCount_append] at hr
  have hc : cutSuffix (2 * i) (start ++ tail.map some) = (start, tail) := by
    rw [← htail, cutSuffix_append]
  have he := join_split start
  rcases hsplit : split start with ⟨first, rest⟩
  rw [hsplit] at he
  rw [← he, reds_join] at hr
  cases rest with
  | nil => simp at hr
  | cons second rest =>
    change rest.length + 1 = 2 * i + 1 at hr
    have hlen : rest.length = tail.length := by omega
    let bs := rest.zip tail
    rcases hp : pairList bs with ⟨odd, pairs⟩
    have hu := optionalCons_pairList bs
    rw [hp] at hu
    have hbs : bs.length = 2 * i := by
      simp [bs, List.length_zip, hlen, htail]
    have hpair : doubleList pairs = bs := by
      cases odd with
      | none => exact hu
      | some a =>
        have h := congrArg List.length hu
        simp [optionalCons, length_doubleList, hbs] at h
        omega
    have hcount := congrArg List.length hpair
    rw [length_doubleList, hbs] at hcount
    have hcount' : pairs.length = i := by omega
    change join first (second :: rest) = start at he
    have hto : toGrouped (2 * i) (start ++ tail.map some) = ((first, second), pairs) := by
      simp only [toGrouped, hc, hsplit, List.headD_cons, List.tail_cons, bs, hp]
    rw [hto]
    exact ⟨by simp only [fromGrouped, hpair, bs, List.unzip_zip hlen, he], hcount'⟩

private def groupTiling {n : Nat} (z : Summands n) : {x : Grouped // groupedWeight x = n} := by
  rcases z with ⟨⟨i, hi⟩, ⟨xs, hr, hw, hs⟩⟩
  have h := toGrouped_spec hr hs
  refine ⟨toGrouped (2 * i) xs, ?_⟩
  have hw' := groupedLength (toGrouped (2 * i) xs)
  rw [h.1, hw] at hw'
  change (n - 4 * i) + (2 * i + 1) + 2 * i = _ at hw'
  omega

private def tilingGroupedEquiv (n : Nat) :
    Summands n ≃ {x : Grouped // groupedWeight x = n} where
  toFun := groupTiling
  invFun := recoverTiling
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨xs, hr, hw, hs⟩⟩
    have h := toGrouped_spec hr hs
    have hf : (recoverTiling (groupTiling
        (⟨⟨i, hi⟩, ⟨xs, hr, hw, hs⟩⟩ : Summands n))).1 = ⟨i, hi⟩ :=
      Fin.ext h.2
    apply Sigma.ext hf
    apply Subtype.heq_iff_coe_eq
      (fun ts => Iff.of_eq (congrArg (fun j : Fin (n / 4 + 1) =>
        redCount ts = 2 * (j : Nat) + 1 ∧
          mass tileWeight ts = (n - 4 * (j : Nat)) + (2 * (j : Nat) + 1) + 2 * (j : Nat) ∧
          hasWhiteSuffix (2 * (j : Nat)) ts) hf)) |>.2
    exact h.1
  right_inv := by
    intro x
    apply Subtype.ext
    exact toGrouped_fromGrouped x.val

/-- The bijection on the literal Davis–Simay sum carrier. -/
def tilingPellEquiv (n : Nat) : Summands n ≃ PellWord n :=
  (tilingGroupedEquiv n).trans (groupedPellEquiv n)

private theorem pellMass_monomer (b : Bool) (xs : List (Option Bool)) :
    mass wordWeight (some b :: xs) = 1 + mass wordWeight xs := rfl

private theorem pellMass_domino (xs : List (Option Bool)) :
    mass wordWeight (none :: xs) = 2 + mass wordWeight xs := rfl

private def zeroEquiv : PellWord 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl⟩
  left_inv := by
    rintro ⟨_ | ⟨_ | b, xs⟩, h⟩
    · rfl
    · rw [pellMass_domino] at h
      omega
    · rw [pellMass_monomer] at h
      omega
  right_inv := by rintro ⟨⟩; rfl

private def oneEquiv : PellWord 1 ≃ Bool where
  toFun x := (x.val.headD none).getD false
  invFun b := ⟨[some b], rfl⟩
  left_inv := by
    rintro ⟨_ | ⟨_ | b, xs⟩, h⟩
    · contradiction
    · rw [pellMass_domino] at h
      omega
    · rw [pellMass_monomer] at h
      have ht : mass wordWeight xs = 0 := by omega
      have heq := congrArg Subtype.val (zeroEquiv.left_inv ⟨xs, ht⟩)
      change [] = xs at heq
      subst xs
      rfl
  right_inv := by intro b; rfl

/-- Split by the first monomer (with its color) or the first domino. -/
def pellStep (n : Nat) : (Bool × PellWord (n + 1)) ⊕ PellWord n ≃ PellWord (n + 2) where
  toFun
    | .inl (b, x) => ⟨some b :: x.val, by rw [pellMass_monomer, x.property]; omega⟩
    | .inr x => ⟨none :: x.val, by rw [pellMass_domino, x.property]; omega⟩
  invFun := by
    rintro ⟨_ | ⟨_ | b, xs⟩, h⟩
    · change 0 = n + 2 at h
      omega
    · exact .inr ⟨xs, by rw [pellMass_domino] at h; omega⟩
    · exact .inl (b, ⟨xs, by rw [pellMass_monomer] at h; omega⟩)
  left_inv := by
    rintro (⟨b, xs⟩ | xs) <;> rfl
  right_inv := by
    rintro ⟨_ | ⟨_ | b, xs⟩, h⟩
    · change 0 = n + 2 at h
      omega
    · rfl
    · rfl

instance pellWordFintype : (n : Nat) → Fintype (PellWord n)
  | 0 => Fintype.ofEquiv Unit zeroEquiv.symm
  | 1 => Fintype.ofEquiv Bool oneEquiv.symm
  | n + 2 => by
    letI := pellWordFintype (n + 1)
    letI := pellWordFintype n
    exact Fintype.ofEquiv _ (pellStep n)

private theorem bool_card : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem pellWord_card : (n : Nat) → Nat.card (PellWord n) = P (n + 1)
  | 0 => by
    rw [Nat.card_congr zeroEquiv]
    exact Nat.card_unique
  | 1 => by
    rw [Nat.card_congr oneEquiv, bool_card]
    rfl
  | n + 2 => by
    rw [← Nat.card_congr (pellStep n), Nat.card_sum, Nat.card_prod,
      pellWord_card (n + 1), pellWord_card n, bool_card]
    rfl

open scoped BigOperators

/-- Finite-support interpretation of the right side of Proposition 3.45. -/
noncomputable def tilingSum (n : Nat) : Nat :=
  ∑ i : Fin (n / 4 + 1), a (2 * (i : Nat)) (2 * (i : Nat) + 1) (n - 4 * (i : Nat))

/-- The tiling sum equals the Pell number at the next index. -/
theorem tilingSum_eq_pell_succ (n : Nat) : tilingSum n = P (n + 1) := by
  have h := Nat.card_sigma
    (β := fun i : Fin (n / 4 + 1) =>
      Tiling (2 * (i : Nat)) (2 * (i : Nat) + 1) (n - 4 * (i : Nat)))
  change Nat.card (Summands n) = tilingSum n at h
  rw [← h, Nat.card_congr (tilingPellEquiv n), pellWord_card]


end D5.S3.Combinatorics.TwoTonedTilings.Pell

/- GID: D5/S3/Observer/Separation/FixedBlockBoxTeaching
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockBoxTeaching
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact teaching budget for a product box among fixed Boolean block compositions. -/

import D5.S3.Observer.Separation.FixedBlockTeaching
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-! Omega original.

The positive part of a box sample can cover all inside projections in parallel.
An outside value on one block and each multiple-outside pattern need their own probes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockBoxTeaching

open D5.S3.Observer.Separation.FixedBlockBoolean (Realized evaluate)
open D5.S3.Observer.Separation.FixedBlockTeaching (Teaches)

universe u v w

variable {I : Type u} {X : I → Type v} {Y : Type w}

private abbrev Word (X : I → Type v) := ∀ i, X i

private def bitsMask [Fintype I] (b : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => b i = true)

private theorem bitsMask_eq_empty [Fintype I] (b : I → Bool) :
    bitsMask b = ∅ ↔ ∀ i, b i = false := by
  classical
  constructor
  · intro h i
    cases e : b i with
    | false => rfl
    | true =>
      have hm : i ∈ bitsMask b := by simp [bitsMask, e]
      rw [h] at hm
      exact (Finset.notMem_empty i hm).elim
  · intro h
    simp [bitsMask, h]

private noncomputable def bits (A : ∀ i, Finset (X i)) (i : I) (x : X i) : Bool := by
  classical exact decide (x ∉ A i)

private noncomputable def outside [Fintype I] (A : ∀ i, Finset (X i)) (x : Word X) : Finset I :=
  bitsMask (fun i => bits A i (x i))

@[simp] private theorem mem_outside [Fintype I] {A : ∀ i, Finset (X i)}
    {x : Word X} {i : I} : i ∈ outside A x ↔ x i ∉ A i := by
  classical
  simp [outside, bitsMask, bits]

private theorem outside_empty [Fintype I] {A : ∀ i, Finset (X i)} {x : Word X} :
    outside A x = ∅ ↔ ∀ i, x i ∈ A i := by
  classical
  simp only [outside, bitsMask_eq_empty, bits, decide_eq_false_iff_not, not_not]

private theorem outside_single [Fintype I] {A : ∀ i, Finset (X i)} {x : Word X} {i : I} :
    outside A x = {i} ↔ x i ∉ A i ∧ ∀ j ≠ i, x j ∈ A j := by
  classical
  constructor
  · intro h
    refine ⟨mem_outside.mp (h.symm ▸ Finset.mem_singleton_self i), ?_⟩
    intro j hj
    by_contra hnj
    exact hj (Finset.mem_singleton.mp (h ▸ mem_outside.mpr hnj))
  · rintro ⟨hi, h⟩
    ext j
    rw [mem_outside, Finset.mem_singleton]
    exact ⟨fun hn => by_contra fun hj => hn (h j hj), fun e => e.symm ▸ hi⟩

/-- Assign the hit label on the box and the off label elsewhere. -/
noncomputable def box (A : ∀ i, Finset (X i)) (hit off : Y) : Realized X Y := by
  classical
  refine ⟨fun x => if ∀ i, x i ∈ A i then hit else off, bits A,
    fun b => if ∀ i, b i = false then hit else off, ?_⟩
  funext x
  simp [evaluate, bits]

open Classical in
private theorem box_val (A : ∀ i, Finset (X i)) (hit off : Y) (x : Word X) :
    (box A hit off).val x = if ∀ i, x i ∈ A i then hit else off := rfl

open Classical in
private theorem box_mask [Fintype I] (A : ∀ i, Finset (X i)) (hit off : Y) (x : Word X) :
    (box A hit off).val x = if outside A x = ∅ then hit else off := by
  by_cases h : ∀ i, x i ∈ A i <;> simp [box_val, outside_empty, h]

private def largest [Fintype I] (A : ∀ i, Finset (X i)) : ℕ :=
  Finset.univ.sup (fun i => (A i).card)

private def many [Fintype I] : Finset (Finset I) :=
  Finset.univ.filter (fun d => 2 ≤ d.card)

private theorem many_card [Fintype I] :
    (many (I := I)).card + (1 + Fintype.card I) = 2 ^ Fintype.card I := by
  classical
  let single := (Finset.univ : Finset I).image (fun i : I => ({i} : Finset I))
  have hs : single.card = Fintype.card I := by
    unfold single
    rw [Finset.card_image_of_injective _ (fun i j e =>
      Finset.mem_singleton.mp (e ▸ Finset.mem_singleton_self i)), Finset.card_univ]
  have he : (∅ : Finset I) ∉ single := by simp [single]
  have hc : (insert ∅ single)ᶜ = many (I := I) := by
    ext d
    by_cases hd : d = ∅
    · subst d
      simp [many]
    · by_cases h1 : d.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [many, single]
      · have h2 : 2 ≤ d.card := by
          have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hd)
          omega
        have hns : d ∉ single := by
          intro hm
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
          exact h1 (Finset.card_singleton i)
        simp [many, h2, hd, hns]
  have h := Finset.card_compl_add_card (insert ∅ single)
  rw [hc, Finset.card_insert_of_notMem he, hs, Fintype.card_finset] at h
  omega

/-- The largest positive projection, all single-outside values and the remaining masks. -/
private noncomputable def budget [Fintype I] [∀ i, Fintype (X i)] (A : ∀ i, Finset (X i)) : ℕ := by
  classical
  exact largest A + (∑ i, (A i)ᶜ.card) + (many (I := I)).card

private noncomputable def cube (a b : Word X) (d : Finset I) : Word X := by
  classical
  exact fun i => if i ∈ d then b i else a i

private theorem support_cube [Fintype I] (A : ∀ i, Finset (X i))
    (a b : Word X) (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i) (d : Finset I) :
    outside A (cube a b d) = d := by
  classical
  ext i
  rw [mem_outside]
  by_cases hi : i ∈ d <;> simp [cube, hi, ha, hb]

private theorem positive_required (A : ∀ i, Finset (X i)) (a : Word X)
    (ha : ∀ i, a i ∈ A i) {hit off : Y} (hne : hit ≠ off)
    {S : Finset (Word X)} (teach : Teaches (fun _ => True) (box A hit off) S)
    (i : I) (v : X i) (hv : v ∈ A i) :
    ∃ x ∈ S, (∀ j, x j ∈ A j) ∧ x i = v := by
  classical
  by_contra missing
  let A' := Function.update A i ((A i).erase v)
  have inside (x : Word X) :
      (∀ j, x j ∈ A' j) ↔ (∀ j, x j ∈ A j) ∧ x i ≠ v := by
    have other (j : I) (hj : j ≠ i) : A' j = A j := Function.update_of_ne hj _ _
    have here : A' i = (A i).erase v := Function.update_self _ _ _
    constructor
    · intro h
      obtain ⟨hn, hi⟩ := Finset.mem_erase.mp (here ▸ h i)
      refine ⟨fun j => ?_, hn⟩
      rcases eq_or_ne j i with rfl | hj
      · exact hi
      · exact other j hj ▸ h j
    · rintro ⟨h, hn⟩ j
      rcases eq_or_ne j i with rfl | hj
      · rw [here]
        exact Finset.mem_erase.mpr ⟨hn, h _⟩
      · exact (other j hj).symm ▸ h j
  have eq := teach (box A' hit off) trivial (by
    intro x hx
    rw [box_val, box_val, inside]
    by_cases h : ∀ j, x j ∈ A j
    · have hnot : x i ≠ v := fun e => missing ⟨x, hx, h, e⟩
      simp [h, hnot]
    · simp [h])
  let p := Function.update a i v
  have hp (j : I) : p j ∈ A j := by
    rcases eq_or_ne j i with rfl | hj
    · simp [p, hv]
    · simpa [p, Function.update_of_ne hj] using ha j
  have he := congrArg (fun G : Realized X Y => G.val p) eq
  rw [box_val, box_val, inside] at he
  exact hne.symm (by simpa [p, hp] using he)

private theorem single_required [Fintype I] (A : ∀ i, Finset (X i)) (a : Word X)
    (ha : ∀ i, a i ∈ A i) {hit off : Y} (hne : hit ≠ off)
    {S : Finset (Word X)} (teach : Teaches (fun _ => True) (box A hit off) S)
    (i : I) (v : X i) (hv : v ∉ A i) :
    ∃ x ∈ S, outside A x = {i} ∧ x i = v := by
  classical
  by_contra missing
  let A' := Function.update A i (insert v (A i))
  have inside (x : Word X) :
      (∀ j, x j ∈ A' j) ↔ (∀ j, x j ∈ A j) ∨ outside A x = {i} ∧ x i = v := by
    rw [outside_single]
    have other (j : I) (hj : j ≠ i) : A' j = A j := Function.update_of_ne hj _ _
    have here : A' i = insert v (A i) := Function.update_self _ _ _
    constructor
    · intro h
      by_cases hi : x i ∈ A i
      · left
        intro j
        rcases eq_or_ne j i with rfl | hj
        · exact hi
        · exact other j hj ▸ h j
      · right
        have hx := Finset.mem_insert.mp (here ▸ h i)
        exact ⟨⟨hi, fun j hj => other j hj ▸ h j⟩, hx.resolve_right hi⟩
    · rintro (h | ⟨h, he⟩) j
      · rcases eq_or_ne j i with rfl | hj
        · rw [here]
          exact Finset.mem_insert_of_mem (h _)
        · exact (other j hj).symm ▸ h j
      · rcases eq_or_ne j i with rfl | hj
        · rw [here, he]
          exact Finset.mem_insert_self _ _
        · exact (other j hj).symm ▸ h.2 j hj
  have eq := teach (box A' hit off) trivial (by
    intro x hx
    have hnot : ¬(outside A x = {i} ∧ x i = v) := fun h => missing ⟨x, hx, h⟩
    rw [box_val, box_val, inside, or_iff_left hnot])
  let p := Function.update a i v
  have hp : outside A p = {i} := outside_single.mpr ⟨by simpa [p] using hv,
    fun j hj => by simpa [p, Function.update_of_ne hj] using ha j⟩
  have hn : ¬∀ j, p j ∈ A j := fun e => hv (by simpa [p] using e i)
  have he := congrArg (fun G : Realized X Y => G.val p) eq
  rw [box_val, box_val, inside] at he
  exact hne (by simpa [hn, hp, p] using he)

private theorem mask_required [Fintype I] (A : ∀ i, Finset (X i)) (a b : Word X)
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i)
    {hit off : Y} (hne : hit ≠ off) {S : Finset (Word X)}
    (teach : Teaches (fun _ => True) (box A hit off) S) (d : Finset I) (hn : d ≠ ∅) :
    ∃ x ∈ S, outside A x = d := by
  classical
  by_contra missing
  let G : Realized X Y := ⟨evaluate (bits A) (fun z =>
    if bitsMask z = d ∨ bitsMask z = ∅ then hit else off), ⟨_, _, rfl⟩⟩
  have evalG (x : Word X) : G.val x =
      if outside A x = d ∨ outside A x = ∅ then hit else off := rfl
  have eq := teach G trivial (by
    intro x hx
    have hn' : outside A x ≠ d := fun e => missing ⟨x, hx, e⟩
    simp only [evalG, box_mask, hn', false_or])
  let p := cube a b d
  have hp : outside A p = d := support_cube A a b ha hb d
  have he := congrArg (fun F : Realized X Y => F.val p) eq
  rw [evalG, box_mask, hp] at he
  exact hne (by simpa [hn] using he)

private abbrev Outside (A : ∀ i, Finset (X i)) :=
  Σ i, {v : X i // v ∉ A i}

private abbrev Probe [Fintype I] (A : ∀ i, Finset (X i)) :=
  Fin (largest A) ⊕ (Outside A ⊕ (many (I := I) : Type u))

private theorem probe_card [Fintype I] [∀ i, Fintype (X i)] (A : ∀ i, Finset (X i)) :
    Nat.card (Probe A) = budget A := by
  classical
  unfold Probe Outside budget
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc (i : I) : Nat.card {v : X i // v ∉ A i} = (A i)ᶜ.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => Finset.mem_compl)
  simp only [hc, Nat.add_assoc]

private theorem box_lower [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]
    (A : ∀ i, Finset (X i)) (a b : Word X)
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i)
    {hit off : Y} (hne : hit ≠ off) {S : Finset (Word X)}
    (teach : Teaches (fun _ => True) (box A hit off) S) :
    budget A ≤ S.card := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (A i).card)
  have hm : largest A = (A j).card := hj
  let e : Fin (largest A) ≃ A j := Fintype.equivOfCardEq (by simp [hm])
  have pos (t : Fin (largest A)) : ∃ x ∈ S, (∀ i, x i ∈ A i) ∧ x j = e t :=
    positive_required A a ha hne teach j (e t) (e t).2
  choose p hp hpin hpv using pos
  have pMask (t : Fin (largest A)) : outside A (p t) = ∅ := outside_empty.mpr (hpin t)
  have neg (q : Outside A) : ∃ x ∈ S, outside A x = {q.1} ∧ x q.1 = q.2 :=
    single_required A a ha hne teach q.1 q.2 q.2.2
  choose n hn hnm hnv using neg
  have large (d : many (I := I)) : 2 ≤ d.val.card := (Finset.mem_filter.mp d.2).2
  have large_ne (d : many (I := I)) : d.val ≠ ∅ := by
    have h := large d
    intro e
    simp [e] at h
  have multi (d : many (I := I)) : ∃ x ∈ S, outside A x = d.val :=
    mask_required A a b ha hb hne teach d (large_ne d)
  choose o ho hom using multi
  let take : Probe A → S
    | .inl t => ⟨p t, hp t⟩
    | .inr (.inl q) => ⟨n q, hn q⟩
    | .inr (.inr d) => ⟨o d, ho d⟩
  have p_n (t) (q : Outside A) (he : p t = n q) : False := by
    have hm' := congrArg (outside A) he
    rw [pMask, hnm] at hm'
    exact Finset.singleton_ne_empty _ hm'.symm
  have p_o (t) (d : many (I := I)) (he : p t = o d) : False := by
    have hm' := congrArg (outside A) he
    rw [pMask, hom] at hm'
    exact large_ne d hm'.symm
  have n_o (q : Outside A) (d : many (I := I)) (he : n q = o d) : False := by
    have hm' := congrArg (outside A) he
    rw [hnm, hom] at hm'
    have hl := large d
    rw [← hm', Finset.card_singleton] at hl
    omega
  have inj : Function.Injective take := by
    intro x y he
    have h := congrArg Subtype.val he
    rcases x with t | (q | d) <;> rcases y with t' | (q' | d')
    · change p t = p t' at h
      have hv := congrFun h j
      rw [hpv, hpv] at hv
      exact congrArg Sum.inl (e.injective (Subtype.ext hv))
    · exact (p_n t q' h).elim
    · exact (p_o t d' h).elim
    · exact (p_n t' q h.symm).elim
    · change n q = n q' at h
      have hm' := congrArg (outside A) h
      rw [hnm, hnm] at hm'
      obtain ⟨i, v⟩ := q
      obtain ⟨i', v'⟩ := q'
      have hi : i = i' := Finset.singleton_inj.mp hm'
      subst i'
      have hv := congrFun h i
      have hvv : v.val = v'.val :=
        (hnv ⟨i, v⟩).symm.trans (hv.trans (hnv ⟨i, v'⟩))
      have he' : v = v' := Subtype.ext hvv
      subst v'
      rfl
    · exact (n_o q d' h).elim
    · exact (p_o t' d h.symm).elim
    · exact (n_o q' d h.symm).elim
    · change o d = o d' at h
      have hm' := congrArg (outside A) h
      rw [hom, hom] at hm'
      obtain rfl : d = d' := Subtype.ext hm'
      rfl
  have hc := Nat.card_le_card_of_injective take inj
  rw [probe_card] at hc
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc

/-- A representative cube fixes the outer logic up to a separate bit relabeling
on each coordinate. The positive rows and anchored negative rows then fix the
encodings of the remaining values. -/
private theorem covers_teach [Fintype I] (A : ∀ i, Finset (X i))
    (a b : Word X) (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i)
    {hit off : Y} (hne : hit ≠ off) (S : Finset (Word X))
    (positive : ∀ i v, v ∈ A i → ∃ x ∈ S, (∀ j, x j ∈ A j) ∧ x i = v)
    (single : ∀ i v, v ∉ A i → ∀ x : Word X, x i = v → (∀ j ≠ i, x j = a j) → x ∈ S)
    (allCube : ∀ d, cube a b d ∈ S) :
    Teaches (fun _ => True) (box A hit off) S := by
  classical
  intro G _ hG
  obtain ⟨c, K, heval⟩ := G.prop
  have sampled (x : Word X) (hx : x ∈ S) :
      evaluate c K x = (box A hit off).val x := (congrFun heval x).trans (hG x hx)
  have onCube (d : Finset I) :
      evaluate c K (cube a b d) = if d = ∅ then hit else off := by
    rw [sampled _ (allCube d), box_mask, support_cube A a b ha hb]
  have two (i : I) : c i (a i) ≠ c i (b i) := by
    intro e
    have enc : (fun j => c j (cube a b ∅ j)) = fun j => c j (cube a b {i} j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa [cube] using e
      · simp [cube, hj]
    have h : evaluate c K (cube a b ∅) = evaluate c K (cube a b {i}) := congrArg K enc
    rw [onCube, onCube] at h
    exact hne (by simpa using h)
  have hit_iff (x : Word X) : evaluate c K x = hit ↔ ∀ i, c i (x i) = c i (a i) := by
    let d := Finset.univ.filter (fun i => c i (x i) ≠ c i (a i))
    have enc : (fun i => c i (x i)) = fun i => c i (cube a b d i) := by
      funext i
      by_cases hi : c i (x i) = c i (a i)
      · simp [cube, d, hi]
      · have h := two i
        have he : c i (x i) = c i (b i) := by
          cases h₀ : c i (x i) <;> cases h₁ : c i (a i) <;>
            cases h₂ : c i (b i) <;> simp_all
        simp [cube, d, he, h.symm]
    have he : evaluate c K x = evaluate c K (cube a b d) := congrArg K enc
    rw [he, onCube]
    simp [hne.symm, d, Finset.filter_eq_empty_iff]
  have pos_on (i : I) (v : X i) (hv : v ∈ A i) : c i v = c i (a i) := by
    obtain ⟨x, hx, hin, he⟩ := positive i v hv
    have h := sampled x hx
    rw [box_val, ite_eq_left hin] at h
    exact he ▸ (hit_iff x).mp h i
  have outside_on (i : I) (v : X i) (hv : v ∉ A i) : c i v = c i (b i) := by
    let x := Function.update a i v
    have hx : x ∈ S := single i v hv _ (Function.update_self _ _ _)
      (fun j hj => Function.update_of_ne hj _ _)
    have hn : ¬∀ j, x j ∈ A j := fun h => hv (by simpa [x] using h i)
    have h := sampled x hx
    rw [box_val, ite_eq_right hn] at h
    have hd : c i v ≠ c i (a i) := by
      intro e
      have h' : evaluate c K x = hit := (hit_iff x).mpr (by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa [x] using e
        · simp [x, Function.update_of_ne hj])
      exact hne (h'.symm.trans h)
    have htwo := two i
    cases h₀ : c i v <;> cases h₁ : c i (a i) <;> cases h₂ : c i (b i) <;> simp_all
  apply Subtype.ext
  funext x
  have enc : (fun i => c i (x i)) = fun i => c i (cube a b (outside A x) i) := by
    funext i
    by_cases hi : x i ∈ A i
    · simp [cube, hi, pos_on i _ hi]
    · simp [cube, hi, outside_on i _ hi]
  have h : evaluate c K x = evaluate c K (cube a b (outside A x)) := congrArg K enc
  rw [onCube, ← box_mask] at h
  exact (congrFun heval x).symm.trans h

private theorem box_upper [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]
    (A : ∀ i, Finset (X i)) (a b : Word X)
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i)
    {hit off : Y} (hne : hit ≠ off) :
    ∃ S, S.card ≤ budget A ∧ Teaches (fun _ => True) (box A hit off) S := by
  classical
  have le (i : I) : Fintype.card (A i) ≤ Fintype.card (Fin (largest A)) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Finset.le_sup (s := (Finset.univ : Finset I)) (f := fun j => (A j).card) (Finset.mem_univ i)
  let e (i : I) : A i ↪ Fin (largest A) := Classical.choice (Function.Embedding.nonempty_of_card_le (le i))
  let (i : I) : Nonempty (A i) := ⟨⟨a i, ha i⟩⟩
  let p (t : Fin (largest A)) : Word X := fun i => (Function.invFun (e i) t).val
  have phin (t : Fin (largest A)) (i : I) : p t i ∈ A i := (Function.invFun (e i) t).2
  let j : I := Classical.choice (inferInstance : Nonempty I)
  let r := e j ⟨a j, ha j⟩
  let base : Word X := p r
  have hbase : ∀ i, base i ∈ A i := phin r
  let sample : Probe A → Word X
    | .inl t => p t
    | .inr (.inl q) => Function.update base q.1 q.2.val
    | .inr (.inr d) => cube base b d.val
  let : Fintype (Probe A) := Fintype.ofFinite _
  let S := Finset.univ.image sample
  have inS (t : Probe A) : sample t ∈ S := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  refine ⟨S, ?_, covers_teach A base b hbase hb hne S ?_ ?_ ?_⟩
  · have h := Finset.card_image_le (s := Finset.univ) (f := sample)
    simpa only [S, Finset.card_univ, ← Nat.card_eq_fintype_card, probe_card] using h
  · intro i v hv
    let t := e i ⟨v, hv⟩
    refine ⟨p t, inS (.inl t), phin t, ?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun (e i).injective ⟨v, hv⟩)
  · intro i v hv x hi hother
    have h : x = Function.update base i v := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hi
      · simpa only [Function.update_of_ne hj] using hother j hj
    rw [h]
    exact inS (.inr (.inl ⟨i, ⟨v, hv⟩⟩))
  · intro d
    by_cases h0 : d = ∅
    · subst d
      have h : cube base b ∅ = base := by
        funext i
        simp [cube]
      rw [h]
      exact inS (.inl r)
    · by_cases h1 : d.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        have h : cube base b {i} = Function.update base i (b i) := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [cube]
          · simp [cube, hj]
        rw [h]
        exact inS (.inr (.inl ⟨i, ⟨b i, hb i⟩⟩))
      · have hl : 2 ≤ d.card := by
          have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        exact inS (.inr (.inr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩))

/-- Exact teaching budget for a box among all realized fixed-block compositions.
The displayed inequality moves the singleton and empty-mask subtraction to the sample side. -/
theorem teaching_budget_iff [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]
    (A : ∀ i, Finset (X i)) (inside : ∀ i, (A i).Nonempty)
    (proper : ∀ i, ∃ v : X i, v ∉ A i) (hit off : Y) (hne : hit ≠ off) (k : ℕ) :
    (∃ S, S.card ≤ k ∧ Teaches (fun _ => True) (box A hit off) S) ↔
      (Finset.univ.sup fun i => (A i).card) +
        (∑ i, (Fintype.card (X i) - (A i).card)) + 2 ^ Fintype.card I ≤
      k + (1 + Fintype.card I) := by
  classical
  have hc (i : I) : (A i)ᶜ.card = Fintype.card (X i) - (A i).card :=
    Finset.card_compl (A i)
  have eq : budget A + (1 + Fintype.card I) =
      (Finset.univ.sup fun i => (A i).card) +
        (∑ i, (Fintype.card (X i) - (A i).card)) + 2 ^ Fintype.card I := by
    simp only [budget, largest, hc, Nat.add_assoc, many_card]
  rw [← eq, Nat.add_le_add_iff_right]
  choose a ha using inside
  choose b hb using proper
  constructor
  · rintro ⟨S, hS, ht⟩
    exact (box_lower A a b ha hb hne ht).trans hS
  · intro hk
    obtain ⟨S, hS, ht⟩ := box_upper A a b ha hb hne
    exact ⟨S, hS.trans hk, ht⟩

end D5.S3.Observer.Separation.FixedBlockBoxTeaching

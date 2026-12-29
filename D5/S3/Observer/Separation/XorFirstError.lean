/- GID: D5/S3/Observer/Separation/XorFirstError
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/XorFirstError
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disjoint nearest first moves after every error of a NOR table on an XOR target. -/

import D5.S3.Observer.Separation.BooleanBlockTeacher
import D5.S3.Observer.Separation.XorSampleTeaching

/-! First-error ambiguity for a fixed NOR learner and two-block XOR target. -/

namespace D5.S3.Observer.Separation.XorFirstError

open BooleanBlockRowRadius (Tables rowDistance)
open BooleanBlockTeacher (Move ChangesToward Nearest flip rows address rows_flip_same rows_flip_other
  progress)
open CapacitySensitiveSupport (sensitive)
open FixedBlockBoolean (active_partition_iff)
open XorSampleTeaching (Blocks wordEquiv)
open scoped BigOperators Classical

universe u
variable {X Y : Type u}

/-- Both fibers contain distinct representatives. -/
def TwoPerFiber {A : Type u} (a : A → Bool) : Prop :=
  ∀ c, ∃ x y, x ≠ y ∧ a x = c ∧ a y = c

/-- The actual two-block Boolean tables, with singleton output. -/
abbrev State (X Y : Type u) := Tables Bool (Blocks X Y) Unit

private def encode (a : X → Bool) (b : Y → Bool) :
    (i : Bool) → Blocks X Y i → Bool
  | false => a
  | true => b

/-- The initial hidden splits with a NOR output. -/
def initial (a : X → Bool) (b : Y → Bool) : State X Y :=
  ⟨encode a b, fun v _ => !(v false || v true)⟩

/-- The XOR target with the initial hidden splits. -/
def xorTable (a : X → Bool) (b : Y → Bool) : State X Y :=
  ⟨encode a b, fun v _ => v false ^^ v true⟩

/-- The alternative target flips only the hidden row selected by the second bit at the query. -/
noncomputable def rival (a : X → Bool) (b : Y → Bool) (q : X × Y) : State X Y :=
  flip (initial a b) (wordEquiv X Y q) (.inl (b q.2))

private theorem choose_away {A : Type u} {a : A → Bool} (ha : TwoPerFiber a) (c : Bool) (p : A) :
    ∃ x, x ≠ p ∧ a x = c := by
  obtain ⟨x, y, hne, hx, hy⟩ := ha c
  by_cases he : x = p
  · exact ⟨y, fun e => hne (he.trans e.symm), hy⟩
  · exact ⟨x, he, hx⟩

private theorem encode_fibers (a : X → Bool) (b : Y → Bool)
    (ha : TwoPerFiber a) (hb : TwoPerFiber b) (i : Bool) :
    TwoPerFiber (encode a b i) := by
  cases i
  · exact ha
  · exact hb

private theorem surjective_of_fibers {A : Type u} {a : A → Bool} (ha : TwoPerFiber a) :
    Function.Surjective a :=
  fun c => ⟨(ha c).choose, (ha c).choose_spec.choose_spec.2.1⟩

private theorem same_hidden (s : State X Y) (q : (i : Bool) → Blocks X Y i) (k : Bool) :
    (flip s q (.inl k)).hidden k (q k) = !(s.hidden k (q k)) :=
  rows_flip_same s q (.inl k)

private theorem other_hidden (s : State X Y) (q : (i : Bool) → Blocks X Y i)
    {k i : Bool} (hi : i ≠ k) (x : Blocks X Y i) :
    (flip s q (.inl k)).hidden i x = s.hidden i x := by
  apply rows_flip_other s q (.inl k) (.inl ⟨i, x⟩)
  intro eq
  exact hi (congrArg Sigma.fst (Sum.inl.inj eq))

private theorem other_value (s : State X Y) (q : (i : Bool) → Blocks X Y i)
    (k : Bool) {x : Blocks X Y k} (h : x ≠ q k) :
    (flip s q (.inl k)).hidden k x = s.hidden k x := by
  apply rows_flip_other s q (.inl k) (.inl ⟨k, x⟩)
  simpa [address] using h

private theorem hidden_flip_output (s : State X Y) (q : (i : Bool) → Blocks X Y i) (k : Bool) :
    (flip s q (.inl k)).output = s.output := by
  funext v j
  exact rows_flip_other s q (.inl k) (.inr (j, v)) (by simp [address])

private theorem flipped_surjective (s : State X Y) (q : (i : Bool) → Blocks X Y i)
    (k : Bool) (h : ∀ i, TwoPerFiber (s.hidden i)) :
    ∀ i, Function.Surjective ((flip s q (.inl k)).hidden i) := by
  intro i c
  obtain ⟨x, hne, hx⟩ := choose_away (h i) c (q i)
  refine ⟨x, ?_⟩
  by_cases hi : i = k
  · subst i
    rw [other_value s q k hne, hx]
  · rw [other_hidden s q hi x, hx]

private theorem active_at_corner (t : State X Y)
    (h : ∀ i, Function.Surjective (t.hidden i)) (i : Bool)
    (hgate : t.output (fun _ => false) ≠
      t.output (Function.update (fun _ => false) i true)) :
    i ∈ sensitive t.predict := by
  choose p hp using fun j => h j false
  obtain ⟨x, hx⟩ := h i true
  let p' := Function.update p i x
  have bits : (fun j => t.hidden j (p' j)) = Function.update (fun _ => false) i true := by
    funext j
    by_cases he : j = i
    · subst j
      simp [p', hx]
    · simp [p', Function.update_of_ne he, hp j]
  refine ⟨p, p', fun j hj => (Function.update_of_ne hj x p).symm, ?_⟩
  change t.output (fun j => t.hidden j (p j)) ≠ t.output (fun j => t.hidden j (p' j))
  rw [funext hp, bits]
  exact hgate

private theorem xor_active (a : X → Bool) (b : Y → Bool)
    (h : ∀ i, Function.Surjective ((xorTable a b).hidden i)) :
    ∀ i, i ∈ sensitive (xorTable a b).predict := by
  intro i
  apply active_at_corner _ h i
  intro eq
  have bad := congrFun eq ()
  cases i <;> simp [xorTable] at bad

private theorem rival_active (a : X → Bool) (b : Y → Bool) (q : X × Y)
    (h : ∀ i, Function.Surjective ((rival a b q).hidden i)) :
    ∀ i, i ∈ sensitive (rival a b q).predict := by
  intro i
  apply active_at_corner _ h i
  intro eq
  have bad := congrFun eq ()
  unfold rival at bad
  rw [hidden_flip_output] at bad
  cases i <;> simp [initial] at bad

private theorem orientation (t r : State X Y) (h : r.predict = t.predict)
    (hf : ∀ i, i ∈ sensitive t.predict) (hs : ∀ i, Function.Surjective (t.hidden i)) (i : Bool) :
    r.hidden i = t.hidden i ∨ r.hidden i = fun x => !(t.hidden i x) := by
  have hr : i ∈ sensitive r.predict := h.symm ▸ hf i
  have same (x y : Blocks X Y i) : r.hidden i x = r.hidden i y ↔ t.hidden i x = t.hidden i y := by
    rw [← active_partition_iff r.hidden r.output hr, ← active_partition_iff t.hidden t.output (hf i)]
    change (∀ p, r.predict (Function.update p i x) = r.predict (Function.update p i y)) ↔
      (∀ p, t.predict (Function.update p i x) = t.predict (Function.update p i y))
    rw [h]
  obtain ⟨p, hp⟩ := hs i false
  have agree (x : Blocks X Y i) : r.hidden i x = r.hidden i p ↔ t.hidden i x = false :=
    hp ▸ same x p
  cases ho : r.hidden i p
  · left
    funext x
    have hx := agree x
    cases hR : r.hidden i x <;> cases hT : t.hidden i x <;> simp_all
  · right
    funext x
    have hx := agree x
    cases hR : r.hidden i x <;> cases hT : t.hidden i x <;> simp_all

private theorem equal_if_hidden (t r : State X Y) (h : r.predict = t.predict)
    (hs : ∀ i, Function.Surjective (t.hidden i)) (hh : r.hidden = t.hidden) : r = t := by
  have ho : r.output = t.output := by
    funext v j
    choose p hp using fun i => hs i (v i)
    have eq := congrFun h p
    change r.output (fun i => r.hidden i (p i)) = t.output (fun i => t.hidden i (p i)) at eq
    rw [hh, funext hp] at eq
    exact congrFun eq j
  cases r
  cases t
  exact congrArg₂ Tables.mk hh ho

variable [Fintype X] [Fintype Y]

private instance blockFinite (i : Bool) : Fintype (Blocks X Y i) := by
  cases i
  · exact ‹Fintype X›
  · exact ‹Fintype Y›

private theorem size_of_two {A : Type u} [Fintype A] (a : A → Bool) (h : TwoPerFiber a) :
    4 ≤ Fintype.card A := by
  classical
  let p (x : A) := a x = false
  obtain ⟨x, y, hne, hx, hy⟩ := h false
  obtain ⟨z, w, hne', hz, hw⟩ := h true
  have falseBound : 1 < (Finset.univ.filter p).card :=
    Finset.one_lt_card_iff.mpr ⟨x, y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hne⟩
  have trueBound : 1 < (Finset.univ.filter (fun x => ¬ p x)).card :=
    Finset.one_lt_card_iff.mpr ⟨z, w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hz]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hw]⟩, hne'⟩
  have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [Finset.card_univ] at eq
  omega

private theorem hidden_le (s t : State X Y) (i : Bool) :
    hammingDist (s.hidden i) (t.hidden i) ≤ rowDistance s t := by
  unfold rowDistance
  exact (Finset.single_le_sum (f := fun k => hammingDist (s.hidden k) (t.hidden k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)

private theorem hamming_not {A : Type u} [Fintype A] (a : A → Bool) :
    hammingDist a (fun x => !(a x)) = Fintype.card A := by
  classical
  unfold hammingDist
  have he : (Finset.univ.filter fun x => a x ≠ !(a x)) = Finset.univ := by
    ext x
    simp
  rw [he, Finset.card_univ]

private theorem unique_if_under (s t r : State X Y) (hr : r.predict = t.predict)
    (h : ∀ i, i ∈ sensitive t.predict) (hs : ∀ i, Function.Surjective (t.hidden i))
    (bound : ∀ i, rowDistance s t + hammingDist (s.hidden i) (t.hidden i) <
      Fintype.card (Blocks X Y i)) (hle : rowDistance s r ≤ rowDistance s t) : r = t := by
  apply equal_if_hidden t r hr hs
  funext i
  rcases orientation t r hr h hs i with he | he
  · exact he
  · exfalso
    have hh := hammingDist_triangle (t.hidden i) (s.hidden i) (r.hidden i)
    rw [he, hamming_not, hammingDist_comm (t.hidden i) (s.hidden i)] at hh
    have hp := hidden_le s r i
    rw [he] at hp
    have hk := bound i
    omega

private theorem unique_nearest (s t : State X Y)
    (h : ∀ i, i ∈ sensitive t.predict) (hs : ∀ i, Function.Surjective (t.hidden i))
    (bound : ∀ i, rowDistance s t + hammingDist (s.hidden i) (t.hidden i) <
      Fintype.card (Blocks X Y i)) :
    Nearest s t ∧ ∀ r : State X Y, r.predict = t.predict → Nearest s r → r = t := by
  constructor
  · intro r hr
    by_contra! hyp
    have eq := unique_if_under s t r hr h hs bound hyp.le
    simp [eq] at hyp
  · intro r hr hmin
    exact unique_if_under s t r hr h hs bound (hmin t hr.symm)

private theorem xor_distance (a : X → Bool) (b : Y → Bool) :
    rowDistance (initial a b) (xorTable a b) = 3 := by
  have c : hammingDist (fun v : Bool → Bool => !(v false || v true))
      (fun v => v false ^^ v true) = 3 := by decide
  unfold rowDistance
  simp only [initial, xorTable, hammingDist_self, Finset.sum_const_zero, zero_add,
    Fintype.sum_unique]
  exact c

private theorem rival_distance (a : X → Bool) (b : Y → Bool) (q : X × Y) :
    rowDistance (initial a b) (rival a b q) = 1 := by
  let s := initial a b
  let q' := wordEquiv X Y q
  let m : Move Bool Unit := .inl (b q.2)
  have h : ChangesToward s (flip s q' m) q' m := by
    unfold ChangesToward
    rw [rows_flip_same]
    cases rows s (address s q' m) <;> decide
  have hz : rowDistance (flip s q' m) (flip s q' m) = 0 := by simp [rowDistance]
  change rowDistance s (flip s q' m) = 1
  simpa only [hz, Nat.zero_add] using (progress h).symm


omit [Fintype X] [Fintype Y] in
private theorem xor_val (a : X → Bool) (b : Y → Bool) (q : X × Y) :
    (xorTable a b).predict (wordEquiv X Y q) () = (a q.1 ^^ b q.2) := rfl

omit [Fintype X] [Fintype Y] in
private theorem flipped_val (a : X → Bool) (b : Y → Bool) (q p : X × Y) :
    (rival a b q).predict (wordEquiv X Y p) () =
      if b q.2 then !(a p.1 || (if p.2 = q.2 then !(b p.2) else b p.2))
      else !((if p.1 = q.1 then !(a p.1) else a p.1) || b p.2) := by
  classical
  let s := initial a b
  let w := wordEquiv X Y q
  let z := wordEquiv X Y p
  have left (hk : b q.2 = false) :
      (rival a b q).hidden false (z false) = if p.1 = q.1 then !(a p.1) else a p.1 := by
    unfold rival
    rw [hk]
    by_cases he : p.1 = q.1
    · have hsame : z false = w false := he
      rw [ite_eq_left he, hsame, same_hidden]
      change (!(a q.1)) = !(a p.1)
      rw [he]
    · rw [ite_eq_right he]
      exact other_value s w false he
  have right (hk : b q.2 = true) :
      (rival a b q).hidden true (z true) = if p.2 = q.2 then !(b p.2) else b p.2 := by
    unfold rival
    rw [hk]
    by_cases he : p.2 = q.2
    · have hsame : z true = w true := he
      rw [ite_eq_left he, hsame, same_hidden]
      change (!(b q.2)) = !(b p.2)
      rw [he]
    · rw [ite_eq_right he]
      exact other_value s w true he
  change (rival a b q).output (fun i => (rival a b q).hidden i (z i)) () = _
  have hout : (rival a b q).output = s.output := hidden_flip_output s w (b q.2)
  rw [hout]
  change (!((rival a b q).hidden false (z false) ||
    (rival a b q).hidden true (z true))) = _
  cases h : b q.2
  · have hr : (rival a b q).hidden true (z true) = b p.2 := by
      unfold rival
      rw [h]
      exact other_hidden s w (by decide : true ≠ false) _
    simp [left h, hr]
  · have hl : (rival a b q).hidden false (z false) = a p.1 := by
      unfold rival
      rw [h]
      exact other_hidden s w (by decide : false ≠ true) _
    simp [right h, hl]

omit [Fintype X] [Fintype Y] in
private theorem q_rival (a : X → Bool) (b : Y → Bool) (q : X × Y)
    (bad : (initial a b).predict (wordEquiv X Y q) ≠
      (xorTable a b).predict (wordEquiv X Y q)) :
    (rival a b q).predict (wordEquiv X Y q) = (xorTable a b).predict (wordEquiv X Y q) := by
  classical
  have he : (!(a q.1 || b q.2)) ≠ (a q.1 ^^ b q.2) := by
    intro e
    apply bad
    funext j
    cases j
    exact e
  funext j
  cases j
  rw [flipped_val, xor_val]
  cases h₁ : a q.1 <;> cases h₂ : b q.2 <;> simp_all

omit [Fintype X] [Fintype Y] in
private theorem old_correct_rival (a : X → Bool) (b : Y → Bool) (q p : X × Y)
    (ok : (initial a b).predict (wordEquiv X Y p) =
      (xorTable a b).predict (wordEquiv X Y p)) :
    (rival a b q).predict (wordEquiv X Y p) = (xorTable a b).predict (wordEquiv X Y p) := by
  classical
  have he : (!(a p.1 || b p.2)) = (a p.1 ^^ b p.2) := congrFun ok ()
  have hbits : a p.1 = true ∧ b p.2 = true := by
    cases h₁ : a p.1 <;> cases h₂ : b p.2 <;> simp_all
  funext j
  cases j
  rw [flipped_val, xor_val, hbits.1, hbits.2]
  cases b q.2 <;> simp

omit [Fintype X] [Fintype Y] in
private theorem rival_differs (a : X → Bool) (b : Y → Bool) (q : X × Y)
    (ha : TwoPerFiber a) (hb : TwoPerFiber b) :
    (rival a b q).predict ≠ (xorTable a b).predict := by
  classical
  obtain ⟨x, hx, he₁⟩ := choose_away ha false q.1
  obtain ⟨y, hy, he₂⟩ := choose_away hb false q.2
  intro eq
  have he := congrFun (congrFun eq (wordEquiv X Y (x, y))) ()
  rw [flipped_val, xor_val] at he
  cases b q.2 <;> simp [hx, hy, he₁, he₂] at he

omit [Fintype X] [Fintype Y] in
private theorem xor_moves (a : X → Bool) (b : Y → Bool) (q : X × Y)
    (bad : (initial a b).predict (wordEquiv X Y q) ≠
      (xorTable a b).predict (wordEquiv X Y q)) (m : Move Bool Unit) :
    ChangesToward (initial a b) (xorTable a b) (wordEquiv X Y q) m ↔ m = .inr () := by
  cases m with
  | inl i => exact ⟨fun h => (h rfl).elim, fun e => nomatch e⟩
  | inr j =>
    cases j
    refine ⟨fun _ => rfl, fun _ eq => bad ?_⟩
    funext j
    cases j
    exact eq

omit [Fintype X] [Fintype Y] in
private theorem rival_moves (a : X → Bool) (b : Y → Bool) (q : X × Y) (m : Move Bool Unit) :
    ChangesToward (initial a b) (rival a b q) (wordEquiv X Y q) m ↔ m = .inl (b q.2) := by
  let s := initial a b
  let w := wordEquiv X Y q
  let k := b q.2
  change rows s (address s w m) ≠ rows (flip s w (.inl k)) (address s w m) ↔ m = .inl k
  by_cases he : m = .inl k
  · subst m
    rw [rows_flip_same]
    cases rows s (address s w (.inl k)) <;> simp
  · have hd : address s w m ≠ address s w (.inl k) := by
      intro eq
      cases m with
      | inr _ => cases eq
      | inl i => exact he (congrArg Sum.inl (congrArg Sigma.fst (Sum.inl.inj eq)))
    rw [rows_flip_other s w (.inl k) _ hd]
    exact ⟨fun h => (h rfl).elim, fun eq => (he eq).elim⟩

/-- Every erroneous first query admits a sensitive rival with the same displayed answer.
The two unique nearest realizations have disjoint legal moves at the old query address. -/
theorem first_error_ambiguity (a : X → Bool) (b : Y → Bool)
    (ha : TwoPerFiber a) (hb : TwoPerFiber b) (q : X × Y)
    (hbad : (initial a b).predict (wordEquiv X Y q) ≠
      (xorTable a b).predict (wordEquiv X Y q)) :
    let s := initial a b
    let t := xorTable a b
    let r := rival a b q
    let w := wordEquiv X Y q
    (∀ i, i ∈ sensitive t.predict ∧ i ∈ sensitive r.predict) ∧
    r.predict ≠ t.predict ∧ r.predict w = t.predict w ∧
    (∀ p, s.predict p = t.predict p → r.predict p = t.predict p) ∧
    rowDistance s t = 3 ∧ rowDistance s r = 1 ∧
    (Nearest s t ∧ ∀ z : State X Y, z.predict = t.predict → Nearest s z → z = t) ∧
    (Nearest s r ∧ ∀ z : State X Y, z.predict = r.predict → Nearest s z → z = r) ∧
    (∀ m, (ChangesToward s t w m ↔ m = .inr ()) ∧
      (ChangesToward s r w m ↔ m = .inl (b q.2))) := by
  let s := initial a b
  let t := xorTable a b
  let r := rival a b q
  let w := wordEquiv X Y q
  have fibers (i : Bool) : TwoPerFiber (s.hidden i) := encode_fibers a b ha hb i
  have hf : ∀ i, Function.Surjective (t.hidden i) :=
    fun i => surjective_of_fibers (fibers i)
  have hg : ∀ i, Function.Surjective (r.hidden i) := flipped_surjective s w (b q.2) fibers
  have activeF := xor_active a b hf
  have activeG := rival_active a b q hg
  have cardBound (i : Bool) : 4 ≤ Fintype.card (Blocks X Y i) :=
    size_of_two _ (fibers i)
  have distF : rowDistance s t = 3 := xor_distance a b
  have distG : rowDistance s r = 1 := rival_distance a b q
  have nearF := unique_nearest s t activeF hf (fun i => by
    rw [distF, show t.hidden i = s.hidden i from rfl, hammingDist_self, Nat.add_zero]
    exact lt_of_lt_of_le (by decide) (cardBound i))
  have nearG := unique_nearest s r activeG hg (fun i => by
    rw [distG]
    have hu := hidden_le s r i
    rw [distG] at hu
    have hk := cardBound i
    omega)
  refine ⟨fun i => ⟨activeF i, activeG i⟩, rival_differs a b q ha hb, q_rival a b q hbad,
    ?_, distF, distG, nearF, nearG, fun m => ⟨xor_moves a b q hbad m, rival_moves a b q m⟩⟩
  intro p hp
  obtain ⟨p', rfl⟩ := (wordEquiv X Y).surjective p
  exact old_correct_rival a b q p' hp

end D5.S3.Observer.Separation.XorFirstError

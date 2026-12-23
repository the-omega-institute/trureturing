/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder
   mirror-E: none(waiver:parameterized-finite-permutation-recovery)
   anchors: []
   utility: none
   digest: Sharp two-query order for composition from finite permutation pools. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The two-entry composition problem for arbitrary finite pools of permutations. -/

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.RestrictedPermutationQueryOrder

open D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Rest (i j : I) := {x : I // x ≠ i ∧ x ≠ j}

private theorem rest_card (i j : I) (h : i ≠ j) :
    Fintype.card (Rest i j) = Fintype.card I - 2 := by
  have he : (Finset.univ.filter (fun x : I => x ≠ i ∧ x ≠ j)) =
      (Finset.univ.erase i).erase j := by
    ext x
    simp [and_comm]
  rw [Fintype.card_subtype,he,Finset.card_erase_of_mem (by simp [h.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
  omega

private def fixedPairEquiv (i j : I) :
    {p : Equiv.Perm I // p i = i ∧ p j = j} ≃ Equiv.Perm (Rest i j) where
  toFun p := p.val.subtypePermOfFintype (by
    intro x hx
    exact ⟨fun e => hx.1 (p.val.injective (e.trans p.property.1.symm)),
      fun e => hx.2 (p.val.injective (e.trans p.property.2.symm))⟩)
  invFun q := ⟨q.ofSubtype, q.ofSubtype_apply_of_not_mem (by simp),
    q.ofSubtype_apply_of_not_mem (by simp)⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    by_cases hx : x ≠ i ∧ x ≠ j
    · exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun x => x ≠ i ∧ x ≠ j) _ hx
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x => x ≠ i ∧ x ≠ j) _ hx]
      by_cases hi : x = i
      · subst x; exact p.property.1.symm
      · have hj : x = j := by by_contra hj; exact hx ⟨hi,hj⟩
        subst x; exact p.property.2.symm
  right_inv q := by
    ext x
    exact Equiv.Perm.ofSubtype_apply_of_mem q x.property

omit [Fintype I] in
private theorem pair_exists (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ p : Equiv.Perm I, p i = a ∧ p j = b := by
  let s := Equiv.swap i a
  have hsj : s j ≠ a := by
    intro e
    have hsi : s i = a := Equiv.swap_apply_left i a
    exact hij ((s.injective (e.trans hsi.symm)).symm)
  refine ⟨s.trans (Equiv.swap (s j) b), ?_, ?_⟩
  · change Equiv.swap (s j) b (s i) = a
    rw [show s i = a from Equiv.swap_apply_left i a,
      Equiv.swap_apply_of_ne_of_ne hsj.symm hab]
  · exact Equiv.swap_apply_left _ _

private theorem pair_card (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    (Finset.univ.filter (fun p : Equiv.Perm I => p i = a ∧ p j = b)).card =
      (Fintype.card I - 2).factorial := by
  obtain ⟨p₀,hi,hj⟩ := pair_exists i j a b hij hab
  let e : {p : Equiv.Perm I // p i = a ∧ p j = b} ≃
          {p : Equiv.Perm I // p i = i ∧ p j = j} :=
    { toFun := fun p => ⟨p.val.trans p₀.symm, by
        change p₀.symm (p.val i) = i ∧ p₀.symm (p.val j) = j
        rw [p.property.1,p.property.2,← hi,← hj,p₀.symm_apply_apply,p₀.symm_apply_apply]
        exact ⟨rfl,rfl⟩⟩
      invFun := fun p => ⟨p.val.trans p₀, by
        change p₀ (p.val i) = a ∧ p₀ (p.val j) = b
        rw [p.property.1,p.property.2]
        exact ⟨hi,hj⟩⟩
      left_inv := by intro p; apply Subtype.ext; ext x; exact p₀.apply_symm_apply _
      right_inv := by intro p; apply Subtype.ext; ext x; exact p₀.symm_apply_apply _ }
  rw [← Fintype.card_subtype, Fintype.card_congr (e.trans (fixedPairEquiv i j)),
    Fintype.card_perm, rest_card i j hij]

/-- The maximum size of a pool in which one entry can determine a distinct entry. -/
def threshold : ℕ := Fintype.card I * (Fintype.card I - 2).factorial

/-- Determination of a distinct entry bounds the size by a sum of two-entry fibers. -/
theorem dependent_card (S : Finset (Equiv.Perm I)) (i j : I) (hij : i ≠ j)
    (h : ∀ p ∈ S, ∀ q ∈ S, p i = q i → p j = q j) :
    S.card ≤ threshold (I := I) := by
  classical
  have split := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Equiv.Perm I => p i) (s := S) (t := Finset.univ)
    (by simp : Set.MapsTo (fun p : Equiv.Perm I => p i) ↑S ↑(Finset.univ : Finset I))
  rw [split,threshold]
  calc
    ∑ a : I, (S.filter fun p => p i = a).card ≤
        ∑ _ : I, (Fintype.card I - 2).factorial := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hE : (S.filter fun p => p i = a).Nonempty
      · obtain ⟨p,hp⟩ := hE
        obtain ⟨hpS,hpa⟩ := Finset.mem_filter.mp hp
        have hab : a ≠ p j := by rw [← hpa]; exact fun he => hij (p.injective he)
        rw [← pair_card i j a (p j) hij hab]
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hqS,hqa⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqa,h q hqS p hpS (hqa.trans hpa.symm)⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hE,Finset.card_empty]
        exact Nat.zero_le _
    _ = Fintype.card I * (Fintype.card I - 2).factorial := by simp

/-- Beyond the fiber bound, a collision at the first entry changes the second. -/
theorem collision (S : Finset (Equiv.Perm I)) (hS : threshold (I := I) < S.card)
    (i j : I) (hij : i ≠ j) :
    ∃ p ∈ S, ∃ q ∈ S, p i = q i ∧ p j ≠ q j := by
  by_contra! h
  exact (not_le_of_gt hS) (dependent_card S i j hij h)



/-- The legal inputs pair different permutations from the two given pools. -/
abbrev States (L R : Finset (Equiv.Perm I)) :=
  {p : Input I // p.1 ∈ L ∧ p.2 ∈ R ∧ p.1 ≠ p.2}

/-- A first-table value at the target position occurs in a legal input. -/
def Reachable (L R : Finset (Equiv.Perm I)) (x t : I) : Prop :=
  ∃ p : States L R, p.val.1 x = t

private def Separated (S : Finset (Equiv.Perm I)) : Prop :=
  ∀ i j : I, i ≠ j → ∃ p ∈ S, ∃ q ∈ S, p i = q i ∧ p j ≠ q j

omit [DecidableEq I] in
private theorem cardinal_nonzero (x : I) : 0 < threshold (I := I) :=
  Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨x⟩) (Nat.factorial_pos _)

private theorem erased_large (S : Finset (Equiv.Perm I)) (p : Equiv.Perm I)
    (h : threshold (I := I) + 1 < S.card) :
    threshold (I := I) < (S.erase p).card := by
  by_cases hp : p ∈ S
  · have hc := Finset.card_erase_add_one hp
    omega
  · rw [Finset.erase_eq_of_notMem hp]
    omega

private theorem inhabited_of_erased (L R : Finset (Equiv.Perm I))
    (hL : L.Nonempty) (hR : ∀ A ∈ L, (R.erase A).Nonempty) :
    Nonempty (States L R) := by
  obtain ⟨A,hA⟩ := hL
  obtain ⟨B,hB⟩ := hR A hA
  exact ⟨⟨(A,B),hA,(Finset.mem_erase.mp hB).2,(Finset.mem_erase.mp hB).1.symm⟩⟩

private theorem ordered_of_separated (L R : Finset (Equiv.Perm I))
    (x : I) (k : Key I) (next : I → Key I)
    (room : ∃ i : I, i ≠ x)
    (hn : Nonempty (States L R))
    (hL : ∀ B ∈ R, Separated (L.erase B)) (hR : ∀ A ∈ L, Separated (R.erase A)) :
    (∃ decode : I × I → I,
      (fun p : States L R => target x p.val) =
        decode ∘ (fun p : States L R => transcript k next p.val)) ↔
      k = (false,x) ∧ ∀ t, Reachable L R x t → next t = (true,t) := by
  classical
  let _ : Nonempty (States L R) := hn
  refine (target_recovery_criterion (fun p : States L R => transcript k next p.val)
    (fun p => target x p.val)).1.trans ?_
  have contradictL
      (sound : ∀ ⦃p q : States L R⦄, transcript k next p.val = transcript k next q.val →
        target x p.val = target x q.val)
      (B : Equiv.Perm I) (hB : B ∈ R) (i : I) (hix : i ≠ x)
      (same : ∀ A ∈ L.erase B, ∀ A' ∈ L.erase B, A i = A' i →
        transcript k next (A,B) = transcript k next (A',B)) : False := by
    obtain ⟨A,hA,A',hA',he,hne⟩ := hL B hB i x hix
    have pA := Finset.mem_erase.mp hA
    have pA' := Finset.mem_erase.mp hA'
    let p : States L R := ⟨(A,B),pA.2,hB,pA.1⟩
    let q : States L R := ⟨(A',B),pA'.2,hB,pA'.1⟩
    exact hne (B.injective (sound (p := p) (q := q) (same A hA A' hA' he)))
  have contradictR
      (sound : ∀ ⦃p q : States L R⦄, transcript k next p.val = transcript k next q.val →
        target x p.val = target x q.val)
      (A : Equiv.Perm I) (hA : A ∈ L) (i : I) (hi : i ≠ A x)
      (same : ∀ B ∈ R.erase A, ∀ B' ∈ R.erase A, B i = B' i →
        transcript k next (A,B) = transcript k next (A,B')) : False := by
    obtain ⟨B,hB,B',hB',he,hne⟩ := hR A hA i (A x) hi
    have pB := Finset.mem_erase.mp hB
    have pB' := Finset.mem_erase.mp hB'
    let p : States L R := ⟨(A,B),hA,pB.2,pB.1.symm⟩
    let q : States L R := ⟨(A,B'),hA,pB'.2,pB'.1.symm⟩
    exact hne (sound (p := p) (q := q) (same B hB B' hB' he))
  obtain ⟨z,hzx⟩ := room
  constructor
  · intro sound
    have both (p : States L R) : k.1 ≠ (next (answer p.val k)).1 := by
      obtain ⟨⟨A,B⟩,hA,hB,_⟩ := p
      rcases k with ⟨side,i⟩
      cases side with
      | false =>
        intro hsame
        have hs : (next (A i)).1 = false := hsame.symm
        have hRoom : ∃ j : I, j ≠ A x := by
          by_cases hz : z = A x
          · exact ⟨x,fun he => hzx (hz.trans he.symm)⟩
          · exact ⟨z,hz⟩
        obtain ⟨j,hj⟩ := hRoom
        apply contradictR sound A hA j hj
        intro B₁ _ B₂ _ _
        simp [transcript,answer,hs]
      | true =>
        intro hsame
        have hs : (next (B i)).1 = true := hsame.symm
        apply contradictL sound B hB z hzx
        intro A₁ _ A₂ _ _
        simp [transcript,answer,hs]
    have false_first (i : I) (hk : k = (false,i))
        (A B : Equiv.Perm I) (hA : A ∈ L.erase B) (hB : B ∈ R) :
        (next (A i)).1 = true := by
      obtain ⟨hnA,hAL⟩ := Finset.mem_erase.mp hA
      have hn := both (⟨(A,B),hAL,hB,hnA⟩ : States L R)
      rw [hk] at hn
      change false ≠ (next (A i)).1 at hn
      cases e : (next (A i)).1 with
      | false => exact False.elim (hn e.symm)
      | true => rfl
    have hk : k = (false,x) := by
      obtain ⟨p⟩ := hn
      rcases k with ⟨side,i⟩
      cases side with
      | false =>
        congr 1
        by_contra hi
        have hB := p.property.2.1
        apply contradictL sound p.val.2 hB i hi
        intro A hA A' _ he
        have hs := false_first i rfl A p.val.2 hA hB
        simp [transcript,answer,← he,hs]
      | true =>
        exfalso
        have hB := p.property.2.1
        obtain ⟨A₁,h₁,A₂,h₂,_,hne⟩ := hL p.val.2 hB z x hzx
        have hw : ∃ A ∈ L.erase p.val.2, i ≠ A x := by
          by_cases h : i = A₁ x
          · exact ⟨A₂,h₂,fun he => hne (h.symm.trans he)⟩
          · exact ⟨A₁,h₁,h⟩
        obtain ⟨A,hA,hi⟩ := hw
        obtain ⟨hAB,hAL⟩ := Finset.mem_erase.mp hA
        apply contradictR sound A hAL i hi
        intro B hB' B' _ he
        have hm := Finset.mem_erase.mp hB'
        have hnB := both (⟨(A,B),hAL,hm.2,hm.1.symm⟩ : States L R)
        change true ≠ (next (B i)).1 at hnB
        have hs : (next (B i)).1 = false := by
          cases e : (next (B i)).1 with
          | false => rfl
          | true => exact False.elim (hnB e.symm)
        simp [transcript,answer,← he,hs]
    refine ⟨hk,?_⟩
    intro t ht
    rcases ht with ⟨p,hp⟩
    have hab : p.val.1 ∈ L.erase p.val.2 :=
      Finset.mem_erase.mpr ⟨p.property.2.2,p.property.1⟩
    have hb : (next t).1 = true := by
      rw [← hp]
      exact false_first x hk _ _ hab p.property.2.1
    rcases hq : next t with ⟨side,j⟩
    have hside : side = true := by simpa only [hq] using hb
    subst side
    by_contra hwrong
    have hnj : j ≠ p.val.1 x := by
      intro he
      apply hwrong
      exact congrArg (Prod.mk true) (he.trans hp)
    apply contradictR sound p.val.1 p.property.1 j hnj
    intro B _ B' _ e
    simp [transcript,answer,hk,hp,hq,e]
  · rintro ⟨rfl,hnext⟩ p q eq
    have eq₂ := congrArg Prod.snd eq
    have pnext := hnext _ ⟨p,rfl⟩
    have qnext := hnext _ ⟨q,rfl⟩
    simpa [transcript,answer,pnext,qnext,target] using eq₂


private theorem spare (hn : 3 ≤ Fintype.card I) (a b : I) :
    ∃ c : I, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have hs : (Finset.univ : Finset I) ⊆ {a,b} := by
    intro i _
    by_cases ha : i = a
    · simp [ha]
    · simp [h i ha]
  have hc := Finset.card_le_card hs
  have ht : ({a,b} : Finset I).card ≤ 2 := by
    calc
      _ ≤ ({b} : Finset I).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  rw [Finset.card_univ] at hc
  omega

/-- Above the pool-size threshold the two composition entries must be queried in order.
The second-key obligation ranges over reachable first answers. -/
theorem exact_order_of_large_pools
    (hn : 3 ≤ Fintype.card I) (L R : Finset (Equiv.Perm I)) (x : I)
    (hL : threshold (I := I) + (if Disjoint L R then 0 else 1) < L.card)
    (hR : threshold (I := I) + (if Disjoint L R then 0 else 1) < R.card)
    (k : Key I) (next : I → Key I) :
    (∃ decode : I × I → I,
      (fun p : States L R => target x p.val) =
        decode ∘ (fun p : States L R => transcript k next p.val)) ↔
      k = (false,x) ∧ ∀ t, Reachable L R x t → next t = (true,t) := by
  have hLe (B : Equiv.Perm I) (hB : B ∈ R) :
      threshold (I := I) < (L.erase B).card := by
    by_cases hd : Disjoint L R
    · have hbL : B ∉ L := fun hb => Finset.disjoint_left.mp hd hb hB
      rw [Finset.erase_eq_of_notMem hbL]
      simpa [hd] using hL
    · exact erased_large _ B (by simpa [hd] using hL)
  have hRe (A : Equiv.Perm I) (hA : A ∈ L) :
      threshold (I := I) < (R.erase A).card := by
    by_cases hd : Disjoint L R
    · rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hA)]
      simpa [hd] using hR
    · exact erased_large _ A (by simpa [hd] using hR)
  have hLn : L.Nonempty := Finset.card_pos.mp (by omega)
  have hN := inhabited_of_erased L R hLn (fun A hA => Finset.card_pos.mp
    (Nat.zero_lt_of_lt (hRe A hA)))
  obtain ⟨z,hzx,_⟩ := spare hn x x
  exact ordered_of_separated L R x k next ⟨z,hzx⟩ hN
    (fun B hB i j hij => collision _ (hLe B hB) i j hij)
    (fun A hA i j hij => collision _ (hRe A hA) i j hij)

private theorem constraint_card (x j : I) (hxj : x ≠ j) (f : I → I)
    (hf : ∀ a, f a ≠ a) :
    (Finset.univ.filter (fun p : Equiv.Perm I => p x = f (p j))).card =
      threshold (I := I) := by
  let P := Finset.univ.filter (fun p : Equiv.Perm I => p x = f (p j))
  have split := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Equiv.Perm I => p j) (s := P) (t := Finset.univ)
    (by simp : Set.MapsTo (fun p : Equiv.Perm I => p j) ↑P ↑(Finset.univ : Finset I))
  change P.card = _
  rw [split,threshold]
  have fiber (a : I) : P.filter (fun p => p j = a) =
       Finset.univ.filter (fun p : Equiv.Perm I => p j = a ∧ p x = f a) := by
    ext p
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂,h₁.trans (congrArg f h₂)⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂.trans (congrArg f h₁).symm,h₁⟩
  simp_rw [fiber, pair_card j x _ _ hxj.symm (hf _).symm]
  simp

/-- At the common-pool boundary, a legal and reachable second key can depart from
the composition without losing exact recovery. -/
theorem sharply_recoverable (hn : 3 ≤ Fintype.card I) (x j : I) (hxj : x ≠ j) :
    ∃ S : Finset (Equiv.Perm I), S.card = threshold (I := I) + 1 ∧
      ∃ next : I → Key I, Reachable S S x x ∧ next x = (true,j) ∧
        ∃ decode : I × I → I,
          (fun p : States S S => target x p.val) =
            decode ∘ (fun p : States S S => transcript (false,x) next p.val) := by
  obtain ⟨r,hrx,hrj⟩ := spare hn x j
  let f : I → I := fun a => if a = j then r else j
  have hf (a : I) : f a ≠ a := by
    by_cases ha : a = j
    · simp [f,ha,hrj]
    · simp [f,ha,Ne.symm ha]
  have hfx (a : I) : f a ≠ x := by
    by_cases ha : a = j <;> simp [f,ha,hrx,hxj.symm]
  let P : Finset (Equiv.Perm I) := Finset.univ.filter (fun p : Equiv.Perm I => p x = f (p j))
  let S := insert (1 : Equiv.Perm I) P
  have hP : P.card = threshold (I := I) := constraint_card x j hxj f hf
  have hOne : (1 : Equiv.Perm I) ∉ P := by
    intro h
    have h' : x = f j := by simpa [P] using h
    exact hfx j h'.symm
  have hcard : S.card = threshold (I := I) + 1 := by
    rw [show S = insert 1 P from rfl,Finset.card_insert_of_notMem hOne,hP]
  let next : I → Key I := fun t => if t=x then (true,j) else (true,t)
  let decode : I × I → I := fun t => if t.1=x then f t.2 else t.2
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (hP ▸ cardinal_nonzero x)
  have hBne : (1 : Equiv.Perm I) ≠ B := fun he => hOne (he.symm ▸ hB)
  have reach : Reachable S S x x :=
    ⟨⟨(1,B),Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hB,hBne⟩,rfl⟩
  refine ⟨S,hcard,next,reach,by simp [next],decode,?_⟩
  funext p
  have hA := p.property.1
  have hB := p.property.2.1
  have hAB := p.property.2.2
  by_cases ht : p.val.1 x = x
  · have hAid : p.val.1 = 1 := by
      rcases Finset.mem_insert.mp hA with h | h
      · exact h
      · have hd := (Finset.mem_filter.mp h).2
        exact False.elim (hfx _ (hd.symm.trans ht))
    have hBmem : p.val.2 ∈ P := by
      rcases Finset.mem_insert.mp hB with h | h
      · exact False.elim (hAB (hAid.trans h.symm))
      · exact h
    have hb := (Finset.mem_filter.mp hBmem).2
    simp [target,transcript,answer,next,decode,ht,hb]
  · simp [target,transcript,answer,next,decode,ht]

end D5.S3.ConceptDynamics.Coding.DecisionTrees.RestrictedPermutationQueryOrder
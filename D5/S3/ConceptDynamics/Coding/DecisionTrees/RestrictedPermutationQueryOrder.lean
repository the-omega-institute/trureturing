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
import Mathlib.SetTheory.Cardinal.Finite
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

omit [Fintype I] [DecidableEq I] in
private theorem pair_exists (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ p : Equiv.Perm I, p i = a ∧ p j = b := by
  let f : Bool → I := fun t => if t then j else i
  let g : Bool → I := fun t => if t then b else a
  have hf : Function.Injective f := Bool.injective_iff.mpr hij
  have hg : Function.Injective g := Bool.injective_iff.mpr hab
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p,hp false,hp true⟩

/-- A prescribed two-entry fiber has the cardinality of permutations of the
complement of the two inputs. -/
private theorem two_entry_fiber_card (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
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

/-- One specified entry has a factorial-sized fiber. A distinct companion
input permits the partition into two-entry fibers. -/
private theorem one_entry_fiber_card (i j a : I) (hij : i ≠ j) :
    (Finset.univ.filter (fun p : Equiv.Perm I => p i = a)).card =
      (Fintype.card I - 1).factorial := by
  let P := Finset.univ.filter (fun p : Equiv.Perm I => p i = a)
  have split := Finset.card_eq_sum_card_fiberwise
    (s := P) (t := Finset.univ.erase a) (f := fun p : Equiv.Perm I => p j) (by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hn : p j ≠ a := by
        rw [← hp']
        exact fun e => hij (p.injective e.symm)
      exact Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩)
  have fiber (b : I) : P.filter (fun p => p j = b) =
      Finset.univ.filter (fun p : Equiv.Perm I => p i = a ∧ p j = b) := by
    ext p
    simp [P]
  have hn : 2 ≤ Fintype.card I := by
    have hc := Finset.card_le_univ (s := ({i,j} : Finset I))
    simpa [Finset.card_insert_of_notMem (show i ∉ ({j} : Finset I) from by simp [hij])] using hc
  change P.card = _
  rw [split]
  calc
    ∑ b ∈ Finset.univ.erase a, (P.filter fun p => p j = b).card =
        ∑ _ ∈ Finset.univ.erase a, (Fintype.card I - 2).factorial := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [fiber, two_entry_fiber_card i j a b hij (Finset.mem_erase.mp hb).1.symm]
    _ = (Fintype.card I - 1) * (Fintype.card I - 2).factorial := by simp
    _ = (Fintype.card I - 1).factorial := by
      have he : Fintype.card I - 1 = (Fintype.card I - 2) + 1 := by omega
      conv_rhs => rw [he, Nat.factorial_succ]
      rw [← he]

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
        rw [← two_entry_fiber_card i j a (p j) hij hab]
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
    (hL : Separated L)
    (hLvary : ∀ B ∈ R, ∃ A ∈ L.erase B, ∃ A' ∈ L.erase B, A x ≠ A' x)
    (hrich : ∀ A A' : Equiv.Perm I, ∃ B ∈ R, B ≠ A ∧ B ≠ A')
    (hR : ∀ A ∈ L, Separated (R.erase A)) :
    (∃ decode : I × I → I,
      (fun p : States L R => target x p.val) =
        decode ∘ (fun p : States L R => transcript k next p.val)) ↔
      k = (false,x) ∧ ∀ t, Reachable L R x t → next t = (true,t) := by
  classical
  let _ : Nonempty (States L R) := hn
  refine (target_recovery_criterion (fun p : States L R => transcript k next p.val)
    (fun p => target x p.val)).1.trans ?_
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
        obtain ⟨A₁,h₁,A₂,h₂,hne⟩ := hLvary B hB
        obtain ⟨hd₁,hm₁⟩ := Finset.mem_erase.mp h₁
        obtain ⟨hd₂,hm₂⟩ := Finset.mem_erase.mp h₂
        let p : States L R := ⟨(A₁,B),hm₁,hB,hd₁⟩
        let q : States L R := ⟨(A₂,B),hm₂,hB,hd₂⟩
        have htrace : transcript (true,i) next p.val = transcript (true,i) next q.val := by
          simp [p,q,transcript,answer,hs]
        exact hne (B.injective (sound htrace))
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
        obtain ⟨A,hA,A',hA',he,hne⟩ := hL i x hi
        obtain ⟨B,hB,hnA,hnA'⟩ := hrich A A'
        let p : States L R := ⟨(A,B),hA,hB,hnA.symm⟩
        let q : States L R := ⟨(A',B),hA',hB,hnA'.symm⟩
        have hs := false_first i rfl A B (Finset.mem_erase.mpr ⟨hnA.symm,hA⟩) hB
        have htrace : transcript (false,i) next p.val = transcript (false,i) next q.val := by
          simp [p,q,transcript,answer,← he,hs]
        exact hne (B.injective (sound htrace))
      | true =>
        exfalso
        have hB := p.property.2.1
        obtain ⟨A₁,h₁,A₂,h₂,hne⟩ := hLvary p.val.2 hB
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


omit [DecidableEq I] in
private theorem spare (hn : 3 ≤ Fintype.card I) (a b : I) :
    ∃ c : I, c ≠ a ∧ c ≠ b := by
  apply ENat.exists_ne_ne_of_three_le _ a b
  rw [ENat.card_eq_coe_fintype_card]
  exact ENat.natCast_le_natCast.mpr hn

private theorem varying_after_erase
    (L : Finset (Equiv.Perm I)) (x z : I) (hzx : z ≠ x)
    (hL : threshold (I := I) < L.card) (B : Equiv.Perm I) :
    ∃ A ∈ L.erase B, ∃ A' ∈ L.erase B, A x ≠ A' x := by
  let P := L.erase B
  have hP : threshold (I := I) ≤ P.card := by
    by_cases hB : B ∈ L
    · have he : P.card + 1 = L.card := Finset.card_erase_add_one hB
      omega
    · change threshold (I := I) ≤ (L.erase B).card
      rw [Finset.erase_eq_of_notMem hB]
      exact hL.le
  by_contra! h
  obtain ⟨A,hA⟩ := Finset.card_pos.mp ((cardinal_nonzero x).trans_le hP)
  let y := A x
  have same (p : Equiv.Perm I) (hp : p ∈ P) : p x = y := h p hp A hA
  have bound : P.card ≤ (Fintype.card I - 1).factorial := by
    rw [← one_entry_fiber_card x z y hzx.symm]
    exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,same p hp⟩
  have hn : 2 ≤ Fintype.card I := by
    have hc := Finset.card_le_univ (s := ({z,x} : Finset I))
    simpa [Finset.card_insert_of_notMem (show z ∉ ({x} : Finset I) from by simp [hzx])] using hc
  have he : Fintype.card I - 1 = (Fintype.card I - 2) + 1 := by omega
  have hcard : Fintype.card I - 1 < Fintype.card I :=
    Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨x⟩) (by decide)
  have strict := Nat.mul_lt_mul_of_pos_right hcard (Nat.factorial_pos (Fintype.card I - 2))
  have bound' : P.card ≤ (Fintype.card I - 1) * (Fintype.card I - 2).factorial := by
    rw [he, ← Nat.factorial_succ, ← he]
    exact bound
  exact (not_lt_of_ge (bound'.trans' hP)) strict

/-- With a legal right partner for every left table, reachability is exactly
attainment by a member of the left pool. -/
theorem reachable_iff (L R : Finset (Equiv.Perm I)) (x t : I)
    (h : ∀ A ∈ L, (R.erase A).Nonempty) :
    Reachable L R x t ↔ ∃ A ∈ L, A x = t := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.val.1,p.property.1,hp⟩
  · rintro ⟨A,hA,hAx⟩
    obtain ⟨B,hB⟩ := h A hA
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hB
    exact ⟨⟨(A,B),hA,hm,hne.symm⟩,hAx⟩

/-- Above the pool-size threshold the two composition entries must be queried in order.
Only the right pool needs the extra unit when the pools overlap. -/
theorem exact_order_of_large_pools
    (hn : 3 ≤ Fintype.card I) (L R : Finset (Equiv.Perm I)) (x : I)
    (hL : threshold (I := I) < L.card)
    (hR : threshold (I := I) + (if Disjoint L R then 0 else 1) < R.card)
    (k : Key I) (next : I → Key I) :
    (∃ decode : I × I → I,
      (fun p : States L R => target x p.val) =
        decode ∘ (fun p : States L R => transcript k next p.val)) ↔
      k = (false,x) ∧ ∀ t, (∃ A ∈ L, A x = t) → next t = (true,t) := by
  have hRe (A : Equiv.Perm I) (hA : A ∈ L) :
      threshold (I := I) < (R.erase A).card := by
    by_cases hd : Disjoint L R
    · rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hA)]
      simpa [hd] using hR
    · exact erased_large _ A (by simpa [hd] using hR)
  have hLn : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRn (A : Equiv.Perm I) (hA : A ∈ L) : (R.erase A).Nonempty :=
    Finset.card_pos.mp (Nat.zero_lt_of_lt (hRe A hA))
  have hN := inhabited_of_erased L R hLn hRn
  have hthreshold : 3 ≤ threshold (I := I) := by
    rw [threshold]
    exact hn.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have right_room (A A' : Equiv.Perm I) : ∃ B ∈ R, B ≠ A ∧ B ≠ A' := by
    by_contra! h
    have hs : R ⊆ {A,A'} := fun p hp => by
      by_cases he : p = A
      · simp [he]
      · simp [h p hp he]
    have hc := (Finset.card_le_card hs).trans (Finset.card_insert_le ..)
    have hc' : R.card ≤ 2 := by simpa using hc
    omega
  obtain ⟨z,hzx,_⟩ := spare hn x x
  have main := ordered_of_separated L R x k next ⟨z,hzx⟩ hN
    (fun i j hij => collision _ hL i j hij)
    (fun B _ => varying_after_erase L x z hzx hL B)
    right_room (fun A hA i j hij => collision _ (hRe A hA) i j hij)
  simpa only [reachable_iff L R x _ hRn] using main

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
  simp_rw [fiber, two_entry_fiber_card j x _ _ hxj.symm (hf _).symm]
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

/-- The disjoint-pool strict threshold is sharp even when both pools have size
exactly the threshold. -/
theorem sharply_recoverable_disjoint (hn : 3 ≤ Fintype.card I) (x j : I) (hxj : x ≠ j) :
    ∃ L R : Finset (Equiv.Perm I), Disjoint L R ∧
      L.card = threshold (I := I) ∧ R.card = threshold (I := I) ∧
      ∃ next : I → Key I, Reachable L R x x ∧ next x = (true,j) ∧
        ∃ decode : I × I → I,
          (fun p : States L R => target x p.val) =
            decode ∘ (fun p : States L R => transcript (false,x) next p.val) := by
  classical
  obtain ⟨r,hrx,hrj⟩ := spare hn x j
  let f : I → I := fun a => if a = j then r else j
  have hf (a : I) : f a ≠ a := by
    by_cases ha : a = j
    · simp [f,ha,hrj]
    · simp [f,ha,Ne.symm ha]
  have hfx (a : I) : f a ≠ x := by
    by_cases ha : a = j <;> simp [f,ha,hrx,hxj.symm]
  choose u hua huf using fun a => spare hn a (f a)
  let g : I → I := fun a => if a = j then x else u a
  have hg (a : I) : g a ≠ a := by
    by_cases ha : a = j
    · simp [g,ha,hxj]
    · simp [g,ha,hua]
  have hgf (a : I) : g a ≠ f a := by
    by_cases ha : a = j
    · simp [g,ha,Ne.symm (hfx j)]
    · simp [g,ha,huf]
  let L : Finset (Equiv.Perm I) := Finset.univ.filter (fun p : Equiv.Perm I => p x = g (p j))
  let R : Finset (Equiv.Perm I) := Finset.univ.filter (fun p : Equiv.Perm I => p x = f (p j))
  have hL : L.card = threshold (I := I) := constraint_card x j hxj g hg
  have hR : R.card = threshold (I := I) := constraint_card x j hxj f hf
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpL hpR
    exact hgf _ ((Finset.mem_filter.mp hpL).2.symm.trans (Finset.mem_filter.mp hpR).2)
  have hOne : (1 : Equiv.Perm I) ∈ L := by simp [L,g]
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (hR ▸ cardinal_nonzero x)
  have hne : (1 : Equiv.Perm I) ≠ B := fun he =>
    Finset.disjoint_left.mp hd hOne (he.symm ▸ hB)
  let next : I → Key I := fun t => if t=x then (true,j) else (true,t)
  let decode : I × I → I := fun t => if t.1=x then f t.2 else t.2
  refine ⟨L,R,hd,hL,hR,next,⟨⟨(1,B),hOne,hB,hne⟩,rfl⟩,by simp [next],decode,?_⟩
  funext p
  by_cases ht : p.val.1 x = x
  · have hb := (Finset.mem_filter.mp p.property.2.1).2
    simp [target,transcript,answer,next,decode,ht,hb]
  · simp [target,transcript,answer,next,decode,ht]

end D5.S3.ConceptDynamics.Coding.DecisionTrees.RestrictedPermutationQueryOrder
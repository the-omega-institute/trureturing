/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling
   mirror-E: none(waiver:symbolic-finite-preorder-proof)
   anchors: []
   utility: none
   digest: Prove shellability of the lattice-point poset of every finite preorder. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShellingOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Pure shelling of the preorder-polytope order complex

The facets are ordered by decreasing lexicographic order on their endpoints.
Within an endpoint block, the word order places letters that can donate a unit
to an earlier endpoint after the other letters. An adjacent swap within a block
or a last-letter exchange between blocks gives the required ridge.

The Lean theorem addresses the shellability part of Question 4.6 of Athanasiadis
and Chapoton, *Polytopes and posets associated to preorders*, p. 13
(<https://arxiv.org/pdf/2605.26916v1#page=13>).

## Cohen–Macaulay consequence

A finite pure shellable simplicial complex is Cohen–Macaulay over `ℤ` and over
every field. Applying this classical implication to the order complex gives the
Cohen–Macaulay conclusion for the lattice-point poset. This is a mathematical
consequence stated here in prose. See A. Björner, *Shellable and Cohen–Macaulay
partially ordered sets*, Trans. Amer. Math. Soc. 260 (1980), 159–183
(<https://doi.org/10.1090/S0002-9947-1980-0570784-2>) and the paragraph after
Proposition 4.5 in Athanasiadis–Chapoton.
-/

set_option autoImplicit false

namespace PreorderShelling

open MatrixEhrhartZeta (Point)

noncomputable section

variable {E : Type*}

local notation "V" => Vertex E
local notation "n" => Fintype.card E

section WordOrder

variable [DecidableEq E]

private theorem prefixContent_append (p q : List E) (k : ℕ) :
    prefixContent (p ++ q) k = content (p.take k) + prefixContent q (k - p.length) := by
  unfold prefixContent
  rw [List.take_append, content_append]

private theorem prefixContent_length_add_append (p q : List E) (k : ℕ) :
    prefixContent (p ++ q) (p.length + k) = content p + prefixContent q k := by
  unfold prefixContent
  rw [List.take_length_add_append, content_append]

private theorem prefixContent_append_cancel (p u v : List E) (k : ℕ) :
    prefixContent (p ++ u) (p.length + k) = prefixContent (p ++ v) (p.length + k) ↔
      prefixContent u k = prefixContent v k := by
  rw [prefixContent_length_add_append, prefixContent_length_add_append]
  constructor
  · intro h
    funext e
    exact Nat.add_left_cancel (congrFun h e)
  · intro h
    rw [h]

private theorem lex_common_prefix {r : E → E → Prop} {u v : List E}
    (h : List.Lex r u v) (hlen : u.length = v.length) :
    ∃ p x y xs ys, u = p ++ x :: xs ∧ v = p ++ y :: ys ∧ r x y := by
  induction h with
  | nil => simp at hlen
  | @rel x xs y ys hxy => exact ⟨[], x, y, xs, ys, rfl, rfl, hxy⟩
  | @cons a xs ys _ ih =>
    obtain ⟨p, x, y, us, vs, hu, hv, hxy⟩ := ih (by simpa using hlen)
    exact ⟨a :: p, x, y, us, vs, congrArg (List.cons a) hu, congrArg (List.cons a) hv, hxy⟩

/-- After the common list prefix, take the first positive length at which the
two tails have equal content. All global ranks strictly inside this interval
have different prefix content. -/
private theorem common_prefix_next_common_content {r : E → E → Prop} {u v : List E}
    (hirr : ∀ x, ¬ r x x) (hlex : List.Lex r u v)
    (hlen : u.length = v.length) (hend : content u = content v) :
    ∃ p x y xs ys m,
      u = p ++ x :: xs ∧ v = p ++ y :: ys ∧ r x y ∧ x ≠ y ∧
      0 < m ∧ m ≤ (y :: ys).length ∧
      prefixContent (x :: xs) m = prefixContent (y :: ys) m ∧
      ∀ k, p.length < k → k < p.length + m → prefixContent u k ≠ prefixContent v k := by
  classical
  obtain ⟨p, x, y, xs, ys, hu, hv, hxy⟩ := lex_common_prefix hlex hlen
  have hne : x ≠ y := fun h => hirr y (h ▸ hxy)
  have htailLength : (x :: xs).length = (y :: ys).length := by
    rw [hu, hv, List.length_append, List.length_append] at hlen
    exact Nat.add_left_cancel hlen
  have htailContent : content (x :: xs) = content (y :: ys) := by
    rw [hu, hv, content_append, content_append] at hend
    funext e
    exact Nat.add_left_cancel (congrFun hend e)
  have hfull : 0 < (y :: ys).length ∧
      prefixContent (x :: xs) (y :: ys).length = prefixContent (y :: ys) (y :: ys).length := by
    refine ⟨by simp, ?_⟩
    simpa only [prefixContent, List.take_of_length_le htailLength.le, List.take_length]
      using htailContent
  have hex : ∃ m, 0 < m ∧ prefixContent (x :: xs) m = prefixContent (y :: ys) m :=
    ⟨(y :: ys).length, hfull⟩
  let m := Nat.find hex
  have hm : 0 < m ∧ prefixContent (x :: xs) m = prefixContent (y :: ys) m :=
    Nat.find_spec hex
  have hmle : m ≤ (y :: ys).length := Nat.find_min' hex hfull
  refine ⟨p, x, y, xs, ys, m, hu, hv, hxy, hne, hm.1, hmle, hm.2, ?_⟩
  intro k hpk hkm heq
  have hk : p.length + (k - p.length) = k := by omega
  apply Nat.find_min hex (show k - p.length < m by omega)
  refine ⟨by omega, (prefixContent_append_cancel p (x :: xs) (y :: ys) _).mp ?_⟩
  simpa only [← hu, ← hv, hk] using heq

private theorem adjacent_of_not_isChain {r : E → E → Prop} {s : List E}
    (h : ¬ s.IsChain r) :
    ∃ p x y t, s = p ++ x :: y :: t ∧ ¬ r x y := by
  obtain ⟨i, hi, hxy⟩ := List.exists_not_getElem_of_not_isChain h
  have hi' : i < s.length := by omega
  refine ⟨s.take i, s[i]'hi', s[i + 1], s.drop (i + 2), ?_, hxy⟩
  calc
    s = s.take i ++ s.drop i := (List.take_append_drop i s).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hi]

private theorem content_swap (p s : List E) (x y : E) :
    content (p ++ y :: x :: s) = content (p ++ x :: y :: s) := by
  funext e
  exact (List.Perm.append_left p (List.Perm.swap x y s)).count_eq e

/-- Swapping two different adjacent letters changes the prefix content exactly
at the rank immediately after the first of the two letters. -/
private theorem prefixContent_swap_eq_iff (p s : List E) {x y : E} (hxy : x ≠ y) (k : ℕ) :
    prefixContent (p ++ y :: x :: s) k = prefixContent (p ++ x :: y :: s) k ↔
      k ≠ p.length + 1 := by
  constructor
  · rintro h rfl
    rw [prefixContent_length_add_append, prefixContent_length_add_append] at h
    have hx := congrFun h x
    change p.count x + ([y] : List E).count x = p.count x + ([x] : List E).count x at hx
    simp [Ne.symm hxy] at hx
  · intro hk
    rw [prefixContent_append, prefixContent_append]
    by_cases hle : k ≤ p.length
    · simp [prefixContent, Nat.sub_eq_zero_of_le hle]
    · have hsub : k - p.length = (k - p.length - 2) + 2 := by omega
      have htwo (t : ℕ) :
          prefixContent (y :: x :: s) (t + 2) = prefixContent (x :: y :: s) (t + 2) := by
        change content (y :: x :: s.take t) = content (x :: y :: s.take t)
        exact content_swap [] (s.take t) x y
      rw [hsub, htwo]

variable [Fintype E] [Preorder E]

private theorem EarlierEndpoint.ne {index : E ≃ Fin (Fintype.card E)} {b a : E → ℕ}
    (h : EarlierEndpoint index b a) : b ≠ a := by
  intro heq
  obtain ⟨e, _, he⟩ := h
  exact (ne_of_lt he) (congrFun heq e).symm

private def Donor (index : E ≃ Fin (Fintype.card E)) (a : E → ℕ) (y : E) : Prop :=
  0 < a y ∧ ∃ x, Point 1 (transfer a x y) ∧
    EarlierEndpoint index (transfer a x y) a

private def letterKey (index : E ≃ Fin (Fintype.card E)) (a : E → ℕ) (y : E) :
    ℕ ×ₗ Fin (Fintype.card E) := by
  classical
  exact toLex (if Donor index a y then 1 else 0, index y)

private theorem letterKey_lt_of_not_donor {index : E ≃ Fin (Fintype.card E)} {a : E → ℕ}
    {x y : E} (hx : ¬ Donor index a x) (hy : Donor index a y) :
    letterKey index a x < letterKey index a y := by
  simp [letterKey, Prod.Lex.toLex_lt_toLex, hx, hy]

private def EarlierWord (index : E ≃ Fin (Fintype.card E)) (u v : Word E) : Prop :=
  EarlierEndpoint index (content u.val) (content v.val) ∨
    (content u.val = content v.val ∧
      List.Lex (fun x y => letterKey index (content v.val) x < letterKey index (content v.val) y)
        u.val v.val)

/-- An earlier word shares a ridge with the current word, omitting a vertex
absent from the given earlier word. -/
private def HasEarlierRidge (index : E ≃ Fin (Fintype.card E)) (u v : Word E) : Prop :=
  ∃ w, EarlierWord index w v ∧
    ∃ z ∈ facet v, z ∉ facet u ∧ facet w ∩ facet v = (facet v).erase z

private theorem ridge_of_prefix_replacement {index : E ≃ Fin (Fintype.card E)} {u v w : Word E}
    (hw : EarlierWord index w v) {k : ℕ} (hk : k ≤ Fintype.card E)
    (hu : prefixContent u.val k ≠ prefixContent v.val k)
    (hne : prefixContent w.val k ≠ prefixContent v.val k)
    (heq : ∀ j, j ≤ Fintype.card E → j ≠ k → prefixContent w.val j = prefixContent v.val j) :
    HasEarlierRidge index u v := by
  let i : Fin (Fintype.card E + 1) := ⟨k, by omega⟩
  refine ⟨w, hw, «prefix» v i, mem_facet_iff.mpr ⟨i, rfl⟩, ?_, ?_⟩
  · intro hz
    exact hu (congrArg Subtype.val ((prefix_mem_facet_iff u v i).mp hz))
  · apply facet_inter_eq_erase w v i
    · exact fun h => hne (congrArg Subtype.val h)
    · intro j hj
      exact Subtype.ext (heq j.val (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h)))

private theorem ridge_of_descent {index : E ≃ Fin (Fintype.card E)} {u v : Word E}
    {p s : List E} {x y : E} (hv : v.val = p ++ x :: y :: s)
    (hdesc : letterKey index (content v.val) y < letterKey index (content v.val) x)
    (hu : prefixContent u.val (p.length + 1) ≠ prefixContent v.val (p.length + 1)) :
    HasEarlierRidge index u v := by
  have hlength : (p ++ x :: y :: s).length = Fintype.card E :=
    (congrArg List.length hv.symm).trans v.property.1
  have hcontent : content (p ++ y :: x :: s) = content v.val :=
    (content_swap p s x y).trans (congrArg content hv.symm)
  let w : Word E := ⟨p ++ y :: x :: s, by simpa using hlength, by
    rw [hcontent]
    exact v.property.2⟩
  have hw : EarlierWord index w v := by
    refine Or.inr ⟨hcontent, ?_⟩
    let r (a b : E) := letterKey index (content v.val) a < letterKey index (content v.val) b
    change List.Lex r (p ++ y :: x :: s) v.val
    exact Eq.mpr (congrArg (List.Lex r (p ++ y :: x :: s)) hv)
      (List.Lex.append_left r (List.Lex.rel hdesc) p)
  have hxy : x ≠ y := by
    rintro rfl
    exact (lt_irrefl _) hdesc
  have hk : p.length + 1 ≤ Fintype.card E := by
    simp only [List.length_append, List.length_cons] at hlength
    omega
  refine ridge_of_prefix_replacement hw hk hu ?_ ?_
  · change prefixContent (p ++ y :: x :: s) (p.length + 1) ≠
      prefixContent v.val (p.length + 1)
    rw [hv]
    exact fun heq => (prefixContent_swap_eq_iff p s hxy (p.length + 1)).mp heq rfl
  · intro j _ hj
    change prefixContent (p ++ y :: x :: s) j = prefixContent v.val j
    rw [hv]
    exact (prefixContent_swap_eq_iff p s hxy j).mpr hj

private theorem earlier_ridge_same_endpoint {index : E ≃ Fin (Fintype.card E)} {u v : Word E}
    (hend : content u.val = content v.val)
    (hlex : List.Lex (fun x y => letterKey index (content v.val) x <
      letterKey index (content v.val) y) u.val v.val) :
    HasEarlierRidge index u v := by
  let key := letterKey index (content v.val)
  obtain ⟨p, x, y, xs, ys, m, _, hv, hxy, hne, hm, hmle, hsegment, hinterior⟩ :=
    common_prefix_next_common_content (fun a => lt_irrefl (key a)) hlex
      (u.property.1.trans v.property.1.symm) hend
  have hxmem : x ∈ (y :: ys).take m := by
    apply List.count_pos_iff.mp
    change 0 < prefixContent (y :: ys) m x
    rw [← hsegment]
    exact List.count_pos_iff.mpr (by rw [List.take_cons hm]; exact List.mem_cons_self)
  have hnot : ¬ ((y :: ys).take m).IsChain (fun a b => key a ≤ key b) := by
    rw [List.take_cons hm] at hxmem ⊢
    intro hchain
    letI : IsTrans E (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
    rcases List.mem_cons.mp hxmem with heq | hmem
    · exact hne heq
    · exact (not_le_of_gt hxy) (hchain.rel_cons hmem)
  obtain ⟨q, a, b, s, hs, hab⟩ := adjacent_of_not_isChain hnot
  have hv' : v.val = (p ++ q) ++ a :: b :: (s ++ (y :: ys).drop m) := by
    calc
      v.val = p ++ y :: ys := hv
      _ = p ++ ((y :: ys).take m ++ (y :: ys).drop m) := by rw [List.take_append_drop]
      _ = _ := by rw [hs]; simp only [List.append_assoc, List.cons_append]
  apply ridge_of_descent hv' (lt_of_not_ge hab)
  have hlen := congrArg List.length hs
  simp only [List.length_append, List.length_cons] at hlen
  have htake := List.length_take_of_le (l := y :: ys) hmle
  apply hinterior
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega

private theorem ridge_of_last_donor {index : E ≃ Fin (Fintype.card E)} {u v : Word E}
    {p : List E} {y : E} (hv : v.val = p ++ [y]) (hy : Donor index (content v.val) y)
    (hend : content u.val ≠ content v.val) : HasEarlierRidge index u v := by
  obtain ⟨_, x, hfeasible, hearlier⟩ := hy
  have hp : p.length + 1 = Fintype.card E := by
    simpa only [hv, List.length_append, List.length_cons, List.length_nil] using v.property.1
  have hcontent : content (p ++ [x]) = transfer (content v.val) x y := by
    rw [content_replace_last p x y, hv]
  let w : Word E := ⟨p ++ [x], by simpa using hp, by
    rw [hcontent]
    exact hfeasible⟩
  have hw : EarlierEndpoint index (content w.val) (content v.val) := by
    change EarlierEndpoint index (content (p ++ [x])) (content v.val)
    rw [hcontent]
    exact hearlier
  refine ridge_of_prefix_replacement (Or.inl hw) le_rfl ?_ ?_ ?_
  · simpa only [prefixContent_full] using hend
  · simpa only [prefixContent_full] using EarlierEndpoint.ne hw
  · intro j hj hjne
    have hjp : j ≤ p.length := by omega
    change prefixContent (p ++ [x]) j = prefixContent v.val j
    rw [hv]
    simp only [prefixContent, List.take_append_of_le_length hjp]

private theorem earlier_ridge_distinct_endpoints {index : E ≃ Fin (Fintype.card E)}
    {u v : Word E} (hearlier : EarlierEndpoint index (content u.val) (content v.val)) :
    HasEarlierRidge index u v := by
  classical
  have hend := EarlierEndpoint.ne hearlier
  obtain ⟨x, hbefore, hx⟩ := hearlier
  obtain ⟨y, _, hyCount, hfeasible, htransfer⟩ :=
    exchange_at_first_difference index v.property.2 u.property.2
      ((rank_content v.val).trans v.property.1) hbefore hx
  have hyDonor : Donor index (content v.val) y := ⟨by omega, x, hfeasible, htransfer⟩
  let common (k : ℕ) := prefixContent u.val k = prefixContent v.val k
  let c := Nat.findGreatest common (Fintype.card E)
  have hc : c ≤ Fintype.card E := Nat.findGreatest_le _
  have hcommon : common c :=
    Nat.findGreatest_spec (P := common) (Nat.zero_le _)
      (show common 0 by simp [common, prefixContent])
  have hafter (k : ℕ) (hck : c < k) (hkn : k ≤ Fintype.card E) :
      prefixContent u.val k ≠ prefixContent v.val k :=
    Nat.findGreatest_is_greatest (P := common) hck hkn
  let p := v.val.take c
  let suffix := v.val.drop c
  have hv : v.val = p ++ suffix := (List.take_append_drop c v.val).symm
  have hp : p.length = c := List.length_take_of_le (l := v.val) (by
    rw [v.property.1]
    exact hc)
  -- The common prefix uses at most the earlier endpoint's count of the donor.
  have hySuffix : y ∈ suffix := by
    apply List.count_pos_iff.mp
    have hle := prefixContent_le_content u.val c y
    have heq : prefixContent u.val c y = prefixContent v.val c y := congrFun hcommon y
    have hcount : content v.val y = prefixContent v.val c y + suffix.count y :=
      congrFun (content_take_add_drop v.val c) y
    omega
  have hsuffix : suffix ≠ [] := by
    intro h
    simpa [h] using hySuffix
  let last := suffix.getLast hsuffix
  let init := suffix.dropLast
  have hs : init ++ [last] = suffix := List.dropLast_append_getLast hsuffix
  by_cases hlast : Donor index (content v.val) last
  · have hv' : v.val = (p ++ init) ++ [last] := by rw [List.append_assoc, hs, hv]
    exact ridge_of_last_donor hv' hlast hend
  · -- If every adjacent step preserved donor membership, the final letter would be a donor.
    let r (a b : E) := Donor index (content v.val) a → Donor index (content v.val) b
    letI : IsTrans E r := ⟨fun _ _ _ hab hbc ha => hbc (hab ha)⟩
    have hnot : ¬ suffix.IsChain r := by
      intro hchain
      have hpair := List.isChain_iff_pairwise.mp hchain
      rw [← hs] at hpair
      have hyMem : y ∈ init ++ [last] := hs.symm ▸ hySuffix
      have hyInit : y ∈ init := by
        rcases List.mem_append.mp hyMem with hy | hy
        · exact hy
        · have heq : y = last := List.mem_singleton.mp hy
          exact (hlast (heq ▸ hyDonor)).elim
      exact hlast ((List.pairwise_append.mp hpair).2.2 y hyInit last (by simp) hyDonor)
    obtain ⟨q, a, b, s, hsplit, hab⟩ := adjacent_of_not_isChain hnot
    change ¬ (Donor index (content v.val) a → Donor index (content v.val) b) at hab
    have ha : Donor index (content v.val) a := by
      by_contra h
      exact hab (fun ha => (h ha).elim)
    have hb : ¬ Donor index (content v.val) b := fun hb => hab (fun _ => hb)
    have hv' : v.val = (p ++ q) ++ a :: b :: s := by
      rw [List.append_assoc, ← hsplit, hv]
    apply ridge_of_descent hv' (letterKey_lt_of_not_donor hb ha)
    have hlen := congrArg List.length hv'
    simp only [v.property.1, List.length_append, List.length_cons] at hlen
    apply hafter
    · simp only [List.length_append]
      omega
    · simp only [List.length_append]
      omega

/-- The finite-list shelling pair step for Athanasiadis–Chapoton, Question 4.6. -/
private theorem earlier_ridge (index : E ≃ Fin (Fintype.card E))
    {u v : Word E} (h : EarlierWord index u v) : HasEarlierRidge index u v := by
  rcases h with hEndpoint | ⟨hend, hlex⟩
  · exact earlier_ridge_distinct_endpoints hEndpoint
  · exact earlier_ridge_same_endpoint hend hlex

private abbrev EndpointOrder (m : ℕ) := (Πₗ _i : Fin m, ℕ)ᵒᵈ

private def endpointKey (index : E ≃ Fin n) (a : E → ℕ) : EndpointOrder n :=
  OrderDual.toDual (toLex (a ∘ index.symm))

private theorem endpointKey_injective (index : E ≃ Fin n) :
    Function.Injective (endpointKey index) := by
  intro a b h
  funext e
  simp only [endpointKey, OrderDual.toDual_inj, toLex_inj] at h
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (index e)

private theorem endpointKey_lt_iff (index : E ≃ Fin n) {a b : E → ℕ} :
    endpointKey index b < endpointKey index a ↔ EarlierEndpoint index b a := by
  simp only [endpointKey, OrderDual.toDual_lt_toDual]
  change Pi.Lex (β := fun _ : Fin n => ℕ) (· < ·) (· < ·)
    (a ∘ index.symm) (b ∘ index.symm) ↔ _
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨index.symm i, fun e he => ?_, hlt⟩
    have he' : index e < i := by simpa only [Equiv.apply_symm_apply] using he
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi (index e) he'
  · rintro ⟨e, he, hlt⟩
    refine ⟨index e, fun i hi => ?_, ?_⟩
    · exact he (index.symm i) (by simpa only [Equiv.apply_symm_apply] using hi)
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hlt

private theorem letterKey_injective (index : E ≃ Fin n) (a : E → ℕ) :
    Function.Injective (letterKey index a) := by
  intro x y h
  apply index.injective
  exact congrArg (fun k : ℕ ×ₗ Fin n => (ofLex k).2) h

private theorem listLex_strictTotalOfKey {α β : Type*} [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) :
    IsStrictTotalOrder (List α) (List.Lex (fun a b => key a < key b)) := by
  letI : LinearOrder α := LinearOrder.lift' key hinj
  change IsStrictTotalOrder (List α) (· < ·)
  infer_instance

/-- Decreasing coordinate lexicographic order on endpoints, then lexicographic
order on words using the endpoint's donor key. -/
private theorem earlierWord_strictTotal (index : E ≃ Fin n) :
    IsStrictTotalOrder (Word E) (EarlierWord index) where
  irrefl u := by
    rintro (h | ⟨_, h⟩)
    · exact (lt_irrefl _) ((endpointKey_lt_iff index).mpr h)
    · let key := letterKey index (content u.val)
      letI := listLex_strictTotalOfKey key (letterKey_injective index (content u.val))
      exact irrefl_of (List.Lex (fun a b => key a < key b)) u.val h
  trans u v w huv hvw := by
    rcases huv with huv | ⟨huv, huvLex⟩
    · rcases hvw with hvw | ⟨hvw, _⟩
      · exact Or.inl ((endpointKey_lt_iff index).mp
          (lt_trans ((endpointKey_lt_iff index).mpr huv) ((endpointKey_lt_iff index).mpr hvw)))
      · exact Or.inl (hvw ▸ huv)
    · rcases hvw with hvw | ⟨hvw, hvwLex⟩
      · exact Or.inl (huv.symm ▸ hvw)
      · rw [hvw] at huvLex
        let key := letterKey index (content w.val)
        letI := listLex_strictTotalOfKey key (letterKey_injective index (content w.val))
        have h := IsTrans.trans (r := List.Lex (fun a b => key a < key b))
          u.val v.val w.val huvLex hvwLex
        exact Or.inr ⟨huv.trans hvw, h⟩
  trichotomous u v huv hvu := by
    rcases lt_trichotomy (endpointKey index (content u.val))
        (endpointKey index (content v.val)) with h | h | h
    · exact (huv (Or.inl ((endpointKey_lt_iff index).mp h))).elim
    · have hend := endpointKey_injective index h
      let key := letterKey index (content v.val)
      letI := listLex_strictTotalOfKey key (letterKey_injective index (content v.val))
      apply Subtype.ext
      exact Std.Trichotomous.trichotomous (r := List.Lex (fun a b => key a < key b))
        u.val v.val (fun h => huv (Or.inr ⟨hend, h⟩)) (fun h => by
          change List.Lex (fun a b => letterKey index (content v.val) a <
            letterKey index (content v.val) b) v.val u.val at h
          exact hvu (Or.inr ⟨hend.symm, hend.symm ▸ h⟩))
    · exact (hvu (Or.inl ((endpointKey_lt_iff index).mp h))).elim

end WordOrder

universe u

/-- The lattice-point poset of every finite preorder has a pure shelling.
The facets are the maximal chains, with one vertex at each rank from zero to
the size of the ground set. -/
def claim : Prop := by
  classical
  exact ∀ (E : Type u) [Fintype E] [Preorder E],
    Finite (Facet (orderComplex (E := E))) ∧
    Nonempty (Facet (orderComplex (E := E))) ∧
    (∀ F : Facet (orderComplex (E := E)), F.val.card = Fintype.card E + 1) ∧
    ∃ earlier : Facet (orderComplex (E := E)) → Facet (orderComplex (E := E)) → Prop,
      IsStrictTotalOrder (Facet (orderComplex (E := E))) earlier ∧
      ∀ ⦃F G : Facet (orderComplex (E := E))⦄, earlier F G →
        ∃ H : Facet (orderComplex (E := E)), earlier H G ∧
          ∃ z ∈ G.val, z ∉ F.val ∧ H.val ∩ G.val = G.val.erase z

/-- The shellability clause of Athanasiadis–Chapoton, Question 4.6. -/
theorem result : claim := by
  classical
  intro E instFintype instPreorder
  let index := Fintype.equivFin E
  letI : Fintype (Vertex E) := vertexFintype
  letI : Fintype (Facet (orderComplex (E := E))) :=
    Fintype.ofInjective (fun F : Facet (orderComplex (E := E)) => F.val) Subtype.val_injective
  let earlier (F G : Facet (orderComplex (E := E))) :=
    EarlierWord index (wordFacetEquiv.symm F) (wordFacetEquiv.symm G)
  refine ⟨inferInstance, ?_, ?_, earlier, ?_, ?_⟩
  · obtain ⟨C, _⟩ := Flag.exists_mem (zeroVertex (E := E))
    obtain ⟨w, _⟩ := (isMaxChain_iff_exists_word (C : Set (Vertex E))).mp C.maxChain
    exact ⟨wordFacetEquiv w⟩
  · intro F
    rw [← wordFacetEquiv_symm_val F, card_facet]
  · letI := earlierWord_strictTotal index
    exact {
      irrefl := fun F => irrefl_of (EarlierWord index) (wordFacetEquiv.symm F)
      trans := fun F G H h₁ h₂ => IsTrans.trans (r := EarlierWord index)
        (wordFacetEquiv.symm F) (wordFacetEquiv.symm G) (wordFacetEquiv.symm H) h₁ h₂
      trichotomous := fun F G hFG hGF => wordFacetEquiv.symm.injective
        (Std.Trichotomous.trichotomous (r := EarlierWord index)
          (wordFacetEquiv.symm F) (wordFacetEquiv.symm G) hFG hGF) }
  · intro F G hFG
    obtain ⟨w, hw, z, hz, hnot, hridge⟩ :=
      earlier_ridge index
        (u := wordFacetEquiv.symm F) (v := wordFacetEquiv.symm G) hFG
    refine ⟨wordFacetEquiv w, ?_, z, ?_, ?_, ?_⟩
    · change EarlierWord index (wordFacetEquiv.symm (wordFacetEquiv w))
        (wordFacetEquiv.symm G)
      rwa [Equiv.symm_apply_apply]
    · simpa only [wordFacetEquiv_symm_val] using hz
    · simpa only [wordFacetEquiv_symm_val] using hnot
    · change facet w ∩ G.val = G.val.erase z
      simpa only [wordFacetEquiv_symm_val] using hridge

end

end PreorderShelling

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbits
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Define orbit representatives by relabeling and sorting subdivisions. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaRemaining
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Lex

open SimpleGraph Finset MostafaSubdivision MostafaPerfectReversal
open scoped BigOperators

namespace MostafaLeaf

/-- All permutations within the equal-degree classes, from old labels to new. -/
def degreePerms (k : ℕ) : List (Equiv.Perm (Fin k)) :=
  (permsOfList (List.finRange k)).filter fun p =>
    (List.finRange k).all fun i => fixedDegree (p i) == fixedDegree i

theorem mem_degreePerms {k : ℕ} (p : Equiv.Perm (Fin k)) :
    p ∈ degreePerms k ↔ ∀ i, fixedDegree (p i) = fixedDegree i := by
  simp only [degreePerms, List.mem_filter, List.all_eq_true, beq_iff_eq]
  have hm : p ∈ permsOfList (List.finRange k) :=
    mem_permsOfList_of_mem (fun i _ => List.mem_finRange i)
  simp [hm, List.mem_finRange]

/-- Radix 16 in each field, valid for the bounded core and subdivision lengths. -/
def slotNumber (a b x : ℕ) : ℕ := 256 * a + 16 * b + x

def serialCode {k m : ℕ} (c : Code k m) : List ℕ :=
  List.ofFn fun i => slotNumber (c.left i).val (c.right i).val (c.extra i)

def movedSlot {k m : ℕ} (c : Code k m) (p : Equiv.Perm (Fin k)) (i : Fin m) : ℕ :=
  slotNumber (min (p (c.left i)).val (p (c.right i)).val)
    (max (p (c.left i)).val (p (c.right i)).val) (c.extra i)

def movedCode {k m : ℕ} (c : Code k m) (p : Equiv.Perm (Fin k)) : List ℕ :=
  List.insertionSort (· ≤ ·) (List.ofFn (movedSlot c p))

/-- Computing this list only sorts natural numbers; the corresponding
slot permutation and individual reversal choices are reconstructed in the proof. -/
theorem movedCode_recode {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k)) :
    ∃ p : Equiv.Perm (Fin m), ∃ flip : Fin m → Bool,
      movedCode c q = serialCode (recode c q.symm p flip) := by
  obtain ⟨p,hp⟩ := exists_sortPerm (movedSlot c q)
  let flip (i : Fin m) : Bool := decide (q (c.right (p i)) < q (c.left (p i)))
  have hslot (i : Fin m) :
      movedSlot c q (p i) =
        slotNumber ((recode c q.symm p flip).left i).val
          ((recode c q.symm p flip).right i).val ((recode c q.symm p flip).extra i) := by
    by_cases h : q (c.right (p i)) < q (c.left (p i))
    · have h' : (q (c.right (p i))).val ≤ (q (c.left (p i))).val := le_of_lt h
      simp [movedSlot, recode, flip, h, min_eq_right h', max_eq_left h']
    · have h' : (q (c.left (p i))).val ≤ (q (c.right (p i))).val := le_of_not_gt h
      simp [movedSlot, recode, flip, h, min_eq_left h', max_eq_right h']
  refine ⟨p,flip,?_⟩
  have he : serialCode (recode c q.symm p flip) = List.ofFn (movedSlot c q ∘ p) := by
    unfold serialCode
    congr 1
    funext i
    exact (hslot i).symm
  rw [he, movedCode]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact hp _ _ hij
  · exact (List.perm_insertionSort _ _).trans (p.ofFn_comp_perm _).symm

/-- The lexicographically least sorted code among all degree-preserving relabelings. -/
def orbitKey {k m : ℕ} (c : Code k m) : List ℕ :=
  ((degreePerms k).map (movedCode c)).min?.getD (movedCode c (Equiv.refl _))

theorem orbitKey_recode {k m : ℕ} (c : Code k m) :
    ∃ q : Equiv.Perm (Fin k), ∃ p : Equiv.Perm (Fin m), ∃ flip : Fin m → Bool,
      (∀ i, fixedDegree (q i) = fixedDegree i) ∧
      orbitKey c = serialCode (recode c q.symm p flip) := by
  let xs := (degreePerms k).map (movedCode c)
  have hn : xs ≠ [] := by
    intro h
    have hm : movedCode c (Equiv.refl _) ∈ xs :=
      List.mem_map.mpr ⟨_, (mem_degreePerms _).mpr (fun _ => rfl), rfl⟩
    simp [h] at hm
  obtain ⟨a,ha⟩ : ∃ a, xs.min? = some a := by
    cases h : xs.min? with
    | none => exact (hn (List.min?_eq_none_iff.mp h)).elim
    | some a => exact ⟨a,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.min?_mem ha)
  obtain ⟨p,flip,h⟩ := movedCode_recode c q
  refine ⟨q,p,flip,(mem_degreePerms q).mp hq,?_⟩
  change xs.min?.getD _ = _
  rw [ha, Option.getD_some, ← he, h]

/-- Recover a code from the packed slots. Only the positive core orders
have any representatives. The modulo operations avoid a dependent decoder
and are identities on every valid packed slot. -/
def decodeKey (k : ℕ) (xs : List ℕ) : Option (Code k (k+1)) :=
  if h : 0 < k then
    some {
      left i := ⟨(xs.getD i.val 0 / 256) % k, Nat.mod_lt _ h⟩
      right i := ⟨(xs.getD i.val 0 / 16 % 16) % k, Nat.mod_lt _ h⟩
      extra i := xs.getD i.val 0 % 16 }
  else none

theorem decodeKey_serial {k : ℕ} (c : Code k (k+1)) (hk : k ≤ 16)
    (hx : ∀ i, c.extra i < 16) : decodeKey k (serialCode c) = some c := by
  have hk' : 0 < k := Nat.zero_lt_of_lt (c.left 0).isLt
  simp only [decodeKey, hk', dite_true, Option.some.injEq]
  have hread (i : Fin (k+1)) :
      (serialCode c).getD i.val 0 = slotNumber (c.left i).val (c.right i).val (c.extra i) := by
    rw [List.getD_eq_getElem _ _ (by simpa [serialCode] using i.isLt)]
    simp only [serialCode, List.getElem_ofFn]
  have hleft (i : Fin (k+1)) :
      ((serialCode c).getD i.val 0 / 256) % k = (c.left i).val := by
    rw [hread, slotNumber]
    have ha := (c.left i).isLt
    have hb := (c.right i).isLt
    have h := hx i
    have he : (256 * (c.left i).val + 16 * (c.right i).val + c.extra i) / 256 =
        (c.left i).val := by omega
    rw [he, Nat.mod_eq_of_lt ha]
  have hright (i : Fin (k+1)) :
      ((serialCode c).getD i.val 0 / 16 % 16) % k = (c.right i).val := by
    rw [hread, slotNumber]
    have ha := (c.left i).isLt
    have hb := (c.right i).isLt
    have h := hx i
    have he : (256 * (c.left i).val + 16 * (c.right i).val + c.extra i) / 16 % 16 =
        (c.right i).val := by omega
    rw [he, Nat.mod_eq_of_lt hb]
  have hextra (i : Fin (k+1)) : (serialCode c).getD i.val 0 % 16 = c.extra i := by
    rw [hread,slotNumber]
    have h := hx i
    omega
  obtain ⟨l,r,x⟩ := c
  congr
  · exact funext fun i => Fin.ext (hleft i)
  · exact funext fun i => Fin.ext (hright i)
  · exact funext hextra

def orbitKeys (k : ℕ) : List (List ℕ) :=
  ((residualCoreCover k).map orbitKey).eraseDups

def orbitCover (k : ℕ) : List (Code k (k+1)) :=
  (orbitKeys k).filterMap (decodeKey k)

theorem candidate_has_orbitCover {k : ℕ} {c : Code k (k+1)} (hc : Candidate c)
    (hm : c ∈ residualCoreCover k) :
    ∃ r ∈ orbitCover k, Candidate r ∧ Nonempty (r.graph ≃g c.graph) := by
  obtain ⟨q,p,flip,_,hkey⟩ := orbitKey_recode c
  let r := recode c q.symm p flip
  have hr : Candidate r := candidate_recode hc _ _ _
  refine ⟨r, List.mem_filterMap.mpr ⟨orbitKey c, List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨c,hm,rfl⟩), ?_⟩,hr,⟨recodeIso c _ _ _⟩⟩
  rw [hkey]
  exact decodeKey_serial r (by have := hr.2.2.2.1; omega)
    (fun i => Nat.lt_succ_of_le (hr.2.2.2.2.2.2.2.2.1 i))

/-- Score transfer for any isomorphic candidate. -/
theorem strict_of_iso {k : ℕ} {r c : Code k (k+1)} (hr : Candidate r)
    (e : r.graph ≃g c.graph)
    (h : 4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  let := codeOrder c
  let := codeOrder r
  have he := counts_iso e hr.1
  rw [codeC_native,codeD_native,Fintype.card_congr e.toEquiv,he.1,he.2] at h
  simpa only [codeC_native,codeD_native] using h

def orbitCheck : Bool :=
  (List.finRange 7).all fun k => (orbitCover k.val).all fastCheckCode

theorem strict_candidates_of_orbitCheck (hcheck : orbitCheck = true)
    (k : ℕ) (c : Code k (k+1)) (hc : Candidate c) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨c',hm,hc',⟨e⟩⟩ := candidate_has_cover hc
  by_cases hs : skipCode c' = true
  · exact strict_of_iso hc' e (fastCheckCode_sound (fastCheckCode_of_skipCode c' hs) hc')
  · have hm' : c' ∈ residualCoreCover k := by
      rw [residualCoreCover_eq_filter]
      exact List.mem_filter.mpr ⟨hm, by simp [hs]⟩
    obtain ⟨r,hr, hrc,⟨e'⟩⟩ := candidate_has_orbitCover hc' hm'
    let ki : Fin 7 := ⟨k,by have := hc.2.2.2.1; omega⟩
    have hall : (orbitCover k).all fastCheckCode = true :=
      List.all_eq_true.mp hcheck ki (List.mem_finRange ki)
    exact strict_of_iso hrc (e'.trans e) (fastCheckCode_sound (List.all_eq_true.mp hall r hr) hrc)

theorem orbitCheck_iff : orbitCheck = true ↔ remainingCoreCheck = true := by
  rw [remainingCoreCheck_iff]
  constructor
  · exact strict_candidates_of_orbitCheck
  · intro h
    apply List.all_eq_true.mpr
    intro k _
    apply List.all_eq_true.mpr
    intro c _
    rw [fastCheckCode_eq]
    by_cases hg : finiteGuard c
    · have hp := h k.val c (finiteGuard_candidate hg)
      simp only [checkCode, decide_eq_true hg, Bool.not_true,Bool.false_or,decide_eq_true_eq]
      exact hp
    · simp [checkCode,hg]

theorem strict_small_leaves_of_orbitCheck {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : orbitCheck = true) (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 15)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  exact strict_small_leaves_of_candidates G (strict_candidates_of_orbitCheck hcheck)
    hG hm hn (by omega) hleaf

end MostafaLeaf

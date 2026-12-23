/- GID: D5/S3/Combinatorics/Graph/Rainbow/DegreeFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Rainbow/DegreeFive
   mirror-E: none(waiver:general-deterministic-theorems)
   anchors: [mathlib/module/Mathlib.Combinatorics.Digraph.Basic]
   utility: none
   digest: Every loopless, properly five-coloured five-regular digraph has a directed rainbow path of four arcs. -/

import D5.S3.Combinatorics.Graph.Rainbow.DegreeFiveChecker
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

namespace D5.S3.Combinatorics.Graph.Rainbow.DegreeFive

variable {V C : Type*}

structure Proper (R : Rel V) : Prop where
  loopless : ∀ {u v k}, R u v k → u ≠ v
  simple : ∀ {u v k l}, R u v k → R u v l → k = l
  outUnique : ∀ {u v w k}, R u v k → R u w k → v = w
  inUnique : ∀ {u v w k}, R u w k → R v w k → u = v

def DistinctCore (v : Nat → V) : Prop :=
  ∀ ⦃i j⦄, i < 4 → j < 4 → v i = v j → i = j

def Saturated (R : Rel V) (v : Nat → V) : Prop :=
  ∀ i < 4, ∀ k ∈ alphabet, (∃ x, R x (v i) k) ∧ (∃ x, R (v i) x k)

private theorem core_order {v : Nat → V} (h : DistinctCore v)
    {a b c d : Nat} (ho : (a,b,c,d) ∈ orders) : [v a,v b,v c,v d].Nodup := by
  obtain ⟨ha,hb,hc,hd,hn⟩ := orders_spec.mp ho
  change ([a,b,c,d].map v).Nodup
  apply (List.nodup_map_iff_inj_on hn).mpr
  intro i hi j hj he
  apply h _ _ he <;> simp_all <;> omega

private theorem end_forced {R : Rel V} {v : Nat → V} (hv : DistinctCore v)
    (hn : ¬ RainbowFour R) {a b c d x y z k : Nat} (ho : (a,b,c,d) ∈ orders)
    (hcol : [x,y,z].Nodup) (hk : k ∉ [x,y,z])
    (h₁ : R (v a) (v b) x) (h₂ : R (v b) (v c) y) (h₃ : R (v c) (v d) z) :
    (∀ u, R u (v a) k → ∃ i < 4, v i = u) ∧
    (∀ u, R (v d) u k → ∃ i < 4, v i = u) := by
  classical
  have hd := core_order hv ho
  obtain ⟨ha,hb,hc,hh,_⟩ := orders_spec.mp ho
  have nonmem (u : V) (hu : ¬ ∃ i < 4, v i = u) : u ∉ [v a,v b,v c,v d] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hu ⟨a,ha,h.symm⟩, fun h => hu ⟨b,hb,h.symm⟩,
      fun h => hu ⟨c,hc,h.symm⟩, fun h => hu ⟨d,hh,h.symm⟩⟩
  constructor
  · intro u h
    by_contra h'
    exact hn ⟨⟨u,v a,v b,v c,v d⟩, k,x,y,z,
      List.nodup_cons.mpr ⟨nonmem u h',hd⟩, List.nodup_cons.mpr ⟨hk,hcol⟩, h,h₁,h₂,h₃⟩
  · intro u h
    by_contra h'
    exact hn ⟨⟨v a,v b,v c,v d,u⟩, x,y,z,k,
      List.Nodup.concat (nonmem u h') hd, List.Nodup.concat hk hcol, h₁,h₂,h₃,h⟩

noncomputable def hostTable (R : Rel V) (v : Nat → V) : Table := by
  classical
  exact fun i j => if h : ∃ k ∈ alphabet, R (v i) (v j) k then h.choose else 0

private theorem table_read {R : Rel V} {v : Nat → V} (hp : Proper R) {i j k : Nat}
    (hk : k ∈ alphabet) (h : R (v i) (v j) k) : hostTable R v i j = k := by
  have hex : ∃ l ∈ alphabet, R (v i) (v j) l := ⟨k,hk,h⟩
  exact (dite_eq_left hex).trans (hp.simple hex.choose_spec.2 h)

private theorem table_nonzero {R : Rel V} {v : Nat → V} {i j : Nat}
    (h : hostTable R v i j ≠ 0) :
    hostTable R v i j ∈ alphabet ∧ R (v i) (v j) (hostTable R v i j) := by
  classical
  by_cases hex : ∃ k ∈ alphabet, R (v i) (v j) k
  · simpa only [hostTable, dite_eq_left hex] using hex.choose_spec
  · exact (h (dite_eq_right hex)).elim

private theorem table_entry {R : Rel V} {v : Nat → V} (hp : Proper R)
    {i j k : Nat} (hi : i < 4) (hj : j < 4) (hk : k ∈ alphabet) (h : R (v i) (v j) k) :
    (⟨i,j,k⟩ : Arc Nat) ∈ build (hostTable R v) positions [] := by
  apply mem_build.mpr
  simp only [List.not_mem_nil, false_or]
  exact ⟨mem_positions.mpr ⟨hi,hj,fun e => hp.loopless h (congrArg v e)⟩,
    (table_read hp hk h).symm, by have := mem_alphabet.mp hk; omega⟩

private theorem internal_spec {R : Rel V} {v : Nat → V} {a : Arc Nat}
    (ha : a ∈ build (hostTable R v) positions []) :
    a.tail < 4 ∧ a.head < 4 ∧ a.colour ∈ alphabet ∧ R (v a.tail) (v a.head) a.colour := by
  have ⟨hp,hk,hz⟩ := (mem_build.mp ha).resolve_left (by simp)
  have ⟨ht,hh,_⟩ := mem_positions.mp hp
  have h := table_nonzero (v := v) (R := R) (i := a.tail) (j := a.head) (hk ▸ hz)
  exact ⟨ht,hh,hk ▸ h.1,hk ▸ h.2⟩

private theorem build_nodup {t : Table} {ps : List (Nat × Nat)} {acc : List (Arc Nat)}
    (hp : ps.Nodup) (ha : acc.Nodup) (hd : ∀ a ∈ acc, (a.tail,a.head) ∉ ps) :
    (build t ps acc).Nodup := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    obtain ⟨hp',hn⟩ := List.nodup_cons.mp hp
    rw [build]
    apply ih hn
    · unfold addCell
      split
      · exact ha
      · exact List.nodup_cons.mpr ⟨fun hx => hd _ hx (by simp), ha⟩
    · intro a ha'
      unfold addCell at ha'
      split at ha'
      · exact fun h => hd a ha' (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp ha' with rfl | hm
        · exact hp'
        · exact fun h => hd a hm (List.mem_cons_of_mem _ h)

private theorem Proper.legal_of_arcs {R : Rel V} (hp : Proper R)
    {arcs : List (Arc V)} (hn : arcs.Nodup) (hr : ∀ a ∈ arcs, a.Realized R) : Legal arcs := by
  classical
  refine ⟨fun a ha => hp.loopless (hr a ha), hn.pairwise_of_forall_ne ?_⟩
  intro a ha b hb hne
  have h₁ := hr a ha
  have h₂ := hr b hb
  rcases a with ⟨s,t,k⟩
  rcases b with ⟨s',t',k'⟩
  change R s t k at h₁
  change R s' t' k' at h₂
  simp only [Arc.Compatible]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    exact hne (by rw [hp.simple h₁ h₂])
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    exact hne (by rw [hp.outUnique h₁ h₂])
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    exact hne (by rw [hp.inUnique h₁ h₂])

private theorem table_legal {R : Rel V} {v : Nat → V} (hp : Proper R) (hv : DistinctCore v) :
    Legal (build (hostTable R v) positions []) := by
  apply legal_of_map (f := v)
  apply hp.legal_of_arcs
  · apply (List.nodup_map_iff_inj_on (build_nodup positions_nodup (by simp) (by simp))).mpr
    intro a ha b hb he
    have ⟨ht,hh,_,_⟩ := internal_spec ha
    have ⟨ht',hh',_,_⟩ := internal_spec hb
    cases a
    cases b
    simp [Arc.mapVertices] at he ⊢
    exact ⟨hv ht ht' he.1,hv hh hh' he.2.1,he.2.2⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (internal_spec hb).2.2.2

private theorem table_endTest {R : Rel V} {v : Nat → V} (hp : Proper R) (hv : DistinctCore v)
    (hs : Saturated R v) (hn : ¬ RainbowFour R) :
    endTest (build (hostTable R v) positions []) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b,c,d⟩ ho
  let as := build (hostTable R v) positions []
  let x := colourAt as a b
  let y := colourAt as b c
  let z := colourAt as c d
  change (if (x != 0) && (y != 0) && (z != 0) && (x != y) && (x != z) && (y != z)
    then alphabet.all (fun k => if k == x || k == y || k == z then true else hasIn as a k && hasOut as d k)
    else true) = true
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hxy⟩,hxz⟩,hyz⟩ := hc
    have hcol : [x,y,z].Nodup := by simp [hxy,hxz,hyz]
    have h₁ := (internal_spec (arc_of_colourAt_ne_zero hx)).2.2.2
    have h₂ := (internal_spec (arc_of_colourAt_ne_zero hy)).2.2.2
    have h₃ := (internal_spec (arc_of_colourAt_ne_zero hz)).2.2.2
    obtain ⟨ha,_,_,hd,_⟩ := orders_spec.mp ho
    apply List.all_eq_true.mpr
    intro k hk
    split
    · rfl
    · rename_i hku
      have hkn : k ∉ [x,y,z] := by simpa [and_assoc] using hku
      obtain ⟨hin,hout⟩ := end_forced hv hn ho hcol hkn h₁ h₂ h₃
      obtain ⟨u,hu⟩ := (hs a ha k hk).1
      obtain ⟨w,hw⟩ := (hs d hd k hk).2
      obtain ⟨i,hi,rfl⟩ := hin u hu
      obtain ⟨j,hj,rfl⟩ := hout w hw
      exact Bool.and_eq_true_iff.mpr ⟨hasIn_iff.mpr ⟨i, table_entry hp hi ha hk hu⟩,
        hasOut_iff.mpr ⟨j, table_entry hp hd hj hk hw⟩⟩
  · rfl

private theorem host_seed {R : Rel V} {v : Nat → V} (hp : Proper R) (hv : DistinctCore v)
    (hs : Saturated R v) (hn : ¬ RainbowFour R)
    (h₁ : R (v 0) (v 1) 1) (h₂ : R (v 1) (v 2) 2) (h₃ : R (v 2) (v 3) 3) :
    ∃ s ∈ seeds, ∀ p ∈ positions, hostTable R v p.1 p.2 ∈ choices s p := by
  have four := end_forced hv hn (show (0,1,2,3) ∈ orders by decide)
    (show [1,2,3].Nodup by decide) (show 4 ∉ [1,2,3] by decide) h₁ h₂ h₃
  have five := end_forced hv hn (show (0,1,2,3) ∈ orders by decide)
    (show [1,2,3].Nodup by decide) (show 5 ∉ [1,2,3] by decide) h₁ h₂ h₃
  obtain ⟨A,hA⟩ := (hs 0 (by decide) 4 (by decide)).1
  obtain ⟨B,hB⟩ := (hs 0 (by decide) 5 (by decide)).1
  obtain ⟨X,hX⟩ := (hs 3 (by decide) 4 (by decide)).2
  obtain ⟨Y,hY⟩ := (hs 3 (by decide) 5 (by decide)).2
  obtain ⟨a,ha,rfl⟩ := four.1 A hA
  obtain ⟨b,hb,rfl⟩ := five.1 B hB
  obtain ⟨x,hx,rfl⟩ := four.2 X hX
  obtain ⟨y,hy,rfl⟩ := five.2 Y hY
  have ha0 : a ≠ 0 := fun e => hp.loopless hA (congrArg v e)
  have hb0 : b ≠ 0 := fun e => hp.loopless hB (congrArg v e)
  have hx3 : x ≠ 3 := fun e => hp.loopless hX (congrArg v e.symm)
  have hy3 : y ≠ 3 := fun e => hp.loopless hY (congrArg v e.symm)
  have hab : a ≠ b := by rintro rfl; exact (by decide : 4 ≠ 5) (hp.simple hA hB)
  have hxy : x ≠ y := by rintro rfl; exact (by decide : 4 ≠ 5) (hp.simple hX hY)
  have ec {a x k : Nat} (ha : a < 4) (hx : x < 4)
      (hA : R (v a) (v 0) k) (hX : R (v 3) (v x) k) : a = 3 ↔ x = 0 := by
    constructor
    · rintro rfl
      exact hv hx (by decide) (hp.outUnique hX hA)
    · rintro rfl
      exact hv ha (by decide) (hp.inUnique hA hX)
  refine ⟨⟨a,b,x,y⟩, seed_coverage ⟨by omega, ha⟩ ⟨by omega,hb⟩ (by omega) (by omega)
    hab hxy (ec ha hx hA hX) (ec hb hy hB hY), ?_⟩
  rintro ⟨i,j⟩ _
  unfold choices
  simp only [beq_iff_eq]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 1 ∈ alphabet) h₁]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 2 ∈ alphabet) h₂]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 3 ∈ alphabet) h₃]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 4 ∈ alphabet) hA]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 5 ∈ alphabet) hB]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 4 ∈ alphabet) hX]
  split
  · rename_i h; cases h; simp [table_read hp (by decide : 5 ∈ alphabet) hY]
  by_cases hz : hostTable R v i j = 0
  · simp [hz]
  · exact List.mem_cons_of_mem _ (table_nonzero hz).1


private def InCore (v : Nat → V) (x : V) : Prop := ∃ i < 4, v i = x

private noncomputable def endpoint (R : Rel V) (v : Nat → V) (fallback : V)
    (i : Nat) (incoming : Bool) (k : Nat) : V := by
  classical
  exact if h : ∃ x, if incoming then R x (v i) k else R (v i) x k then h.choose else fallback

private theorem endpoint_spec {R : Rel V} {v : Nat → V} {fallback : V}
    (hs : Saturated R v) {i k : Nat} (hi : i < 4) (hk : k ∈ alphabet) (incoming : Bool) :
    let x := endpoint R v fallback i incoming k
    if incoming then R x (v i) k else R (v i) x k := by
  classical
  have h : ∃ x, if incoming then R x (v i) k else R (v i) x k := by
    cases incoming
    · exact (hs i hi k hk).2
    · exact (hs i hi k hk).1
  simpa only [endpoint, dite_eq_left h] using h.choose_spec

private theorem endpoint_exterior {R : Rel V} {v : Nat → V} (hp : Proper R)
    (hs : Saturated R v) {i k : Nat} (hi : i < 4) (hk : k ∈ alphabet) (incoming : Bool)
    (hm : (if incoming then hasIn (build (hostTable R v) positions []) i k
      else hasOut (build (hostTable R v) positions []) i k) = false) :
    ¬ InCore v (endpoint R v (v 0) i incoming k) := by
  have he := endpoint_spec (fallback := v 0) hs hi hk incoming
  rintro ⟨j,hj,hh⟩
  cases incoming
  · have hArc : R (v i) (v j) k := hh ▸ he
    exact Bool.noConfusion (hm.symm.trans (hasOut_iff.mpr ⟨j,table_entry hp hi hj hk hArc⟩))
  · have hArc : R (v j) (v i) k := hh ▸ he
    exact Bool.noConfusion (hm.symm.trans (hasIn_iff.mpr ⟨j,table_entry hp hj hi hk hArc⟩))

private noncomputable def vertexImage (R : Rel V) (v : Nat → V) (n : Nat) : Option V := by
  classical
  exact if n < 4 then some (v n) else
    let m := n - 4
    let x := endpoint R v (v 0) (m / 10) (decide (m % 10 < 5)) (m % 5 + 1)
    if InCore v x then none else some x

private theorem vertexImage_core {R : Rel V} {v : Nat → V} {i : Nat} (hi : i < 4) :
    vertexImage R v i = some (v i) := by simp [vertexImage,hi]

private theorem vertexImage_noCentre {R : Rel V} {v : Nat → V} {n a : Nat}
    (hn : 4 ≤ n) (ha : a < 4) : vertexImage R v n ≠ some (v a) := by
  classical
  unfold vertexImage
  rw [ite_eq_right (by omega : ¬ n < 4)]
  dsimp only
  split
  · simp
  · rename_i h
    intro he
    exact h ⟨a,ha,Option.some.inj he.symm⟩

private theorem vertexImage_slot {R : Rel V} {v : Nat → V}
    {i k : Nat} {incoming : Bool} (hk : k ∈ alphabet)
    (he : ¬ InCore v (endpoint R v (v 0) i incoming k)) :
    vertexImage R v (slotName i incoming k) = some (endpoint R v (v 0) i incoming k) := by
  classical
  have hlo := slotName_exterior (u := i) (incoming := incoming) (k := k)
  have hk' := mem_alphabet.mp hk
  let m := slotName i incoming k - 4
  have hi : m / 10 = i := by
    dsimp [m,slotName]
    cases incoming <;> simp <;> omega
  have hd : decide (m % 10 < 5) = incoming := by
    cases incoming <;> simp [m,slotName] <;> omega
  have hc : m % 5 + 1 = k := by
    dsimp [m,slotName]
    cases incoming <;> simp <;> omega
  unfold vertexImage
  rw [ite_eq_right (by omega : ¬ slotName i incoming k < 4)]
  change (if InCore v (endpoint R v (v 0) (m/10) (decide (m%10<5)) (m%5+1))
    then none else some (endpoint R v (v 0) (m/10) (decide (m%10<5)) (m%5+1))) = _
  rw [hi,hd,hc,ite_eq_right he]

private def optionRel (R : Rel V) : Rel (Option V) :=
  fun a b k => match a,b with
  | some u, some v => R u v k
  | _, _ => False

private theorem optionRel_proper {R : Rel V} (hp : Proper R) : Proper (optionRel R) where
  loopless := by
    intro u v k h
    cases u <;> cases v
    all_goals first | exact h.elim | simpa using hp.loopless h
  simple := by
    intro u v k l h h'
    cases u <;> cases v
    all_goals first | exact h.elim | exact hp.simple h h'
  outUnique := by
    intro u v w k h h'
    cases u <;> cases v <;> cases w
    all_goals first | exact h.elim | exact h'.elim | exact congrArg some (hp.outUnique h h')
  inUnique := by
    intro u v w k h h'
    cases u <;> cases v <;> cases w
    all_goals first | exact h.elim | exact h'.elim | exact congrArg some (hp.inUnique h h')

private theorem optionRel_rainbow {R : Rel V} (h : RainbowFour (optionRel R)) : RainbowFour R := by
  obtain ⟨⟨a,b,c,d,e⟩, w,x,y,z, hd,hc,h₁,h₂,h₃,h₄⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  all_goals try first | exact h₁.elim | exact h₂.elim | exact h₃.elim | exact h₄.elim
  case some.some.some.some.some a b c d e =>
    exact ⟨⟨a,b,c,d,e⟩,w,x,y,z,
      (List.nodup_map_iff (Option.some_injective _)).mp hd, hc, h₁,h₂,h₃,h₄⟩

/-- A vertex below four is a distinguished centre. An exterior arc's ordered pair
is determined by which endpoint is a centre and by its colour. -/
private def SlotShape (a : Arc Nat) : Prop :=
  (a.tail < 4 ∧ a.head < 4) ∨
  (a.head < 4 ∧ a.tail = slotName a.head true a.colour) ∨
  (a.tail < 4 ∧ a.head = slotName a.tail false a.colour)

private theorem arc_ext {a b : Arc Nat} (ht : a.tail = b.tail) (hh : a.head = b.head)
    (hc : a.colour = b.colour) : a = b := by
  cases a
  cases b
  simp_all

private theorem slotShape_unique {a b : Arc Nat} (ha : SlotShape a) (hb : SlotShape b)
    (hc : a.colour = b.colour)
    (hout : ∀ i j, i < 4 → j < 4 → i = a.tail → j = b.tail → i = j)
    (hin : ∀ i j, i < 4 → j < 4 → i = a.head → j = b.head → i = j)
    (ot : a.tail < 4 ↔ b.tail < 4) (ih : a.head < 4 ↔ b.head < 4) : a = b := by
  have hslot (i : Nat) (d : Bool) (k : Nat) := slotName_exterior (u := i) (incoming := d) (k := k)
  rcases ha with h | h | h <;> rcases hb with h' | h' | h'
  all_goals
    first
    | exact arc_ext (hout _ _ h.1 h'.1 rfl rfl) (hin _ _ h.2 h'.2 rfl rfl) hc
    | have hh := hin _ _ h.1 h'.1 rfl rfl
      exact arc_ext (by rw [h.2,h'.2,hh,hc]) hh hc
    | have hh := hout _ _ h.1 h'.1 rfl rfl
      exact arc_ext hh (by rw [h.2,h'.2,hh,hc]) hc
    | exfalso
      have := hslot a.head true a.colour
      have := hslot b.head true b.colour
      have := hslot a.tail false a.colour
      have := hslot b.tail false b.colour
      omega

private theorem root_completion {R : Rel V} {v : Nat → V}
    (hp : Proper R) (hv : DistinctCore v) (hs : Saturated R v) :
    Completion (singletonGraph (build (hostTable R v) positions []))
      (optionRel R) (vertexImage R v) := by
  let arcs := build (hostTable R v) positions []
  let f := vertexImage R v
  have sep : ∀ a b, a < 4 → f a = f b → a = b := by
    intro a b ha he
    by_cases hb : b < 4
    · exact hv ha hb (Option.some.inj ((vertexImage_core ha).symm.trans (he.trans (vertexImage_core hb))))
    · exact False.elim (vertexImage_noCentre (by omega : 4 ≤ b) ha (he.symm.trans (vertexImage_core ha)))
  have realized : ∀ a ∈ singletonGraph arcs, (a.mapVertices f).Realized (optionRel R) := by
    intro a ha
    rcases List.mem_append.mp ha with hi | he
    · obtain ⟨ht,hh,_,hr⟩ := internal_spec hi
      change optionRel R (f a.tail) (f a.head) a.colour
      dsimp only [f]
      rw [vertexImage_core ht, vertexImage_core hh]
      exact hr
    · obtain ⟨i,hi,incoming,k,hk,hm,rfl⟩ := mem_slotArcs.mp he
      have he := vertexImage_slot hk (endpoint_exterior hp hs hi hk incoming hm)
      have hr := endpoint_spec (fallback := v 0) hs hi hk incoming
      cases incoming
      · change optionRel R (f i) (f (slotName i false k)) k
        dsimp only [f]
        rw [vertexImage_core hi, he]
        exact hr
      · change optionRel R (f (slotName i true k)) (f i) k
        dsimp only [f]
        rw [vertexImage_core hi, he]
        exact hr
  have shape : ∀ a ∈ singletonGraph arcs, SlotShape a := by
    intro a ha
    rcases List.mem_append.mp ha with hi | he
    · exact Or.inl ⟨(internal_spec hi).1,(internal_spec hi).2.1⟩
    · obtain ⟨i,hi,d,k,_,_,rfl⟩ := mem_slotArcs.mp he
      cases d
      · exact Or.inr (Or.inr ⟨hi,rfl⟩)
      · exact Or.inr (Or.inl ⟨hi,rfl⟩)
  have hn : (singletonGraph arcs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨build_nodup positions_nodup (by simp) (by simp), slotArcs_nodup _, ?_⟩
    intro a ha b hb heq
    subst b
    have ⟨ht,hh,_,_⟩ := internal_spec ha
    obtain ⟨i,hi,d,k,_,_,rfl⟩ := mem_slotArcs.mp hb
    have he := slotName_exterior (u := i) (incoming := d) (k := k)
    cases d
    · exact (by omega : ¬ slotName i false k < 4) hh
    · exact (by omega : ¬ slotName i true k < 4) ht
  refine ⟨sep,realized, (optionRel_proper hp).legal_of_arcs ?_ ?_⟩
  · apply (List.nodup_map_iff_inj_on hn).mpr
    intro a ha b hb eq
    have ht := congrArg Arc.tail eq
    have hh := congrArg Arc.head eq
    have hc := congrArg Arc.colour eq
    change f a.tail = f b.tail at ht
    change f a.head = f b.head at hh
    have reflect {i j : Nat} (h : f i = f j) : i < 4 ↔ j < 4 := by
      constructor
      · intro hi
        rwa [← sep i j hi h]
      · intro hj
        rwa [← sep j i hj h.symm]
    exact slotShape_unique (shape a ha) (shape b hb) hc
      (fun i j hi _ ei ej => sep i j hi (ei ▸ ej ▸ ht))
      (fun i j hi _ ei ej => sep i j hi (ei ▸ ej ▸ hh))
      (reflect ht) (reflect hh)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact realized b hb


/-- Four distinct centres with both complete five-colour stars, containing the
three-edge path of colours 1, 2, 3, already force a rainbow four-edge path. -/
theorem saturated_centres_force_rainbow_four {R : Rel V} {v : Nat → V}
    (hp : Proper R) (hv : DistinctCore v) (hs : Saturated R v)
    (h₁ : R (v 0) (v 1) 1) (h₂ : R (v 1) (v 2) 2) (h₃ : R (v 2) (v 3) 3) :
    RainbowFour R := by
  classical
  by_contra hn
  obtain ⟨s,hm,hfit⟩ := host_seed hp hv hs hn h₁ h₂ h₃
  have hcert := checkTables_sound (s := s) (entries := certificates s) (acc := [])
    hfit (table_legal hp hv) (table_endTest hp hv hs hn) (all_seeds_checked hm)
  obtain ⟨⟨key,tree⟩,_,hcheck⟩ := List.any_eq_true.mp hcert
  have htree := (Bool.and_eq_true_iff.mp hcheck).2
  exact hn (optionRel_rainbow (checkTree_sound htree (root_completion hp hv hs)))

/-- An edge is an element of the paper's set of ordered pairs, carrying its original colour. -/
def HasArc (A : Set (V × V)) (colour : A → C) (u v : V) (k : C) : Prop :=
  ∃ e : A, e.val = (u,v) ∧ colour e = k

/-- The four carrier edges go from vertex i to vertex i+1. Both the vertex
sequence and the colour sequence are injective. -/
def DirectedRainbowPathFour (A : Set (V × V)) (colour : A → C) : Prop :=
  ∃ p : Fin 5 → V, Function.Injective p ∧
    ∃ edges : Fin 4 → A,
      (∀ i, (edges i).val = (p i.castSucc, p i.succ)) ∧
      Function.Injective (colour ∘ edges)

private theorem arc_colour_unique {A : Set (V × V)} {colour : A → C} {u v : V} {k l : C}
    (h : HasArc A colour u v k) (h' : HasArc A colour u v l) : k = l := by
  obtain ⟨e,he,hk⟩ := h
  obtain ⟨e',he',hl⟩ := h'
  have : e = e' := Subtype.ext (he.trans he'.symm)
  exact hk.symm.trans (this ▸ hl)

private theorem greedy_step {A : Set (V × V)} {colour : A → C} [Fintype C]
    (hC : Fintype.card C = 5)
    (hOut : ∀ (u : V) (k : C), ∃! v : V, HasArc A colour u v k)
    (u : V) (earlier : Finset V) (used : Finset C) (hsize : earlier.card + used.card < 5) :
    ∃ (v : V) (k : C), HasArc A colour u v k ∧ v ∉ earlier ∧ k ∉ used := by
  classical
  let next (k : C) : V := (hOut u k).exists.choose
  have hnext (k : C) : HasArc A colour u (next k) k := (hOut u k).exists.choose_spec
  have hinj : Function.Injective next := by
    intro k l hl
    exact arc_colour_unique (hnext k) (hl ▸ hnext l)
  let available : Finset C := Finset.univ \ used
  have hav : available.card = 5 - used.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC]
  by_contra! noStep
  have hsub : available.image next ⊆ earlier := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    by_contra h
    exact (Finset.mem_sdiff.mp hk).2 (noStep (next k) k (hnext k) h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, hav] at hc
  omega

private def colourLabel (q : Fin 5 ≃ C) (k : Nat) : C :=
  q ⟨(k-1)%5, Nat.mod_lt _ (by decide)⟩

private theorem colourLabel_inj {q : Fin 5 ≃ C} {k l : Nat}
    (hk : k ∈ alphabet) (hl : l ∈ alphabet)
    (h : colourLabel q k = colourLabel q l) : k = l := by
  have hin := congrArg Fin.val (q.injective h)
  change (k-1)%5 = (l-1)%5 at hin
  have := mem_alphabet.mp hk
  have := mem_alphabet.mp hl
  omega

private def normalized (A : Set (V × V)) (colour : A → C) (q : Fin 5 ≃ C) : Rel V :=
  fun u v k => k ∈ alphabet ∧ HasArc A colour u v (colourLabel q k)

private theorem normalized_proper {A : Set (V × V)} {colour : A → C} {q : Fin 5 ≃ C}
    (hLoop : ∀ e : A, e.val.1 ≠ e.val.2)
    (hIn : ∀ (v : V) (k : C), ∃! u : V, HasArc A colour u v k)
    (hOut : ∀ (u : V) (k : C), ∃! v : V, HasArc A colour u v k) :
    Proper (normalized A colour q) where
  loopless := by
    rintro u v k ⟨_,e,he,_⟩
    simpa [he] using hLoop e
  simple := fun h h' => colourLabel_inj h.1 h'.1 (arc_colour_unique h.2 h'.2)
  outUnique := fun {u _ _ k} h h' => (hOut u (colourLabel q k)).unique h.2 h'.2
  inUnique := fun {_ _ w k} h h' => (hIn w (colourLabel q k)).unique h.2 h'.2

private theorem normalized_saturated {A : Set (V × V)} {colour : A → C} {q : Fin 5 ≃ C}
    {core : Nat → V}
    (hIn : ∀ (v : V) (k : C), ∃! u : V, HasArc A colour u v k)
    (hOut : ∀ (u : V) (k : C), ∃! v : V, HasArc A colour u v k) :
    Saturated (normalized A colour q) core := by
  intro i _ k hk
  obtain ⟨u,hu⟩ := (hIn (core i) (colourLabel q k)).exists
  obtain ⟨v,hv⟩ := (hOut (core i) (colourLabel q k)).exists
  exact ⟨⟨u,hk,hu⟩,⟨v,hk,hv⟩⟩

private theorem normalized_path {A : Set (V × V)} {colour : A → C} {q : Fin 5 ≃ C}
    (h : RainbowFour (normalized A colour q)) : DirectedRainbowPathFour A colour := by
  classical
  obtain ⟨⟨a,b,c,d,e⟩, w,x,y,z, hn,hk,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hw,α,hα,cα⟩ := h₁
  obtain ⟨hx,β,hβ,cβ⟩ := h₂
  obtain ⟨hy,γ,hγ,cγ⟩ := h₃
  obtain ⟨hz,δ,hδ,cδ⟩ := h₄
  change [a,b,c,d,e].Nodup at hn
  have hp : Function.Injective (![a,b,c,d,e] : Fin 5 → V) := by
    apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ] using hn
  have hc : [colourLabel q w,colourLabel q x,colourLabel q y,colourLabel q z].Nodup := by
    change ([w,x,y,z].map (colourLabel q)).Nodup
    apply (List.nodup_map_iff_inj_on hk).mpr
    intro i hi j hj he
    apply colourLabel_inj _ _ he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨![a,b,c,d,e],hp,![α,β,γ,δ],?_,?_⟩
  · intro i
    fin_cases i <;> assumption
  · apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ, Function.comp_def, cα,cβ,cγ,cδ] using hc

/-- The registered degree-five statement on the original vertex, arc and colour carriers. -/
theorem degree_five_rainbow_path {V C : Type*} [Finite V] [Nonempty V] [Fintype C]
    (A : Set (V × V)) (colour : A → C) (hC : Fintype.card C = 5)
    (hLoop : ∀ e : A, e.val.1 ≠ e.val.2)
    (hIn : ∀ (v : V) (k : C), ∃! u : V, HasArc A colour u v k)
    (hOut : ∀ (u : V) (k : C), ∃! v : V, HasArc A colour u v k) :
    DirectedRainbowPathFour A colour := by
  classical
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b,x,h₁,_,_⟩ := greedy_step hC hOut a ∅ ∅ (by simp)
  obtain ⟨c,y,h₂,hca,hyx⟩ := greedy_step hC hOut b {a} {x} (by simp)
  obtain ⟨d,z,h₃,hd,hu⟩ := greedy_step hC hOut c {a,b} {x,y} (by
    have hV : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
    have hK : ({x,y} : Finset C).card ≤ 2 := Finset.card_le_two
    omega)
  have loop {u v : V} {k : C} (h : HasArc A colour u v k) : u ≠ v := by
    obtain ⟨e,he,_⟩ := h
    simpa [he] using hLoop e
  have hverts : [a,b,c,d].Nodup := by
    have hab := loop h₁
    have hbc := loop h₂
    have hcd := loop h₃
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hca hd
    simp [hab,hbc,hcd,Ne.symm hca,Ne.symm hd.1,Ne.symm hd.2]
  have hcols : [x,y,z].Nodup := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyx hu
    exact by simp [Ne.symm hyx,Ne.symm hu.1,Ne.symm hu.2]
  let eqv : Fin 5 ≃ C := (Fintype.equivFinOfCardEq hC).symm
  let label : Fin 3 → Fin 5 := Fin.castLE (by decide)
  have hlabel : Function.Injective label := fun _ _ h => Fin.ext (congrArg (fun i : Fin 5 => i.val) h)
  have hxyz : Function.Injective (![x,y,z] : Fin 3 → C) := by
    apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ] using hcols
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (eqv ∘ label) (![x,y,z])
    (eqv.injective.comp hlabel) hxyz
  let q := eqv.trans σ
  let vertices : Fin 4 → V := ![a,b,c,d]
  let core : Nat → V := fun i => vertices ⟨i%4, Nat.mod_lt _ (by decide)⟩
  have hvi : Function.Injective vertices := by
    apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ, vertices] using hverts
  have hcore : DistinctCore core := by
    intro i j hi hj he
    have hh := congrArg Fin.val (hvi he)
    change i % 4 = j % 4 at hh
    omega
  have c1 : colourLabel q 1 = x := hσ 0
  have c2 : colourLabel q 2 = y := hσ 1
  have c3 : colourLabel q 3 = z := hσ 2
  have e1 : normalized A colour q (core 0) (core 1) 1 := ⟨by decide,c1.symm ▸ h₁⟩
  have e2 : normalized A colour q (core 1) (core 2) 2 := ⟨by decide,c2.symm ▸ h₂⟩
  have e3 : normalized A colour q (core 2) (core 3) 3 := ⟨by decide,c3.symm ▸ h₃⟩
  exact normalized_path (saturated_centres_force_rainbow_four
    (normalized_proper hLoop hIn hOut) hcore (normalized_saturated hIn hOut) e1 e2 e3)


def arcCarrier (G : Digraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

def inColour (G : Digraph V) (colour : arcCarrier G → C) (v : V) (u : {u // G.Adj u v}) : C :=
  colour ⟨(u.val,v),u.property⟩

def outColour (G : Digraph V) (colour : arcCarrier G → C) (u : V) (v : {v // G.Adj u v}) : C :=
  colour ⟨(u,v.val),v.property⟩

private theorem unique_carrier {P : V → Prop} {f : {x // P x} → C} {k : C} :
    (∃! x : {x // P x}, f x = k) ↔ ∃! x : V, ∃ h : P x, f ⟨x,h⟩ = k := by
  constructor
  · rintro ⟨⟨x,hx⟩,hk,hu⟩
    refine ⟨x,⟨hx,hk⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    exact congrArg Subtype.val (hu ⟨y,hy⟩ hy')
  · rintro ⟨x,⟨hx,hk⟩,hu⟩
    refine ⟨⟨x,hx⟩,hk,?_⟩
    rintro ⟨y,hy⟩ hy'
    exact Subtype.ext (hu y ⟨hy,hy'⟩)

private theorem inArc_iff {G : Digraph V} {colour : arcCarrier G → C}
    {u v : V} {k : C} :
    HasArc (arcCarrier G) colour u v k ↔ ∃ h : G.Adj u v, inColour G colour v ⟨u,h⟩ = k := by
  constructor
  · rintro ⟨⟨⟨x,y⟩,ha⟩,he,hk⟩
    cases he
    exact ⟨ha,hk⟩
  · rintro ⟨he,hk⟩
    exact ⟨⟨(u,v),he⟩,rfl,hk⟩

private theorem outArc_iff {G : Digraph V} {colour : arcCarrier G → C}
    {u v : V} {k : C} :
    HasArc (arcCarrier G) colour u v k ↔ ∃ h : G.Adj u v, outColour G colour u ⟨v,h⟩ = k :=
  inArc_iff

private theorem proper_full_star {S : Type*} [Finite S] [Fintype C] (f : S → C) :
    (Function.Injective f ∧ Nat.card S = Fintype.card C) ↔
      ∀ k : C, ∃! a : S, f a = k := by
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, ← Fintype.bijective_iff_injective_and_card,
    Function.bijective_iff_existsUnique]

/-- Proper five-colouring of each star of size five is equivalent to exactly one
carrier edge per colour in each orientation. -/
theorem paper_stars_iff {V C : Type*} [Finite V] [Fintype C] (G : Digraph V)
    (colour : arcCarrier G → C) (hC : Fintype.card C = 5) :
    ((∀ v, Function.Injective (inColour G colour v) ∧ Nat.card {u // G.Adj u v} = 5) ∧
     (∀ u, Function.Injective (outColour G colour u) ∧ Nat.card {v // G.Adj u v} = 5)) ↔
    ((∀ (v : V) (k : C), ∃! u : V, HasArc (arcCarrier G) colour u v k) ∧
     (∀ (u : V) (k : C), ∃! v : V, HasArc (arcCarrier G) colour u v k)) := by
  simp only [← hC, proper_full_star, unique_carrier]
  constructor
  · rintro ⟨hin,hout⟩
    exact ⟨fun v k => (existsUnique_congr (fun _ => inArc_iff)).mpr (hin v k),
      fun u k => (existsUnique_congr (fun _ => outArc_iff)).mpr (hout u k)⟩
  · rintro ⟨hin,hout⟩
    exact ⟨fun v k => (existsUnique_congr (fun _ => inArc_iff)).mp (hin v k),
      fun u k => (existsUnique_congr (fun _ => outArc_iff)).mp (hout u k)⟩

/-- Kuang–Wang Problem 1.3 at degree five, with the original loopless digraph conventions. -/
theorem kuang_wang_problem_1_3_degree_five {V C : Type*} [Finite V] [Nonempty V] [Fintype C]
    (G : Digraph V) (hLoop : ∀ v, ¬ G.Adj v v) (colour : arcCarrier G → C)
    (hC : Fintype.card C = 5)
    (hIn : ∀ v, Function.Injective (inColour G colour v) ∧ Nat.card {u // G.Adj u v} = 5)
    (hOut : ∀ u, Function.Injective (outColour G colour u) ∧ Nat.card {v // G.Adj u v} = 5) :
    DirectedRainbowPathFour (arcCarrier G) colour := by
  obtain ⟨hin,hout⟩ := (paper_stars_iff G colour hC).mp ⟨hIn,hOut⟩
  apply degree_five_rainbow_path (arcCarrier G) colour hC _ hin hout
  rintro ⟨⟨u,v⟩,ha⟩ huv
  change u = v at huv
  subst v
  exact hLoop u ha

end D5.S3.Combinatorics.Graph.Rainbow.DegreeFive

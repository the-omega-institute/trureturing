/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedTripleCover
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedTripleCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four oriented copies of each triple connect a common group and its three elements. Directed rings collect occurrence ports. Every allowed cell survives perfect-matching support pruning. -/
import D5.S3.Geometry.AngularReadouts.ExactOneQuarticThreshold
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleCover
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneMatchingEdges SignedMatchingIsolation
open Finset Relation
set_option autoImplicit false
variable {t q : ℕ}

abbrev Input (t q : ℕ) := Fin t → Fin 3 → Fin q
abbrev Slot (t : ℕ) := Fin t × Fin 4
abbrev Anchor (t : ℕ) := Slot t × Fin 4
abbrev Node (t : ℕ) := Slot t ⊕ Anchor t
abbrev size (t : ℕ) := t*4+(t*4)*4

def number : Node t ≃ Fin (size t) :=
  ((finProdFinEquiv).sumCongr (((finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Group zero is shared. The three coordinates live in disjoint copies of the element set. -/
def group (G : Input t q) (s : Slot t) : Option (Fin 3 × Fin q) :=
  Fin.cases none (fun a => some (a,G s.1 a)) s.2

def parent (s : Slot t) : Anchor t := (s,s.2)
def arrival (s : Slot t) (j : Fin 4) : Anchor t := ((s.1,j),s.2)

private def anchors (t : ℕ) := ((List.finRange t).product (List.finRange 4)).product (List.finRange 4)

def entrances (G : Input t q) (g : Option (Fin 3 × Fin q)) : List (Anchor t) :=
  ((anchors t).filter (fun a => decide (group G a.1=g))).filter (fun a => decide (a.2≠a.1.2))

def exits (G : Input t q) (g : Option (Fin 3 × Fin q)) : List (Anchor t) :=
  ((anchors t).filter (fun a => decide (group G a.1=g))).filter (fun a => decide (a.2=a.1.2))

def ring (G : Input t q) (g : Option (Fin 3 × Fin q)) := entrances G g ++ exits G g

theorem mem_entrances (G : Input t q) (g) (a : Anchor t) :
    a∈entrances G g ↔ group G a.1=g ∧ a.2≠a.1.2 := by
  rcases a with ⟨⟨i,s⟩,j⟩
  simp [entrances,anchors,and_comm]

theorem mem_exits (G : Input t q) (g) (a : Anchor t) :
    a∈exits G g ↔ group G a.1=g ∧ a.2=a.1.2 := by
  rcases a with ⟨⟨i,s⟩,j⟩
  simp [exits,anchors,and_comm]

theorem mem_ring (G : Input t q) (g) (a : Anchor t) : a∈ring G g ↔ group G a.1=g := by
  rcases a with ⟨⟨i,s⟩,j⟩
  simp [ring,mem_entrances,mem_exits]; tauto

theorem ring_nodup (G : Input t q) (g) : (ring G g).Nodup := by
  have h : (anchors t).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).product (List.nodup_finRange _)
  apply List.Nodup.append ((h.filter _).filter _) ((h.filter _).filter _)
  intro a ha hb
  simp only [List.mem_filter,decide_eq_true_eq] at ha hb
  exact ha.2 hb.2

def next (G : Input t q) (a : Anchor t) := (ring G (group G a.1)).formPerm a

def allowed (G : Input t q) : Node t → Node t → Bool
  | .inl s,.inl u => decide (s=u)
  | .inl s,.inr b => decide (s.2≠b.1.2 ∧ b=arrival s b.1.2)
  | .inr a,.inl s => decide (a=parent s)
  | .inr a,.inr b => decide (a=b ∨ next G a=b)

def mask (G : Input t q) (i j : Fin (size t)) := allowed G (number.symm i) (number.symm j)

theorem supported (G : Input t q) : Supported (mask G) (Equiv.refl _) := by
  intro i
  simp only [mask,Equiv.refl_apply]
  cases number.symm i <;> simp [allowed]

private abbrev Walk (G : Input t q) := ReflTransGen (fun x y => allowed G x y=true)

private theorem ring_length (G : Input t q) (a : Anchor t) :
    2 ≤ (ring G (group G a.1)).length := by
  let b : Anchor t := (a.1,if a.2=0 then 1 else 0)
  have ne : a≠b := by
    intro h
    have eq := congrArg Prod.snd h
    by_cases z : a.2=0 <;> simp [b,z] at eq
  have sub : {a,b} ⊆ (ring G (group G a.1)).toFinset := by
    intro c hc
    rcases mem_insert.mp hc with rfl|hc
    · exact List.mem_toFinset.mpr ((mem_ring ..).mpr rfl)
    · obtain rfl := mem_singleton.mp hc
      exact List.mem_toFinset.mpr ((mem_ring ..).mpr rfl)
  have bound := card_le_card sub
  rwa [card_pair ne,List.toFinset_card_of_nodup (ring_nodup ..)] at bound

theorem next_ne (G : Input t q) (a : Anchor t) : next G a≠a := by
  intro eq
  have len := ((ring G (group G a.1)).formPerm_apply_mem_eq_self_iff (ring_nodup ..) a
    ((mem_ring ..).mpr rfl)).mp eq
  have bound := ring_length G a
  omega

theorem next_group (G : Input t q) (a : Anchor t) : group G (next G a).1=group G a.1 :=
  (mem_ring ..).mp (List.formPerm_apply_mem_of_mem ((mem_ring G (group G a.1) a).mpr rfl))

theorem ring_path (G : Input t q) (a b : Anchor t) (eq : group G a.1=group G b.1) :
    ReflTransGen (fun u v => next G u=v) a b := by
  let L := ring G (group G a.1)
  have ha : a∈L := (mem_ring ..).mpr rfl
  have hb : b∈L := (mem_ring ..).mpr eq.symm
  have nd := ring_nodup G (group G a.1)
  have len : 2 ≤ L.length := ring_length G a
  have cyc := List.isCycle_formPerm nd len
  have moved (u : Anchor t) (hu : u∈L) : L.formPerm u≠u :=
    fun fixed => by have := (L.formPerm_apply_mem_eq_self_iff nd u hu).mp fixed; omega
  obtain ⟨k,hk⟩ := (cyc.sameCycle (moved a ha) (moved b hb)).exists_nat_pow_eq
  have steps (j : ℕ) : (L.formPerm^j) a∈L ∧ ReflTransGen (fun u v => next G u=v) a ((L.formPerm^j) a) := by
    induction j with
    | zero => exact ⟨ha,.refl⟩
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      refine ⟨List.formPerm_apply_mem_of_mem ih.1,ih.2.tail ?_⟩
      have groupEq := (mem_ring ..).mp ih.1
      simp [next,groupEq,L]
  exact hk ▸ (steps k).2

private theorem around (G : Input t q) (a b : Anchor t) (eq : group G a.1=group G b.1) :
    Walk G (.inr a) (.inr b) := by
  have path := ring_path G a b eq
  clear eq
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (by simp [allowed,edge])

private theorem send (G : Input t q) (s : Slot t) (j : Fin 4) (ne : s.2≠j) :
    Walk G (.inr (parent s)) (.inr (arrival s j)) :=
  (ReflTransGen.single (b:=Sum.inl s) (by simp [allowed])).tail (by simp [allowed,arrival,ne])

private theorem anchor_walk (G : Input t q) (a b : Anchor t) :
    Walk G (.inr a) (.inr b) := by
  let u := a.1
  let v := b.1
  let h : Slot t := (u.1,0)
  let k : Slot t := (v.1,0)
  have common : group G h=group G k := rfl
  have enter : Walk G (.inr a) (.inr (parent h)) := by
    by_cases eq : u.2=0
    · exact around G _ _ (by change group G u=group G h; simp [h,group,eq])
    · exact (around G a (parent u) rfl).trans ((send G u 0 eq).trans (around G _ _ rfl))
  have leave : Walk G (.inr (parent k)) (.inr b) := by
    by_cases eq : v.2=0
    · exact around G _ _ (by change group G k=group G v; simp [k,group,eq])
    · exact (send G k v.2 (Ne.symm eq)).trans (around G _ _ rfl)
  exact enter.trans ((around G _ _ common).trans leave)

private theorem escape (G : Input t q) (s : Slot t) :
    ∃ a : Anchor t, Walk G (.inl s) (.inr a) := by
  let j : Fin 4 := if s.2=0 then 1 else 0
  have ne : s.2≠j := by by_cases eq : s.2=0 <;> simp [j,eq]
  exact ⟨arrival s j,.single (by simp [allowed,arrival,ne])⟩

theorem strongly_connected (G : Input t q) (x y : Node t) : Walk G x y := by
  have into (a : Anchor t) (z : Node t) : Walk G (.inr a) z := by
    cases z with
    | inr b => exact anchor_walk G a b
    | inl s => exact (anchor_walk G a (parent s)).tail (by simp [allowed])
  cases x with
  | inr a => exact into a y
  | inl s => obtain ⟨a,go⟩ := escape G s; exact go.trans (into a y)

theorem full_support (G : Input t q) : prune (mask G) (Equiv.refl _)=mask G := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [prune_iff _ _ (supported G)]
  have used := used_iff _ (Equiv.refl _) (supported G) j i
  simp only [Equiv.refl_apply] at used
  rw [used]
  refine and_iff_left ?_
  have path := strongly_connected G (number.symm j) (number.symm i)
  have lift : ReflTransGen (fun x y => mask G x y=true) j i := by
    have travel (a b : Node t) (w : Walk G a b) :
        ReflTransGen (fun x y => mask G x y=true) (number a) (number b) := by
      induction w with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail (by simpa [mask] using edge)
    simpa using travel _ _ path
  exact ReflTransGen.swap _ _ lift

open ExactOneSingleVertexChoice

def selector (s : Slot t) : Vertex (size t) := .inl (number (.inl s))

theorem selector_injective : Function.Injective (selector (t:=t)) := by
  intro x y eq
  exact Sum.inl.inj (number.injective (Sum.inl.inj eq))

private def neighbor (s : Slot t) (j : Fin 4) : Fin (size t) :=
  number (if j=s.2 then .inl s else .inr (arrival s j))

theorem selector_degree (G : Input t q) (s : Slot t) : degree (mask G) (selector s)=4 := by
  have inj : Function.Injective (neighbor s) := by
    intro i j eq
    have h := number.injective eq
    by_cases a : i=s.2 <;> by_cases b : j=s.2 <;> simp_all [neighbor,arrival]
  have eq : univ.filter (fun j => mask G (number (.inl s)) j=true) = univ.image (neighbor s) := by
    ext j
    obtain ⟨(u|a),rfl⟩ := number.surjective j
    · simp only [mem_filter,mem_univ,true_and,mask,Equiv.symm_apply_apply,allowed,decide_eq_true_eq,
        mem_image]
      constructor
      · rintro rfl; exact ⟨s.2,by simp [neighbor]⟩
      · rintro ⟨z,h⟩
        by_cases eq : z=s.2 <;> simp_all [neighbor]
    · simp only [mem_filter,mem_univ,true_and,mask,Equiv.symm_apply_apply,allowed,decide_eq_true_eq,
        mem_image]
      constructor
      · rintro ⟨ne,same⟩
        exact ⟨a.1.2,by simp [neighbor,Ne.symm ne,same.symm]⟩
      · rintro ⟨z,h⟩
        by_cases eq : z=s.2 <;> simp_all [neighbor,arrival]
        subst a
        exact ⟨Ne.symm eq,rfl⟩
  change (univ.filter _).card=4
  rw [eq,card_image_of_injective _ inj]
  simp

private def prev (G : Input t q) (b : Anchor t) := (ring G (group G b.1)).formPerm.symm b

private theorem prev_next (G : Input t q) (a : Anchor t) : prev G (next G a)=a := by
  unfold prev
  rw [next_group]
  exact Equiv.symm_apply_apply _ _

private theorem cap_three {α : Type*} [DecidableEq α] {L : Finset α} (a b c : α)
    (cover : ∀ i∈L, i=a ∨ i=b ∨ i=c) : L.card≤3 := by
  have h : L ⊆ {a,b,c} := fun i hi => by simpa using cover i hi
  have h1 := card_insert_le a ({b,c} : Finset α)
  have h2 := card_insert_le b ({c} : Finset α)
  have h3 := card_le_card h
  simp only [card_singleton] at h2
  omega

theorem degree_cases (G : Input t q) (v : Vertex (size t)) :
    degree (mask G) v≤3 ∨ ∃ s : Slot t, selector s=v := by
  cases v with
  | inl i =>
    obtain ⟨(s|a),rfl⟩ := number.surjective i
    · exact Or.inr ⟨s,rfl⟩
    · left
      apply cap_three (number (.inr a)) (number (.inr (next G a))) (number (.inl a.1))
      intro j hj
      have yes := (mem_filter.mp hj).2
      obtain ⟨(u|b),rfl⟩ := number.surjective j
      · have h : a=parent u := by simpa only [mask,Equiv.symm_apply_apply,allowed,decide_eq_true_eq] using yes
        subst a
        exact Or.inr (Or.inr rfl)
      · simp [mask,allowed] at yes
        rcases yes with rfl|rfl <;> simp
  | inr j =>
    left
    obtain ⟨(s|b),rfl⟩ := number.surjective j
    · apply cap_three (number (.inl s)) (number (.inr (parent s))) (number (.inl s))
      intro i hi
      have yes := (mem_filter.mp hi).2
      obtain ⟨(u|a),rfl⟩ := number.surjective i
      · simp [mask,allowed] at yes; simp [yes]
      · simp [mask,allowed] at yes; simp [yes]
    · apply cap_three (number (.inr b)) (number (.inr (prev G b))) (number (.inl (b.1.1,b.2)))
      intro i hi
      have yes := (mem_filter.mp hi).2
      obtain ⟨(s|a),rfl⟩ := number.surjective i
      · have h : s.2≠b.1.2 ∧ b=arrival s b.1.2 := by
          simpa only [mask,Equiv.symm_apply_apply,allowed,decide_eq_true_eq] using yes
        exact Or.inr (Or.inr (congrArg (fun z : Slot t => number (.inl z))
          (Prod.ext (congrArg (fun a : Anchor t => a.1.1) h.2).symm (congrArg Prod.snd h.2).symm)))
      · simp [mask,allowed] at yes
        rcases yes with rfl|rfl
        · simp
        · simp [prev_next]

theorem budget_forces (G : Input t q) (T : Finset (Vertex (size t))) (k : ℕ) (budget : T.card≤k)
    (tight : 2^k*ExactOneVertexMarginal.cost (mask G) (Equiv.refl _) T ≤
      ExactOneVertexMarginal.cost (mask G) (Equiv.refl _) ∅) :
    T.card=k ∧ ∀ v∈T, ∃ s : Slot t, selector s=v := by
  have cap (v) : degree (mask G) v≤4 := by
    rcases degree_cases G v with h|⟨s,rfl⟩
    · omega
    · rw [selector_degree]
  have h := ExactOneQuarticThreshold.budget_forces _ _ (supported G) cap T k budget tight
  refine ⟨h.1,fun v hv => ?_⟩
  rcases degree_cases G v with low|hit
  · have := h.2 v hv; omega
  · exact hit

/-- Number of source elements with no surviving orientation. -/
def uncovered (G : Input t q) (R : Finset (Slot t)) :=
  (univ.filter (fun e : Fin 3 × Fin q => ∀ s∈R, G s.1 e.1≠e.2)).card

def matching (G : Input t q) (P : Finset (Fin t)) :=
  P.card=q ∧ ∀ a : Fin 3, ∀ i : Fin q, ∃ h∈P, G h a=i

theorem covers (G : Input t q) (R : Finset (Slot t)) :
    uncovered G R=0 ↔ ∀ a : Fin 3, ∀ i : Fin q, ∃ s∈R, G s.1 a=i := by
  simp [uncovered,Finset.filter_eq_empty_iff,Prod.forall]

theorem survivors_iff (G : Input t q) :
    (∃ R : Finset (Slot t), R.card=q ∧ uncovered G R=0) ↔ ∃ P, matching G P := by
  constructor
  · rintro ⟨R,sizeR,zero⟩
    let P := R.image Prod.fst
    have full := (covers G R).mp zero
    have span (a) (i) : ∃ h∈P, G h a=i := by
      obtain ⟨s,hs,eq⟩ := full a i
      exact ⟨s.1,mem_image_of_mem _ hs,eq⟩
    have onto : P.image (fun h => G h 0)=univ := by
      apply eq_univ_of_forall
      intro i; exact mem_image.mpr (span 0 i)
    have low := card_image_le (s:=P) (f:=fun h => G h 0)
    rw [onto,card_univ,Fintype.card_fin] at low
    exact ⟨P,Nat.le_antisymm (card_image_le.trans_eq sizeR) low,span⟩
  · rintro ⟨P,sizeP,span⟩
    let f (h : Fin t) : Slot t := (h,0)
    refine ⟨P.image f,(card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)).trans sizeP,
      (covers G _).mpr ?_⟩
    intro a i
    obtain ⟨h,hh,eq⟩ := span a i
    exact ⟨f h,mem_image_of_mem _ hh,eq⟩

def pinned (R : Finset (Slot t)) : Finset (Vertex (size t)) := Rᶜ.image selector

theorem pin_card (R : Finset (Slot t)) : (pinned R).card=4*t-R.card := by
  simp [pinned,card_image_of_injective _ selector_injective,card_compl,Slot,Fintype.card_prod,Nat.mul_comm]

/-- A cost identity for selector sets reduces the executable, unrestricted budget decision to 3DM. -/
theorem threshold_of_score (G : Input t q) (feasibleSize : q ≤ 4*t)
    (present : uncovered G univ=0)
    (score : ∀ R : Finset (Slot t), ExactOneVertexMarginal.cost (mask G) (Equiv.refl _) (pinned R) =
        2^(12*t+1-(4*t-R.card)+uncovered G R)) :
    ExactOneBudgetChoice.check (mask G) (Equiv.refl _) (4*t-q) (2^(12*t+1-(4*t-q)))=true ↔
      ∃ P, matching G P := by
  let k := 4*t-q
  let A := 12*t+1
  let C := ExactOneVertexMarginal.cost (mask G) (Equiv.refl _)
  have base : C ∅=2^A := by simpa [pinned,present,Slot,Fintype.card_prod,Nat.mul_comm,C,A] using score univ
  have bound : k ≤ A := by dsimp [k,A]; omega
  have target : 2^k*2^(A-k)=2^A := by rw [←pow_add,Nat.add_sub_of_le bound]
  rw [ExactOneBudgetChoice.check_iff _ _ (supported G),← survivors_iff]
  constructor
  · rintro ⟨T,pass⟩
    have ok : T.card≤k ∧ C T≤2^(A-k) := of_decide_eq_true pass
    have force := budget_forces G T k ok.1 ((Nat.mul_le_mul_left (2^k) ok.2).trans_eq (target.trans base.symm))
    let R := univ.filter (fun s : Slot t => selector s∉T)
    have eq : pinned R=T := by
      ext v
      simp only [pinned,mem_image,mem_compl,R,mem_filter,mem_univ,true_and,not_not]
      constructor
      · rintro ⟨s,h,rfl⟩; exact h
      · intro hv; obtain ⟨s,rfl⟩ := force.2 v hv; exact ⟨s,hv,rfl⟩
    have count := pin_card R
    rw [eq,force.1] at count
    have le : R.card ≤ 4*t := by simpa [Slot,Fintype.card_prod,Nat.mul_comm] using card_le_univ R
    have nr : R.card=q := by dsimp [k] at count; omega
    refine ⟨R,nr,?_⟩
    have val := score R
    rw [eq,nr] at val
    change C T=2^(A-k+uncovered G R) at val
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (val ▸ ok.2)
    omega
  · rintro ⟨R,nr,zero⟩
    have val := score R
    rw [nr,zero,Nat.add_zero] at val
    exact ⟨pinned R,decide_eq_true ⟨(pin_card R).trans_le (nr ▸ le_rfl),val.le⟩⟩

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleCover

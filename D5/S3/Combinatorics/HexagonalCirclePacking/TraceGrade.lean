/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/TraceGrade
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/TraceGrade
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The grammar grade counts distinct lower tangency centres of the arc trace. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.ArcGrammar

/-! The grammar grade counts distinct lower tangency centres of the arc trace. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

/-- The lower - center IDs, deduplicated across all trace vertices. -/
def lowerCenters : List Vertex → Finset (Int × Int)
  | [] => ∅
  | v :: vs =>
    match v.port with
    | .X => lowerCenters vs
    | .L => insert (v.x + 1, (v.height : Int) - 1) (lowerCenters vs)
    | .R => insert (v.x - 1, (v.height : Int) - 1) (lowerCenters vs)

def traceKiss (vs : List Vertex) (last : Vertex) : Nat :=
  (lowerCenters (vs ++ [last])).card

/-- The comparison between the grammar weight and the independent
    discrete contact count. -/
def ArcGradeCorrect : Prop :=
  ∀ (p : NonemptyGrammar) (x : Int) (vs : List Vertex),
    ArcTrace origin p.arcWord vs ⟨x, 0, .X⟩ → p.grade = traceKiss vs ⟨x, 0, .X⟩

/-- Grade on the discrete carrier uses a witness trace and its contact set. -/
def ArcPacking (n : Nat) :=
  {w : List Arc // w ≠ [] ∧ ∃ x vs, ArcTrace origin w vs ⟨x, 0, .X⟩ ∧
    traceKiss vs ⟨x, 0, .X⟩ = n}

private noncomputable def grammarArcFiberEquiv (n : Nat) (parse : ArcParseComplete)
    (grade : ArcGradeCorrect) :
    {p : NonemptyGrammar // p.grade = n} ≃ ArcPacking n := by
  classical
  refine Equiv.ofBijective (fun p => ⟨p.1.arcWord, p.1.arcWord_nonempty, ?_⟩) ?_
  · obtain ⟨x, vs, hw⟩ := p.1.arcTrace 0 0
    exact ⟨x, vs, hw, (grade p.1 x vs hw).symm.trans p.2⟩
  · constructor
    · intro p q eq
      have e : p.1.arcWord = q.1.arcWord := congrArg Subtype.val eq
      obtain ⟨only, _, unique⟩ := parse p.1.arcWord p.1.arcValid
      exact Subtype.ext ((unique p.1 rfl).trans (unique q.1 e.symm).symm)
    · rintro ⟨w, ne, x, vs, hw, hkiss⟩
      obtain ⟨p, eq, _⟩ := parse w ⟨ne, x, vs, hw⟩
      exact ⟨⟨p, (grade p x vs (eq.symm ▸ hw)).trans hkiss⟩, Subtype.ext eq⟩

private def productFiberEquiv (n : Nat) :
    (Bool × {p : NonemptyGrammar // p.grade = n}) ≃
      {p : Bool × NonemptyGrammar // p.2.grade = n} where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun x := (x.1.1, ⟨x.1.2, x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def arcPackingPathsEquiv (n : Nat) (hn : 0 < n)
    (parse : ArcParseComplete) (grade : ArcGradeCorrect) :
    (Bool × ArcPacking n) ≃ (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) :=
  (Equiv.prodCongr (Equiv.refl Bool) (grammarArcFiberEquiv n parse grade).symm).trans
    ((productFiberEquiv n).trans (grammarPathsEquiv n hn))

theorem lowerCenters_append (vs ws : List Vertex) :
    lowerCenters (vs ++ ws) = lowerCenters vs ∪ lowerCenters ws := by
  induction vs with
  | nil => simp [lowerCenters]
  | cons v vs ih =>
    cases hp : v.port <;>
      simp [lowerCenters, hp, ih, Finset.insert_union]

private def contacts (vs : List Vertex) (z : Vertex) : Finset (Int × Int) :=
  lowerCenters (vs ++ [z])

@[simp] private theorem contacts_X (vs : List Vertex) (y : Int) (h : Nat) :
    contacts vs ⟨y, h, .X⟩ = lowerCenters vs := by
  simp [contacts, lowerCenters_append, lowerCenters]

/-- The trace and the contact set use the original vertices, including the final endpoint.
    Contacts in an A - word are strictly inside its horizontal interval. -/
private def ContactTrace (aux : Bool) (x y : Int) (h : Nat) (w : List Arc) (n : Nat) : Prop :=
  let v : Vertex := ⟨x, if aux then h + 1 else h, if aux then .L else .X⟩
  let z : Vertex := ⟨y, if aux then h + 1 else h, if aux then .R else .X⟩
  ∃ vs, ArcTrace v w vs z ∧ (contacts vs z).card = n ∧
    ∀ c ∈ contacts vs z, if aux then x ≤ c.1 ∧ c.1 ≤ y else x < c.1 ∧ c.1 < y

private theorem ContactTrace.empty (x : Int) (h : Nat) :
    ContactTrace false x x h [] 0 := by
  refine ⟨[], .nil _, rfl, ?_⟩
  simp [contacts, lowerCenters]

private theorem ContactTrace.flat (x : Int) (h : Nat) :
    ContactTrace true x (x + 2) h [.f] 1 := by
  refine ⟨_, .cons (.f x (h + 1)) (.nil _), ?_, ?_⟩
  · simp [contacts, lowerCenters, show x + 2 - 1 = x + 1 by omega]
  · intro c hc
    have he : c = (x + 1, (h : Int)) := by
      simpa [contacts, lowerCenters, show x + 2 - 1 = x + 1 by omega] using hc
    subst c
    dsimp
    omega

private theorem ContactTrace.block {x y z : Int} {h n m : Nat} {u t : List Arc}
    (body : ContactTrace true (x + 1) y h u n)
    (tail : ContactTrace false (y + 1) z h t m) :
    ContactTrace false x z h (.u :: (u ++ .d :: t)) (n + m) := by
  obtain ⟨vs, ht, hn, hb⟩ := body
  obtain ⟨ws, hs, hm, hr⟩ := tail
  let S := contacts vs ⟨y, h + 1, .R⟩
  let T := contacts ws ⟨z, h, .X⟩
  let full := ⟨x, h, .X⟩ :: (vs ++ ⟨y, h + 1, .R⟩ :: ws)
  have he : contacts full ⟨z, h, .X⟩ = S ∪ T := by
    simp [full, S, T, contacts, lowerCenters_append, lowerCenters, Finset.insert_union]
  refine ⟨full, .cons (.u x h) (ht.append (.cons (.d y h) hs)), ?_, ?_⟩
  · change (contacts full ⟨z, h, .X⟩).card = _
    rw [he, Finset.card_union_of_disjoint, show S.card = n from hn, show T.card = m from hm]
    exact Finset.disjoint_left.mpr (by
      intro c hc hd
      have hc := (hb c hc).2
      have hd := (hr c hd).1
      omega)
  · intro c hc
    change c ∈ contacts full ⟨z, h, .X⟩ at hc
    rw [he, Finset.mem_union] at hc
    have hy : x + 1 ≤ y := ht.x_le
    have hz : y + 1 ≤ z := hs.x_le
    rcases hc with hc | hc
    · have hb := hb c hc
      change x + 1 ≤ c.1 ∧ c.1 ≤ y at hb
      change x < c.1 ∧ c.1 < z
      omega
    · have hr := hr c hc
      change y + 1 < c.1 ∧ c.1 < z at hr
      change x < c.1 ∧ c.1 < z
      omega

private theorem ContactTrace.next {x y z : Int} {h n m : Nat} {u t : List Arc}
    (first : ContactTrace true x y h u n)
    (tail : ContactTrace true (y + 2) z h t m) :
    ContactTrace true x z h (u ++ .barF :: t) (n + m) := by
  obtain ⟨vs, ht, hn, hb⟩ := first
  obtain ⟨ws, hs, hm, hr⟩ := tail
  let S := contacts vs ⟨y, h + 1, .R⟩
  let T := contacts ws ⟨z, h + 1, .R⟩
  let full := vs ++ ⟨y, h + 1, .R⟩ :: ws
  have he : contacts full ⟨z, h + 1, .R⟩ = S ∪ T := by
    change lowerCenters ((vs ++ ⟨y, h + 1, .R⟩ :: ws) ++ [⟨z, h + 1, .R⟩]) =
      lowerCenters (vs ++ [⟨y, h + 1, .R⟩]) ∪ lowerCenters (ws ++ [⟨z, h + 1, .R⟩])
    simp only [← lowerCenters_append, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨full, ht.append (.cons (.barF y (h + 1)) hs), ?_, ?_⟩
  · change (contacts full ⟨z, h + 1, .R⟩).card = _
    rw [he, Finset.card_union_of_disjoint, show S.card = n from hn, show T.card = m from hm]
    exact Finset.disjoint_left.mpr (by
      intro c hc hd
      have hc := (hb c hc).2
      have hd := (hr c hd).1
      omega)
  · intro c hc
    change c ∈ contacts full ⟨z, h + 1, .R⟩ at hc
    rw [he, Finset.mem_union] at hc
    have hy : x ≤ y := ht.x_le
    have hz : y + 2 ≤ z := hs.x_le
    rcases hc with hc | hc
    · have hb := hb c hc
      change x ≤ c.1 ∧ c.1 ≤ y at hb
      change x ≤ c.1 ∧ c.1 ≤ z
      omega
    · have hr := hr c hc
      change y + 2 ≤ c.1 ∧ c.1 ≤ z at hr
      change x ≤ c.1 ∧ c.1 ≤ z
      omega

private theorem ContactTrace.wrap {x y : Int} {h n : Nat} {w : List Arc}
    (inside : ContactTrace false (x + 1) y (h + 1 + 1) w n) :
    ContactTrace true x (y + 1) h (.barU :: (w ++ [.barD])) (if w = [] then 1 else 2 + n) := by
  obtain ⟨vs, ht, hn, hb⟩ := inside
  change ArcTrace ⟨x + 1, h + 1 + 1, .X⟩ w vs ⟨y, h + 1 + 1, .X⟩ at ht
  let left : Int × Int := (x + 1, h)
  let right : Int × Int := (y, h)
  let S := contacts vs ⟨y, h + 1 + 1, .X⟩
  let full := ⟨x, h + 1, .L⟩ :: (vs ++ [⟨y, h + 1 + 1, .X⟩])
  have he : contacts full ⟨y + 1, h + 1, .R⟩ = insert left (insert right S) := by
    simp [full, S, left, right, contacts, lowerCenters, lowerCenters_append,
      show y + 1 - 1 = y by omega]
  refine ⟨full, .cons (.barU x (h + 1)) (ht.append (.cons (.barD y (h + 1)) (.nil _))), ?_, ?_⟩
  · change (contacts full ⟨y + 1, h + 1, .R⟩).card = _
    rw [he]
    by_cases hw : w = []
    · subst w
      cases ht
      simp [left, right, S, lowerCenters]
    · rw [ite_eq_right hw]
      have hxy : x + 1 < y := ht.x_lt hw
      have hright : right ∉ S := by
        intro hc
        have hk := (hb right hc).2
        exact (lt_irrefl y) hk
      have hleft : left ∉ insert right S := by
        intro hc
        rcases Finset.mem_insert.mp hc with heq | hc
        · have hx := congrArg Prod.fst heq
          dsimp [left, right] at hx
          omega
        · have hk := (hb left hc).1
          exact (lt_irrefl (x + 1)) hk
      rw [Finset.card_insert_of_notMem hleft, Finset.card_insert_of_notMem hright,
        show S.card = n from hn]
      omega
  · intro c hc
    change c ∈ contacts full ⟨y + 1, h + 1, .R⟩ at hc
    rw [he] at hc
    have hxy : x + 1 ≤ y := ht.x_le
    rcases Finset.mem_insert.mp hc with rfl | hc
    · change x ≤ x + 1 ∧ x + 1 ≤ y + 1
      omega
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · change x ≤ y ∧ y ≤ y + 1
        omega
      · have hk := hb c hc
        change x + 1 < c.1 ∧ c.1 < y at hk
        change x ≤ c.1 ∧ c.1 ≤ y + 1
        omega

private theorem Grammar.contactTrace {aux b : Bool} (p : Grammar aux b) (x : Int) (h : Nat) :
    ∃ y, ContactTrace aux x y h p.arcWord p.grade := by
  induction p generalizing x h with
  | empty =>
    exact ⟨x, ContactTrace.empty x h⟩
  | block body rest ihBody ihRest =>
    obtain ⟨y, byBody⟩ := ihBody (x + 1) h
    obtain ⟨z, byRest⟩ := ihRest (y + 1) h
    exact ⟨z, byBody.block byRest⟩
  | flat =>
    exact ⟨x + 2, ContactTrace.flat x h⟩
  | flatNext rest ih =>
    obtain ⟨z, byRest⟩ := ih (x + 2 + 2) h
    exact ⟨z, (ContactTrace.flat x h).next byRest⟩
  | wrap i ih =>
    obtain ⟨y, byInside⟩ := ih (x + 1) (h + 1 + 1)
    refine ⟨y + 1, ?_⟩
    cases i <;> simpa [Grammar.arcWord, Grammar.grade] using byInside.wrap
  | wrapNext i rest ihi iht =>
    obtain ⟨y, byInside⟩ := ihi (x + 1) (h + 1 + 1)
    obtain ⟨z, byRest⟩ := iht (y + 1 + 2) h
    refine ⟨z, ?_⟩
    cases i <;>
      simpa [Grammar.arcWord, Grammar.grade, List.append_assoc] using byInside.wrap.next byRest

theorem arcGradeCorrect : ArcGradeCorrect := by
  intro p x vs ht
  obtain ⟨y, ws, hpath, hcard, _⟩ := p.contactTrace 0 0
  have hpath : ArcTrace origin p.arcWord ws ⟨y, 0, .X⟩ := hpath
  obtain ⟨rfl, he⟩ := ht.trace_unique hpath
  have hxy : x = y := congrArg Vertex.x he
  subst y
  exact hcard.symm

noncomputable def checkedArcPackingPathsEquiv (n : Nat) (hn : 0 < n) :
    (Bool × ArcPacking n) ≃ (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) :=
  arcPackingPathsEquiv n hn arcParseComplete arcGradeCorrect

end D5.S3.Combinatorics.HexagonalCirclePacking

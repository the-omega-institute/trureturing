/- GID: D5/S3/Geometry/AngularReadouts/ExposedCapDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExposedCapDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exposed high outputs of ordered cells leave Horn constraints on walls; positive cap pins split disjointly and saturation decides each branch. -/
import D5.S3.Geometry.AngularReadouts.TetrahedralThreeLiteral

namespace D5.S3.Geometry.AngularReadouts.ExposedCapDecision
open TetrahedralThreeLiteral TetrahedralPrefixWindow
set_option autoImplicit false

/-- The high output is the exposed cap. The other three slots are walls. -/
structure Wall (n : ℕ) where
  left : Fin n
  right : Fin n
  low : Fin n
deriving DecidableEq

variable {n k : ℕ}
abbrev Model (n : ℕ) := Finset (Fin n)

def bit (s : Model n) (i : Fin n) := decide (i ∈ s)

def accepts (w : Wall n) (s : Model n) (cap : Bool) :=
  cell (bit s w.left) (bit s w.right) cap (bit s w.low)

/-- The wall tuple represents a Horn implication with two premises. Repetition
    gives a single-premise implication. -/
def enabled (w : Wall n) (s : Model n) : Prop := w.left ∈ s ∧ w.right ∈ s
instance (w : Wall n) (s : Model n) : Decidable (enabled w s) := by unfold enabled; infer_instance

def rules (w : Wall n) : List (Wall n) :=
  [w,⟨w.low,w.low,w.left⟩,⟨w.low,w.low,w.right⟩]

def closed (r : List (Wall n)) (s : Model n) := ∀ w ∈ r, enabled w s → w.low ∈ s

theorem accepts_iff (w : Wall n) (s : Model n) (z : Bool) :
    accepts w s z ↔ closed (rules w) s ∧ z = (bit s w.left || bit s w.right) := by
  simp only [accepts, cell, face_order_iff, closed, rules, enabled, List.mem_cons,
    List.not_mem_nil, or_false, bit]
  by_cases a : w.left ∈ s <;> by_cases b : w.right ∈ s <;> by_cases c : w.low ∈ s <;>
    simp_all

/-- All enabled consequences of a round are added together. -/
def grow (r : List (Wall n)) (s : Model n) : Model n :=
  s ∪ ((r.filter (fun w => decide (enabled w s))).map Wall.low).toFinset

private theorem mem_grow (r : List (Wall n)) (s : Model n) (i : Fin n) :
    i ∈ grow r s ↔ i ∈ s ∨ ∃ w ∈ r, enabled w s ∧ w.low = i := by
  simp [grow, and_assoc]

private theorem grow_sub (r : List (Wall n)) {s t : Model n} (hs : s ⊆ t) (ht : closed r t) :
    grow r s ⊆ t := by
  intro i hi
  rcases (mem_grow ..).1 hi with h | ⟨w,hw,he,rfl⟩
  · exact hs h
  · exact ht w hw ⟨hs he.1,hs he.2⟩

/-- The measure counts unforced variables. The executable returns the least
    closed superset, together with proofs of soundness and minimality. -/
def saturation (r : List (Wall n)) (s : Model n) :
    {t : Model n // s ⊆ t ∧ closed r t ∧ ∀ u : Model n, s ⊆ u → closed r u → t ⊆ u} :=
  if h : grow r s = s then
    ⟨s,Finset.Subset.refl _,fun w hw he => h ▸ (mem_grow r s w.low).2 (.inr ⟨w,hw,he,rfl⟩),
      fun _ sub _ => sub⟩
  else
    let next := saturation r (grow r s)
    have sub : s ⊆ grow r s := Finset.subset_union_left
    ⟨next.val,Finset.Subset.trans sub next.property.1,next.property.2.1,
      fun u hu hc => next.property.2.2 u (grow_sub r hu hc) hc⟩
termination_by n - s.card
decreasing_by
  have sub : s ⊆ grow r s := Finset.subset_union_left
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm h⟩)
  have bound := Finset.card_le_univ (grow r s)
  simp only [Fintype.card_fin] at bound
  omega

def yes (r : List (Wall n)) (on off : Model n) : Bool :=
  decide (Disjoint (saturation r on).val off)

theorem yes_iff (r : List (Wall n)) (on off : Model n) :
    yes r on off = true ↔ ∃ s : Model n, on ⊆ s ∧ Disjoint s off ∧ closed r s := by
  rw [yes,decide_eq_true_eq]
  constructor
  · intro d
    exact ⟨_,(saturation r on).property.1,d,(saturation r on).property.2.1⟩
  · rintro ⟨s,hs,hd,hc⟩
    exact hd.mono_left ((saturation r on).property.2.2 s hs hc)


/-- Each positive cap chooses its left input when that input is true. Its
    second branch forces the left input false and the right input true. -/
def search (r : List (Wall n)) (on off : Model n) : List (Fin n × Fin n) → Bool
  | [] => yes r on off
  | (a,b)::rest =>
    search r (insert a on) off rest || search r (insert b on) (insert a off) rest

theorem search_iff (r : List (Wall n)) (on off : Model n) (pins : List (Fin n × Fin n)) :
    search r on off pins = true ↔ ∃ s : Model n, on ⊆ s ∧ Disjoint s off ∧ closed r s ∧
      ∀ p ∈ pins, p.1 ∈ s ∨ p.2 ∈ s := by
  induction pins generalizing on off with
  | nil => simp [search,yes_iff]
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    simp only [search, Bool.or_eq_true, ih, Finset.insert_subset_iff, Finset.disjoint_insert_right,
      List.forall_mem_cons]
    constructor
    · rintro (⟨s,⟨ha,hon⟩,hoff,hc,hr⟩ | ⟨s,⟨hb,hon⟩,⟨_,hoff⟩,hc,hr⟩)
      · exact ⟨s,hon,hoff,hc,Or.inl ha,hr⟩
      · exact ⟨s,hon,hoff,hc,Or.inr hb,hr⟩
    · rintro ⟨s,hon,hoff,hc,hp,hr⟩
      by_cases ha : a ∈ s
      · exact Or.inl ⟨s,⟨ha,hon⟩,hoff,hc,hr⟩
      · exact Or.inr ⟨s,⟨hp.resolve_left ha,hon⟩,⟨ha,hoff⟩,hc,hr⟩

structure Network (n : ℕ) where
  freeCaps : List (Wall n)
  zeroCaps : List (Wall n)
  oneCaps : List (Wall n)
  on : Model n
  off : Model n

def allows (N : Network n) (s : Model n) :=
  N.on ⊆ s ∧ Disjoint s N.off ∧
    (∀ w ∈ N.freeCaps, ∃ z, accepts w s z) ∧
    (∀ w ∈ N.zeroCaps, accepts w s false) ∧ (∀ w ∈ N.oneCaps, accepts w s true)

private def allRules (N : Network n) :=
  (N.freeCaps ++ N.zeroCaps ++ N.oneCaps).flatMap rules

private def allOff (N : Network n) :=
  N.off ∪ (N.zeroCaps.map Wall.left).toFinset ∪ (N.zeroCaps.map Wall.right).toFinset

def solve (N : Network n) :=
  search (allRules N) N.on (allOff N) (N.oneCaps.map (fun w => (w.left,w.right)))

private theorem allRules_iff (N : Network n) (s : Model n) :
    closed (allRules N) s ↔
      (∀ w ∈ N.freeCaps, closed (rules w) s) ∧
      (∀ w ∈ N.zeroCaps, closed (rules w) s) ∧ (∀ w ∈ N.oneCaps, closed (rules w) s) := by
  unfold allRules closed
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · intro h
    exact ⟨fun w hw x hx => h x ⟨w,Or.inl (Or.inl hw),hx⟩,
      fun w hw x hx => h x ⟨w,Or.inl (Or.inr hw),hx⟩,
      fun w hw x hx => h x ⟨w,Or.inr hw,hx⟩⟩
  · rintro ⟨f,z,o⟩ x ⟨w,(hw|hw)|hw,hx⟩
    · exact f w hw x hx
    · exact z w hw x hx
    · exact o w hw x hx

private theorem allOff_iff (N : Network n) (s : Model n) :
    Disjoint s (allOff N) ↔ Disjoint s N.off ∧
      ∀ w ∈ N.zeroCaps, w.left ∉ s ∧ w.right ∉ s := by
  unfold allOff
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
  simp only [Finset.disjoint_left, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨h,a⟩,b⟩
    exact ⟨h, fun w hw => ⟨fun hl => a hl ⟨w,hw,rfl⟩,fun hr => b hr ⟨w,hw,rfl⟩⟩⟩
  · rintro ⟨h,r⟩
    exact ⟨⟨h,fun _ hi ⟨w,hw,he⟩ => (r w hw).1 (he.symm ▸ hi)⟩,
      fun _ hi ⟨w,hw,he⟩ => (r w hw).2 (he.symm ▸ hi)⟩

private theorem free_iff (w : Wall n) (s : Model n) :
    (∃ z, accepts w s z) ↔ closed (rules w) s := by
  simp [accepts_iff]

private theorem zero_iff (w : Wall n) (s : Model n) :
    accepts w s false ↔ closed (rules w) s ∧ w.left ∉ s ∧ w.right ∉ s := by
  rw [accepts_iff]
  by_cases a : w.left ∈ s <;> by_cases b : w.right ∈ s <;> simp [bit,a,b]

private theorem one_iff (w : Wall n) (s : Model n) :
    accepts w s true ↔ closed (rules w) s ∧ (w.left ∈ s ∨ w.right ∈ s) := by
  rw [accepts_iff]
  by_cases a : w.left ∈ s <;> by_cases b : w.right ∈ s <;> simp [bit,a,b]

theorem solve_iff (N : Network n) : solve N = true ↔ ∃ s : Model n, allows N s := by
  rw [solve, search_iff]
  apply exists_congr
  intro s
  simp only [allRules_iff,allOff_iff,List.forall_mem_map,allows,free_iff,zero_iff,one_iff]
  constructor
  · rintro ⟨incl,⟨off,dark⟩,⟨free,z,o⟩,bright⟩
    exact ⟨incl,off,free,fun w hw => ⟨z w hw,dark w hw⟩,fun w hw => ⟨o w hw,bright w hw⟩⟩
  · rintro ⟨incl,off,free,z,o⟩
    exact ⟨incl,⟨off,fun w hw => (z w hw).2⟩,
      ⟨free,fun w hw => (z w hw).1,fun w hw => (o w hw).1⟩,fun w hw => (o w hw).2⟩

end D5.S3.Geometry.AngularReadouts.ExposedCapDecision

/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedSelectorBalance
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedSelectorBalance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count removed port rows and columns directly from the enabled crossings of the projected table. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupProduct

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorBalance
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOnePrescribedMinor ExactOneOrientedCrossingSum ExactOneOrientedGroupProduct
set_option autoImplicit false
variable {q : ℕ}
abbrev Group (q : ℕ) := Option (Fin 3 × Fin q)
private abbrev label (a : Anchor (q*q)) : Group q := group (triples q) a.1

def forward (i j : Fin q) : Slot (q*q) := (finProdFinEquiv (i,j),1)
def backward (i : Fin q) : Slot (q*q) := (finProdFinEquiv (i,i),2)
abbrev Enabled (S : Finset (Slot (q*q))) := ∀ s∈S, exitEnabled s=true

theorem classify (s : Slot (q*q)) (h : exitEnabled s=true) :
    (∃ i j, s=forward i j) ∨ ∃ i, s=backward i := by
  obtain ⟨n,z⟩ := s
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective n
  simp only [exitEnabled,Equiv.symm_apply_apply,decide_eq_true_eq] at h
  rcases h with rfl|⟨rfl,rfl⟩
  · exact Or.inl ⟨i,j,rfl⟩
  · exact Or.inr ⟨i,rfl⟩

private def codes (q : ℕ) : ((Fin q × Fin q) ⊕ Fin q) ↪ Slot (q*q) where
  toFun := Sum.elim (fun p => forward p.1 p.2) backward
  inj' := by
    rintro (⟨i,j⟩|i) (⟨u,v⟩|u) h
    · exact congrArg Sum.inl (finProdFinEquiv.injective (congrArg Prod.fst h))
    · exact False.elim ((by decide : (1 : Fin 4)≠2) (congrArg Prod.snd h))
    · exact False.elim ((by decide : (2 : Fin 4)≠1) (congrArg Prod.snd h))
    · exact congrArg Sum.inr (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h)))

private theorem group_forward (i j : Fin q) :
    label (parent (forward i j))=some (0,i) ∧ label (target (forward i j))=some (1,j) := by
  change some (0,(finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)=_ ∧
    some (1,(finProdFinEquiv.symm (finProdFinEquiv (i,j))).2)=_
  simp

private theorem group_backward (i : Fin q) :
    label (parent (backward i))=some (1,i) ∧ label (target (backward i))=some (0,i) := by
  change some (1,(finProdFinEquiv.symm (finProdFinEquiv (i,i))).2)=_ ∧
    some (0,(finProdFinEquiv.symm (finProdFinEquiv (i,i))).1)=_
  simp

private def cut (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q)) (g : Group q) :=
  S.filter (fun s => label (f s)=g)

private theorem tally (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q))
    (inj : Function.Injective f) (g : Group q) :
    (cut S f g).card + Fintype.card (Fiber (fun a : Free (fun i : S => f i.val) => label a.val) g)
      = Fintype.card (Fiber (fun a : Anchor (q*q) => label a) g) := by
  let φ : (cut S f g) ⊕ Fiber (fun a : Free (fun i : S => f i.val) => label a.val) g →
      Fiber (fun a : Anchor (q*q) => label a) g := Sum.elim
        (fun s => ⟨f s.val,(mem_filter.mp s.property).2⟩) (fun a => ⟨a.val.val,a.property⟩)
  have bij : Function.Bijective φ := by
    constructor
    · rintro (s|a) (t|b) eq
      · exact congrArg Sum.inl (Subtype.ext (inj (congrArg Subtype.val eq)))
      · exact False.elim (b.val.property ⟨s.val,(mem_filter.mp s.property).1⟩ (congrArg Subtype.val eq))
      · exact False.elim (a.val.property ⟨t.val,(mem_filter.mp t.property).1⟩ (congrArg Subtype.val eq.symm))
      · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (congrArg (fun x : Fiber (fun a : Anchor (q*q) => label a) g => x.val) eq)))
    · intro a
      by_cases found : ∃ i : S, f i.val=a.val
      · obtain ⟨i,h⟩ := found
        exact ⟨.inl ⟨i.val,mem_filter.mpr ⟨i.property,h ▸ a.property⟩⟩,Subtype.ext h⟩
      · exact ⟨.inr ⟨⟨a.val,fun i h => found ⟨i,h⟩⟩,a.property⟩,Subtype.ext rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective φ bij)

theorem balanced_cuts (S : Finset (Slot (q*q))) :
    ExactOneOrientedGroupProduct.Balanced S ↔ ∀ g, (cut S parent g).card=(cut S target g).card := by
  have hr : Function.Injective (parent (t:=q*q)) := fun _ _ h => congrArg Prod.fst h
  have hc : Function.Injective (target (t:=q*q)) := fun _ _ h =>
    Prod.ext (congrArg (fun a : Anchor (q*q) => a.1.1) h) (congrArg (fun a : Anchor (q*q) => a.2) h)
  unfold ExactOneOrientedGroupProduct.Balanced
  apply forall_congr'
  intro g
  have left := tally S parent hr g
  have right := tally S target hc g
  change Fintype.card (Fiber (fun a : Cols S => label a.val) g) =
    Fintype.card (Fiber (fun a : Rows S => label a.val) g) ↔ _
  have cancel {a b c d : ℕ} (h : a+b=c+d) : d=b ↔ a=c := by omega
  exact cancel (left.trans right.symm)

private theorem count (S : Finset (Slot (q*q))) (enabled : Enabled S) (f : Slot (q*q) → Anchor (q*q))
    (g : Group q) : (cut S f g).card =
    (∑ i, ∑ j, if label (f (forward i j))=g then (if forward i j∈S then 1 else 0) else 0) +
    ∑ i, if label (f (backward i))=g then (if backward i∈S then 1 else 0) else 0 := by
  classical
  let F (s : Slot (q*q)) : ℕ := if label (f s)=g then (if s∈S then 1 else 0) else 0
  have eq : (cut S f g).card=∑ s∈univ.map (codes q), F s := by
    have sub : cut S f g ⊆ univ.map (codes q) := by
      intro s h
      have hs := (mem_filter.mp h).1
      rcases classify s (enabled s hs) with ⟨i,j,rfl⟩|⟨i,rfl⟩
      · exact mem_map.mpr ⟨.inl (i,j),mem_univ _,rfl⟩
      · exact mem_map.mpr ⟨.inr i,mem_univ _,rfl⟩
    calc
      _ = ∑ s∈cut S f g, F s := by
        symm
        calc
          _ = ∑ _s ∈ cut S f g, (1:ℕ) := sum_congr rfl (fun s h => by simp [F,(mem_filter.mp h).1,(mem_filter.mp h).2])
          _ = _ := by simp
      _ = _ := by
        apply sum_subset sub
        intro s _ out
        by_cases hs : s∈S <;> by_cases hg : label (f s)=g <;> simp_all [cut,F]
  rw [eq,sum_map,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

def rowCount (S : Finset (Slot (q*q))) (i : Fin q) : ℕ := ∑ j, if forward i j∈S then 1 else 0
def colCount (S : Finset (Slot (q*q))) (j : Fin q) : ℕ := ∑ i, if forward i j∈S then 1 else 0
def returnCount (S : Finset (Slot (q*q))) (i : Fin q) : ℕ := if backward i∈S then 1 else 0

theorem degrees (S : Finset (Slot (q*q))) (enabled : Enabled S) : ExactOneOrientedGroupProduct.Balanced S ↔
    ∀ i, rowCount S i=returnCount S i ∧ colCount S i=returnCount S i := by
  rw [balanced_cuts]
  simp_rw [count S enabled]
  simp only [(group_forward ..).1,(group_forward ..).2,(group_backward ..).1,(group_backward ..).2]
  constructor
  · intro h i
    constructor
    · simpa [rowCount,returnCount,Finset.sum_ite_irrel] using h (some (0,i))
    · simpa [colCount,returnCount,Finset.sum_ite_irrel,eq_comm] using (h (some (1,i))).symm
  · intro h g
    rcases g with _|⟨a,i⟩
    · simp
    · fin_cases a
      · simpa [rowCount,returnCount,Finset.sum_ite_irrel] using (h i).1
      · simpa [colCount,returnCount,Finset.sum_ite_irrel,eq_comm] using (h i).2.symm
      · simp

abbrev Returned (S : Finset (Slot (q*q))) := {i : Fin q // backward i∈S}

def GraphOf (S : Finset (Slot (q*q))) (p : Perm (Returned S)) : Prop :=
  ∀ i j, forward i j∈S ↔ ∃ a : Returned S, a.val=i ∧ (p a).val=j

private theorem count_one (P : Fin q → Prop) [DecidablePred P] (b : Prop) [Decidable b] :
    (∑ j, if P j then (1:ℕ) else 0) = (if b then 1 else 0) ↔
      (∀ j, P j → b) ∧ (b → ∃! j, P j) := by
  rw [Finset.sum_boole]
  by_cases h : b
  · simp [h,card_eq_one_iff_existsUnique]
  · simp [h,Finset.filter_eq_empty_iff]

theorem permutation_of_balance (S : Finset (Slot (q*q))) (enabled : Enabled S)
    (balanced : ExactOneOrientedGroupProduct.Balanced S) : ∃! p : Perm (Returned S), GraphOf S p := by
  classical
  have conditions := (degrees S enabled).mp balanced
  have row (i) := (count_one (fun j => forward i j∈S) (backward i∈S)).mp (conditions i).1
  have col (j) := (count_one (fun i => forward i j∈S) (backward j∈S)).mp (conditions j).2
  let out (a : Returned S) := ((row a.val).2 a.property).exists.choose
  have edge (a : Returned S) : forward a.val (out a)∈S := ((row a.val).2 a.property).exists.choose_spec
  have unique (a : Returned S) (j : Fin q) (h : forward a.val j∈S) : j=out a :=
    ((row a.val).2 a.property).unique h (edge a)
  let nextIndex (a : Returned S) : Returned S := ⟨out a,(col (out a)).1 a.val (edge a)⟩
  have bij : Function.Bijective nextIndex := by
    constructor
    · intro a b eq
      have e : out a=out b := congrArg Subtype.val eq
      exact Subtype.ext (((col (out b)).2 (nextIndex b).property).unique (e ▸ edge a) (edge b))
    · intro b
      obtain ⟨i,hi⟩ := ((col b.val).2 b.property).exists
      let a : Returned S := ⟨i,(row i).1 b.val hi⟩
      exact ⟨a,Subtype.ext (unique a b.val hi).symm⟩
  let p := Equiv.ofBijective nextIndex bij
  have graph : GraphOf S p := by
    intro i j
    constructor
    · intro h
      let a : Returned S := ⟨i,(row i).1 j h⟩
      exact ⟨a,rfl,(unique a j h).symm⟩
    · rintro ⟨a,rfl,rfl⟩
      exact edge a
  refine ⟨p,graph,?_⟩
  intro p' graph'
  exact Equiv.ext (fun a => Subtype.ext (unique a (p' a).val ((graph' _ _).mpr ⟨a,rfl,rfl⟩)))

theorem balance_of_permutation (S : Finset (Slot (q*q))) (enabled : Enabled S)
    (p : Perm (Returned S)) (graph : GraphOf S p) : ExactOneOrientedGroupProduct.Balanced S := by
  apply (degrees S enabled).mpr
  intro i
  constructor
  · apply (count_one (fun j => forward i j∈S) (backward i∈S)).mpr
    constructor
    · intro j h
      obtain ⟨a,rfl,_⟩ := (graph _ _).mp h
      exact a.property
    · intro h
      let a : Returned S := ⟨i,h⟩
      refine ⟨(p a).val,(graph _ _).mpr ⟨a,rfl,rfl⟩,?_⟩
      intro j hj
      obtain ⟨b,eq,rfl⟩ := (graph _ _).mp hj
      exact congrArg (fun c : Returned S => (p c).val) (Subtype.ext eq : b=a)
  · apply (count_one (fun j => forward j i∈S) (backward i∈S)).mpr
    constructor
    · intro j h
      obtain ⟨a,_,rfl⟩ := (graph _ _).mp h
      exact (p a).property
    · intro h
      let b : Returned S := ⟨i,h⟩
      refine ⟨(p.symm b).val,(graph _ _).mpr ⟨p.symm b,rfl,congrArg Subtype.val (p.apply_symm_apply b)⟩,?_⟩
      intro j hj
      obtain ⟨a,rfl,eq⟩ := (graph _ _).mp hj
      exact congrArg Subtype.val (p.eq_symm_apply.mpr (Subtype.ext eq : p a=b))

theorem balanced_iff_permutation (S : Finset (Slot (q*q))) (enabled : Enabled S) :
    ExactOneOrientedGroupProduct.Balanced S ↔ ∃! p : Perm (Returned S), GraphOf S p :=
  ⟨permutation_of_balance S enabled,fun ⟨p,h,_⟩ => balance_of_permutation S enabled p h⟩


theorem untouched (S : Finset (Slot (q*q))) (enabled : Enabled S)
    (balanced : ExactOneOrientedGroupProduct.Balanced S) (i : Fin q) (absent : backward i∉S) :
    ∀ s∈S, group (triples q) (parent s).1≠some (0,i) ∧ group (triples q) (target s).1≠some (0,i) := by
  obtain ⟨p,graph,_⟩ := permutation_of_balance S enabled balanced
  intro s hs
  rcases classify s (enabled s hs) with ⟨u,v,rfl⟩|⟨u,rfl⟩
  · obtain ⟨a,rfl,rfl⟩ := (graph u v).mp hs
    have ne : a.val≠i := fun eq => absent (eq ▸ a.property)
    change label _≠_ ∧ label _≠_
    rw [(group_forward ..).1,(group_forward ..).2]
    simp [ne]
  · have ne : u≠i := fun eq => absent (eq ▸ hs)
    change label _≠_ ∧ label _≠_
    rw [(group_backward ..).1,(group_backward ..).2]
    simp [ne]

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorBalance

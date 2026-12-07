/- GID: D5/S3/Geometry/AngularReadouts/IntervalRecordCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalRecordCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform-length concatenation preserves cardinality products and the six- and seven-frame suffixes have the required multiplicities. -/
import D5.S3.Geometry.AngularReadouts.IntervalTape

namespace D5.S3.Geometry.AngularReadouts.IntervalRecordCount
open IntervalTape IntervalRayColoring RetainedRayFrames
set_option autoImplicit false

def join (a b : Finset (List Bool)) :=
  (a ×ˢ b).image (fun p => p.1++p.2)

theorem mem_join {a b : Finset (List Bool)} {xs : List Bool} :
    xs ∈ join a b ↔ ∃ u ∈ a, ∃ v ∈ b, u++v=xs := by
  simp [join,Prod.exists,and_assoc]

theorem join_card (a b : Finset (List Bool)) (n : ℕ) (ha : ∀ x ∈ a, x.length=n) :
    (join a b).card = a.card*b.card := by
  rw [join, Finset.card_image_of_injOn, Finset.card_product]
  intro x hx y hy eq
  obtain ⟨x,s⟩ := x
  obtain ⟨y,t⟩ := y
  have lx := ha x (Finset.mem_product.mp hx).1
  have ly := ha y (Finset.mem_product.mp hy).1
  change x++s=y++t at eq
  have l : x=y := by
    simpa [List.take_append,lx,ly] using congrArg (List.take n) eq
  subst y
  simpa using eq

def choices (d : Fin 3) : Finset (List Bool) :=
  ((Finset.univ : Finset Six).filter (fun x => decide (bridgeOK x d))).image List.ofFn

theorem choices_card (d : Fin 3) : (choices d).card = 2 := by
  rw [choices,Finset.card_image_of_injective _ List.ofFn_injective,bridge_count]

theorem mem_choices {xs : List Bool} {d : Fin 3} :
    xs ∈ choices d ↔ ∃ x : Six, bridgeOK x d ∧ xs=List.ofFn x := by
  simp [choices,eq_comm]

theorem represent {ys : List Bool} {n : ℕ} (h : ys.length=n) :
    ∃ x : Fin n → Bool, ys=List.ofFn x := by
  subst n
  exact ⟨ys.get, by simp⟩

def single (u v banned : Fin 3) : Finset (List Bool) :=
  ((Finset.univ : Finset Bool).filter (fun b => u+bit b=v+(2-banned))).image (fun b => [b])

theorem single_card (u v banned : Fin 3) :
    (single u v banned).card = if v-u=banned then 0 else 1 := by
  rw [single,Finset.card_image_of_injective,adjacent_count]
  intro x y h
  simpa using h

theorem mem_single {xs : List Bool} {u v banned : Fin 3} :
    xs ∈ single u v banned ↔ ∃ b : Bool, u+bit b=v+(2-banned) ∧ xs=[b] := by
  simp only [single,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr (fun b => and_congr_right (fun _ => eq_comm))

/-- Enumerate all accepted fixed-length Boolean records. -/
noncomputable def records (n : ℕ) (ws : List Window) : Finset (List Bool) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).filter (passes ws)

theorem mem_records (n : ℕ) (ws : List Window) (xs : List Bool) :
    xs ∈ records n ws ↔ xs.length=n ∧ passes ws xs := by
  classical
  simp only [records,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,rfl⟩
    simp
  · intro h
    obtain ⟨v,hv⟩ := represent h
    exact ⟨v,hv.symm⟩

end D5.S3.Geometry.AngularReadouts.IntervalRecordCount

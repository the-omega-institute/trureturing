/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFaceLocalTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFaceLocalTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vertex-address weights on the actual five tetrahedra contract through the three common face vertices. Row-local reads, including fixed linear combinations of queries, obey a binomial lower bound on total cut width. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabInterface
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentCutExpansion

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceLocalTransfer
set_option autoImplicit false

open KleinOctantSATTranslatingSlab KleinOctantSATSlabInterface KleinOctantSATPermanentRowCut
open TwoSquareTransfer Finset Matrix

abbrev Face := Fin 3 → Address
abbrev Private := Fin 2 → Address
abbrev Local (R : Type*) := Fin 5 → (Fin 4 → Address) → R

def glue (a b : Face) (t : Private) : Fin 8 → Address := ![a 0,b 0,a 1,a 2,t 0,t 1,b 1,b 2]

theorem restrictions (a b : Face) (t : Private) :
    (glue a b t ∘ entering)=a ∧ (glue a b t ∘ outgoing)=b := by
  constructor <;> funext i <;> fin_cases i <;> rfl

def assignments : ((Face × Face) × Private) ≃ (Fin 8 → Address) where
  toFun p := glue p.1.1 p.1.2 p.2
  invFun v := ((v ∘ entering,v ∘ outgoing),![v 4,v 5])
  left_inv := by
    rintro ⟨⟨a,b⟩,t⟩
    simp only [(restrictions a b t).1,(restrictions a b t).2]
    congr 1
    funext i; fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl

variable {R : Type*} [CommSemiring R]
def transfer (F : Local R) : Matrix Face Face R := Matrix.of fun a b =>
  ∑ t : Private, ∏ c, F c (glue a b t ∘ cell c)

/-- Direct recursion sums the three new interface addresses and the two private
addresses. The incoming three values are fixed throughout that layer. -/
def direct : List (Local R) → (Face → R) → Face → R
  | [],ending => ending
  | F::layers,ending => fun a =>
    ∑ b : Face, ∑ t : Private, (∏ c,F c (glue a b t ∘ cell c))*direct layers ending b

def product (layers : List (Local R)) := (layers.map transfer).prod

theorem direct_eq (layers : List (Local R)) (ending : Face → R) :
    direct layers ending = product layers *ᵥ ending := by
  induction layers with
  | nil => simp [direct,product]
  | cons F rest ih =>
    change direct (F::rest) ending=(transfer F*product rest)*ᵥ ending
    rw [←Matrix.mulVec_mulVec,←ih]
    funext a
    simp only [direct,Matrix.mulVec,dotProduct,transfer,Matrix.of_apply,Finset.sum_mul]

def value (layers : List (Local R)) (start ending : Face → R) := start ⬝ᵥ direct layers ending

theorem split (left right : List (Local R)) (start ending : Face → R) :
    value (left++right) start ending =
      ∑ s : Face,(start ᵥ* product left) s*(direct right ending) s := by
  have append : product (left++right)=product left*product right := by simp [product]
  rw [value,direct_eq,append,←Matrix.mulVec_mulVec,←direct_eq right ending,Matrix.dotProduct_mulVec]
  rfl

variable {k m : ℕ}

theorem cut_budget (left : Top k m → List (Local ℚ)) (right : Bottom k m → List (Local ℚ))
    (start : Top k m → Face → ℚ) (ending : Bottom k m → Face → ℚ)
    (exactValue : ∀ A B, (stack A B).permanent=value (left A++right B) (start A) (ending B)) :
    (k+m).choose k≤64^3 := by
  have h := states_needed (fun A => start A ᵥ* product (left A)) (fun B => direct (right B) (ending B))
    (fun A B => (exactValue A B).trans (split ..))
  simpa [Face,Address] using h

/-- Each query may use distinct left/right computations. Query weights can be
absorbed into either half as long as the separated-input hypothesis holds. -/
theorem batch_budget {T J : Type*} [Fintype T] [Fintype J]
    (L : T → Top k m → J → ℚ) (R' : T → Bottom k m → J → ℚ)
    (exactValue : ∀ A B, (stack A B).permanent=∑ t, ∑ j,L t A j*R' t B j) :
    (k+m).choose k≤Fintype.card T*Fintype.card J := by
  have h := states_needed (fun A (p : T×J) => L p.1 A p.2) (fun B (p : T×J) => R' p.1 B p.2)
    (fun A B => (exactValue A B).trans (Fintype.sum_prod_type (fun p : T×J => L p.1 A p.2*R' p.1 B p.2)).symm)
  simpa only [Fintype.card_prod] using h

theorem order_twenty_one : 64^3 < (10+11).choose 10 := by decide +kernel


end D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceLocalTransfer

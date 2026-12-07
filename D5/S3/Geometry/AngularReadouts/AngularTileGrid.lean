/- GID: D5/S3/Geometry/AngularReadouts/AngularTileGrid
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AngularTileGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unrestricted sum of the angular readout-table network on a square grid equals the rational matrix permanent. -/
import D5.S3.Geometry.AngularReadouts.PermutationTiles
import D5.S3.Geometry.AngularReadouts.AngularDataLeaf
import Mathlib.Algebra.MvPolynomial.Funext

namespace D5.S3.Geometry.AngularReadouts.AngularTileGrid
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.AngularTileStar
open D5.S3.Geometry.AngularReadouts.AngularDataLeaf
open D5.S3.Geometry.AngularReadouts.PermutationTiles
open Finset
open scoped Classical
set_option autoImplicit false
variable {n : ℕ}

abbrev Wire (n : ℕ) :=
  (Fin n × Fin n) ⊕ ((Fin n × Fin (n+1)) ⊕ (Fin n × Fin (n+1)))

private def grid : (Wire n → Bool) ≃ Grid n where
  toFun b := ⟨fun i j => b (.inl (i,j)),fun i j => b (.inr (.inl (i,j))),
    fun j i => b (.inr (.inr (j,i)))⟩
  invFun g
    | .inl (i,j) => g.mark i j
    | .inr (.inl (i,j)) => g.hor i j
    | .inr (.inr (j,i)) => g.ver j i
  left_inv b := by funext w; rcases w with ⟨i,j⟩ | (⟨i,j⟩ | ⟨j,i⟩) <;> rfl
  right_inv g := by cases g; rfl

def pins (g : Grid n) : Prop :=
  (∀ i, g.hor i 0 = false ∧ g.hor i (Fin.last n) = true) ∧
  ∀ j, g.ver j 0 = false ∧ g.ver j (Fin.last n) = true

private def admissible (g : Grid n) (i j : Fin n) : Prop :=
  Conserves (g.hor i j.castSucc) (g.ver j i.castSucc)
    (g.hor i j.succ) (g.ver j i.succ) (g.mark i j)

private theorem valid_iff (g : Grid n) :
    Valid g ↔ pins g ∧ ∀ j i, admissible g i j := by
  constructor
  · rintro ⟨h,v⟩
    exact ⟨⟨fun i => ⟨(h i).start,(h i).finish⟩,fun j => ⟨(v j).start,(v j).finish⟩⟩,
      fun j i => ⟨(h i).step j,(v j).step i⟩⟩
  · rintro ⟨⟨h,v⟩,cell⟩
    exact ⟨fun i => ⟨(h i).1,(h i).2,fun j => (cell j i).1⟩,
      fun j => ⟨(v j).1,(v j).2,fun i => (cell j i).2⟩⟩

def incident (a : Wire n → Address) (i j : Fin n) : Fin 5 → Address :=
  ![a (.inr (.inl (i,j.castSucc))),a (.inr (.inr (j,i.castSucc))),
    a (.inr (.inl (i,j.succ))),a (.inr (.inr (j,i.succ))),a (.inl (i,j))]

private def decoded (a : Wire n → Address) := grid (fun v => bit (angle (a v)))

private def marked (X : Matrix (Fin n) (Fin n) ℚ) (g : Grid n) : ℚ :=
  ∏ j, ∏ i, if g.mark i j then X i j else 1

private abbrev Boundary (n : ℕ) := Fin n × Bool × Bool

private def endpoint (q : Boundary n) : Wire n :=
  let t := if q.2.2 then Fin.last n else 0
  if q.2.1 then .inr (.inr (q.1,t)) else .inr (.inl (q.1,t))

private noncomputable def boundaryWeight (a : Wire n → Address) : ℚ :=
  ∏ q : Boundary n, unary (fun z => if bit z = q.2.2 then 1 else 0) (a (endpoint q))

private theorem boundary_eq (a : Wire n → Address) :
    boundaryWeight a = if pins (decoded a) then 1 else 0 := by
  have all : (∀ q : Boundary n, bit (angle (a (endpoint q))) = q.2.2) ↔ pins (decoded a) := by
    constructor
    · intro h
      exact ⟨fun i => ⟨h (i,false,false),h (i,false,true)⟩,
        fun j => ⟨h (j,true,false),h (j,true,true)⟩⟩
    · rintro ⟨hor,ver⟩ ⟨k,d,b⟩
      cases d <;> cases b
      · exact (hor k).1
      · exact (hor k).2
      · exact (ver k).1
      · exact (ver k).2
  simp only [boundaryWeight,unary_eq,Fintype.prod_boole,all]

private noncomputable def dataWeight (a : Wire n → Address) (X : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∏ j, ∏ i, data (a (.inl (i,j))) (X i j)

private theorem dataWeight_eq (a : Wire n → Address) (X : Matrix (Fin n) (Fin n) ℚ) :
    dataWeight a X = marked X (decoded a) := by
  simp only [dataWeight,data_eq]
  rfl

/-- All wire and private sites vary independently over 64 addresses. Only the
free data edge at cell (i,j) contains X i j. All readout tables are fixed. -/
noncomputable def network (X : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ a : Wire n → Address, (∏ w, unary wireWeight (a w)) *
    (boundaryWeight a * ((∏ j, ∏ i, star (incident a i j)) * dataWeight a X))

private theorem contract (a : Wire n → Address) (X : Matrix (Fin n) (Fin n) ℚ) :
    (∏ j, ∏ i, star (incident a i j)) * marked X (decoded a) =
      if (∀ j i, admissible (decoded a) i j) then marked X (decoded a) else 0 := by
  classical
  have single (i j : Fin n) : star (incident a i j) =
      if admissible (decoded a) i j then 1 else 0 := by
    rw [star_eq]
    exact if_congr Iff.rfl rfl rfl
  simp only [single,Fintype.prod_boole]
  by_cases all : ∀ j i, admissible (decoded a) i j
  · simp [all]
  · obtain ⟨j, bad⟩ := not_forall.mp all
    simp only [all,ite_false]
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (mem_univ j)
    simp [bad]

theorem network_eq_permanent (X : Matrix (Fin n) (Fin n) ℚ) :
    network X = X.permanent := by
  classical
  let W (b : Wire n → Bool) : ℚ := if Valid (grid b) then marked X (grid b) else 0
  have atW (a : Wire n → Address) :
      (if pins (decoded a) then (∏ j, ∏ i, star (incident a i j)) * marked X (decoded a) else 0) =
        W (fun v => bit (angle (a v))) := by
    rw [contract]
    change _ = if Valid (decoded a) then marked X (decoded a) else 0
    rw [valid_iff]
    by_cases h : pins (decoded a) <;> simp [h]
  have wire (i : Address) : unary wireWeight i = wireMass i := unary_eq _ _
  simp only [network,wire,boundary_eq,dataWeight_eq,ite_mul,one_mul,zero_mul,atW,sum_wires]
  rw [← partition_eq_permanent]
  let P (b : Wire n → Bool) := Valid (grid b)
  have sub : ∑ b, W b = ∑ b : Subtype P, marked X (grid b.val) := by
    unfold W
    rw [← Finset.sum_filter, Finset.sum_subtype]
    simp
  rw [sub]
  let e : Subtype P ≃ Tiling n := grid.subtypeEquiv (fun _ => Iff.rfl)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The signed rational readout network, evaluated on a Boolean matrix,
has exactly the nonnegative integer weight from the matching construction. -/
theorem network_boolean (E : Fin n → Fin n → Bool) :
    network (Matrix.of fun i j => ((E i j).toNat : ℚ)) =
      (partition (Matrix.of fun i j => (E i j).toNat) : ℕ) := by
  rw [network_eq_permanent,partition_eq_permanent]
  simp [Matrix.permanent]

theorem network_boolean_zero_iff (E : Fin n → Fin n → Bool) :
    network (Matrix.of fun i j => ((E i j).toNat : ℚ)) = 0 ↔
      ∃ s : Finset (Fin n), (s.biUnion (fun j => univ.filter (fun i => E i j))).card < s.card := by
  rw [network_boolean,Nat.cast_eq_zero]
  exact partition_boolean_zero_iff E

/-- The polynomial has one indeterminate at the free data edge of each cell. -/
noncomputable def polynomial (n : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ a : Wire n → Address, MvPolynomial.C (∏ w, unary wireWeight (a w)) *
    (MvPolynomial.C (boundaryWeight a) * (MvPolynomial.C (∏ j, ∏ i, star (incident a i j)) *
      ∏ j, ∏ i, dataPolynomial (a (.inl (i,j))) (MvPolynomial.X (i,j))))

theorem polynomial_eq_permanent (n : ℕ) :
    polynomial n = (Matrix.of (fun i j : Fin n =>
      (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) ℚ))).permanent := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k : ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro θ
  have result := network_eq_permanent (Matrix.of (fun i j : Fin n => θ (i,j)))
  simpa only [polynomial,network,dataWeight,Matrix.permanent,Matrix.of_apply,
    map_prod,map_sum,map_mul,MvPolynomial.eval_C,eval_dataPolynomial,MvPolynomial.eval_X] using result

end D5.S3.Geometry.AngularReadouts.AngularTileGrid

/- GID: D5/S3/Geometry/AngularReadouts/PermanentRootAssembly
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PermanentRootAssembly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assembling rational sample components on one signed row preserves their linear combination up to a positive factor and gives a concrete angular partition. -/
import D5.S3.Geometry.AngularReadouts.PermanentSuffixChain
import D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation

namespace D5.S3.Geometry.AngularReadouts.PermanentRootAssembly
open PermanentSuffixChain MatchingBlockComposition MarkedPermanentComparison Finset
set_option autoImplicit false

structure Piece where
  graph : Block
  coeff : ℚ
  value : ℚ
  nonnegative : graph.Nonnegative
  positive : 0 < graph.closed
  ratio : graph.exposed = value * graph.closed

private theorem exchange_closed (G : Block) : G.exchange.closed = G.exposed :=
  wrap_closed G.mat G.row G.col

private theorem exchange_exposed (G : Block) : G.exchange.exposed = G.closed :=
  wrap_exposed G.mat G.row G.col

def pivotPiece {n : ℕ} (A : Sq (n+1)) (coeff : ℚ) (hn : ∀ i j, 0 ≤ A i j)
    (hd : ∀ i, 0 < A i i) : Piece where
  graph := (suffix n A).exchange
  coeff := coeff
  value := A.permanent
  nonnegative := (suffix n A).exchange_nonnegative (suffix_nonnegative n A hn)
  positive := by
    rw [exchange_closed]
    exact suffix_exposed_pos n A hn hd
  ratio := by
    rw [exchange_exposed,exchange_closed]
    exact suffix_ratio n A

def scalar (q : ℚ) : Block where
  V := Fin 1
  mat := Matrix.of fun _ _ => q
  row := 0
  col := 0

theorem scalar_closed (q : ℚ) : (scalar q).closed = q :=
  Matrix.permanent_unique (Matrix.of (fun (_ _ : Fin 1) => q))

theorem scalar_exposed (q : ℚ) : (scalar q).exposed = 1 := by
  change ((Matrix.of fun (_ _ : Fin 1) => q).updateRow 0 (single 0)).permanent = 1
  rw [Matrix.permanent_unique]
  rfl

def bind (G : Block) (t : Piece) : Block where
  V := G.V ⊕ t.graph.V
  mat := attach G.mat t.graph.mat G.row G.col t.graph.row t.graph.col t.coeff
  row := Sum.inl G.row
  col := Sum.inl G.col

def root : List Piece → Block
  | [] => scalar 0
  | t :: ts => bind (root ts) t

def total (ts : List Piece) : ℚ := (ts.map fun t => t.coeff*t.value).sum

theorem root_exposed (ts : List Piece) :
    (root ts).exposed = (ts.map fun t => t.graph.closed).prod := by
  induction ts with
  | nil => exact scalar_exposed _
  | cons t ts ih =>
    calc
      _ = (root ts).exposed * t.graph.closed := attach_exposed _ _ _ _ _ _ _
      _ = _ := by simp [ih,mul_comm]

theorem root_positive (ts : List Piece) : 0 < (root ts).exposed := by
  rw [root_exposed]
  exact List.prod_pos (fun x h => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact t.positive)

theorem root_value (ts : List Piece) : (root ts).closed = (root ts).exposed * total ts := by
  induction ts with
  | nil => simp [root,scalar_closed,total]
  | cons t ts ih =>
    have closed : (root (t::ts)).closed = (root ts).closed * t.graph.closed +
        t.coeff * ((root ts).exposed * t.graph.exposed) := attach_closed _ _ _ _ _ _ _
    have exposed : (root (t::ts)).exposed = (root ts).exposed * t.graph.closed := attach_exposed _ _ _ _ _ _ _
    rw [closed,exposed,ih,t.ratio]
    simp only [total,List.map_cons,List.sum_cons]
    ring

theorem root_dimension (ts : List Piece) :
    Fintype.card (root ts).V = 1 + (ts.map fun t => Fintype.card t.graph.V).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Fintype.card ((root ts).V ⊕ t.graph.V) = _
    rw [Fintype.card_sum,ih]
    simp [Nat.add_left_comm,Nat.add_comm]

theorem root_sign (ts : List Piece) :
    ∀ i j, i ≠ (root ts).row → 0 ≤ (root ts).mat i j := by
  induction ts with
  | nil => intro i j _; exact le_rfl
  | cons t ts ih =>
    rintro (i|i) (j|j) h
    · exact ih i j (fun e => h (congrArg Sum.inl e))
    · have ne : i ≠ (root ts).row := fun e => h (congrArg Sum.inl e)
      change 0 ≤ edge (root ts).row t.graph.col t.coeff i j
      simp [edge,ne]
    · change 0 ≤ edge _ _ 1 _ _
      simp only [edge, Matrix.of_apply]
      split_ifs <;> norm_num
    · exact t.nonnegative _ _

/-- Index the constructed output grid by Fin. Reading the data matrix as an
angular partition preserves its positive common factor. -/
noncomputable def data (ts : List Piece) : Sq (Fintype.card (root ts).V) :=
  (root ts).mat.submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

theorem angular_total (ts : List Piece) :
    GridPortPartition.partition (fun c : GridIncidence.Cell _ => data ts c.1 c.2) =
      (root ts).exposed * total ts := by
  rw [GridEdgePermanent.partition_eq_permanent (data ts),data,relabel]
  exact root_value ts

theorem angular_zero (ts : List Piece) :
    GridPortPartition.partition (fun c : GridIncidence.Cell _ => data ts c.1 c.2) = 0 ↔ total ts = 0 := by
  rw [angular_total,mul_eq_zero,or_iff_right (root_positive ts).ne']

end D5.S3.Geometry.AngularReadouts.PermanentRootAssembly

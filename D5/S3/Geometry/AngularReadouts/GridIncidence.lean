/- GID: D5/S3/Geometry/AngularReadouts/GridIncidence
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite indices and an executable edge lookup assemble the permanent grid from elementary angular ports and one free data edge per cell. -/
import D5.S3.Geometry.AngularReadouts.AngularTileGrid
import D5.S3.Geometry.AngularReadouts.PortIncidence

namespace D5.S3.Geometry.AngularReadouts.GridIncidence
open D5.S3.Geometry.AngularReadouts
open AngularTileGrid AngularTileStar ReadoutTable EvenAngularWords PortIncidence
set_option autoImplicit false
set_option maxRecDepth 16384
variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n
/-- Wire, boundary, tile unary, tile-to-wire, and data reader tables. -/
abbrev TableId (n : ℕ) := Wire n ⊕ Boundary n ⊕ Cell n ⊕ (Cell n × Fin 5) ⊕ Cell n

inductive MacroSite (n : ℕ)
  | wire (w : Wire n)
  | tile (c : Cell n)
  | reader (c : Cell n)
  | free (t : TableId n)

private def tableEnds : (t : TableId n) → MacroSite n × MacroSite n
  | .inl w => (.wire w,.free (.inl w))
  | .inr (.inl q) => (.wire (endpoint q),.free (.inr (.inl q)))
  | .inr (.inr (.inl c)) => (.tile c,.free (.inr (.inr (.inl c))))
  | .inr (.inr (.inr (.inl (c,k)))) => (.tile c,.wire (incident id c.1 c.2 k))
  | .inr (.inr (.inr (.inr c))) => (.wire (.inl c),.reader c)

private def entry : TableId n → ℚ → ℚ → ℚ
  | .inl _, a, _ => wireWeight a / 64
  | .inr (.inl q), a, _ => (if bit a = q.2.2 then 1 else 0) / 64
  | .inr (.inr (.inl _)), a, _ => tileWeight a / 64
  | .inr (.inr (.inr (.inl (_,k)))), a, b => if signals (state a) k = bit b then 1 else 0
  | .inr (.inr (.inr (.inr _))), a, b => AngularDataLeaf.coeff a b

abbrev Selector (n : ℕ) := TableId n × ↥values × ↥values
/-- Two sets of 14 gate factors, 13 control roots and one final affine control. -/
abbrev Factor (s : Selector n) :=
  ↥(values.erase s.2.1.val) ⊕ ↥(values.erase s.2.2.val) ⊕ Option ↥others
abbrev PortId (n : ℕ) := (s : Selector n) × Factor s
abbrev Site (n : ℕ) := MacroSite n ⊕ Selector n ⊕ PortId n

private def controlMatrix (s : Selector n) : Option ↥others → Mat
  | some root => !![-root.val/64,0;1/64,0]
  | none =>
    let f := affineControl (entry s.1 s.2.1.val s.2.2.val)
    !![f 0/64,0;(f 1-f 0)/64,0]

def port : PortId n → Port (Site n)
  | ⟨s,.inl root⟩ => ⟨coefficients (factor s.2.1.val root.val),
      .inl (tableEnds s.1).1,.inr (.inl s),by simp⟩
  | ⟨s,.inr (.inl root)⟩ => ⟨coefficients (factor s.2.2.val root.val),
      .inl (tableEnds s.1).2,.inr (.inl s),by simp⟩
  | ⟨s,.inr (.inr root)⟩ => ⟨controlMatrix s root,
      .inr (.inl s),.inr (.inr ⟨s,.inr (.inr root)⟩),by simp⟩

abbrev EdgeId (n : ℕ) := Edge (@port n) (Cell n)
def incidence := @ends (PortId n) (Site n) (Cell n) port (fun c => .inl (.reader c))
def label := @parameter (PortId n) (Site n) (Cell n) port

theorem simple (n : ℕ) : Function.Injective (@incidence n) :=
  ends_injective _ _

theorem data_edge (c : Cell n) (e : EdgeId n) :
    label e = .inr c ↔ e = .inr c := variable_iff _ _ _

theorem data_leaf (c : Cell n) (e : EdgeId n) :
    (incidence e).1 = .inr c ↔ e = .inr c := by
  rcases e with ⟨p,k⟩|d <;> simp [incidence,ends]

theorem table_count (n : ℕ) : Fintype.card (TableId n) = 10*n^2 + 6*n := by
  simp [TableId,Wire,Boundary,Cell,Fintype.card_sum,Fintype.card_prod]
  ring

private theorem factor_count (s : Selector n) : Fintype.card (Factor s) = 42 := by
  have a := Finset.card_erase_of_mem s.2.1.property
  have b := Finset.card_erase_of_mem s.2.2.property
  have cr : c ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ 63)
  have rr : r ∈ values.erase c := Finset.mem_erase.mpr
    ⟨Ne.symm native_counts.1,Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  unfold Factor
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option]
  simp only [Fintype.card_coe]
  have o : others.card = 13 := by
    change ((values.erase c).erase r).card = 13
    rw [Finset.card_erase_of_mem rr,Finset.card_erase_of_mem cr,native_counts.2.1]
  rw [a,b,o,native_counts.2.1]

theorem port_count (n : ℕ) : Fintype.card (PortId n) = 9450*(10*n^2+6*n) := by
  unfold PortId
  rw [Fintype.card_sigma]
  simp only [factor_count,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  change Fintype.card (TableId n × ↥values × ↥values) * 42 = _
  rw [Fintype.card_prod,Fintype.card_prod,table_count,Fintype.card_coe,native_counts.2.1]
  ring

theorem edge_bound (n : ℕ) : Fintype.card (EdgeId n) ≤ 850500*(10*n^2+6*n)+n^2 := by
  have per (p : PortId n) :
      Fintype.card (LatticePortExport.Slot (RawBilinearPort.parameters (port p).matrix).1.length) ≤ 90 := by
    simp only [LatticePortExport.Slot,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add_right (RawBilinearPort.parameters_spec _).2.1 14
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => per p)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,port_count] at h
  simp only [EdgeId,Edge,FixedEdge,Fintype.card_sum,Fintype.card_sigma,Cell,
    Fintype.card_prod,Fintype.card_fin]
  simp only [LatticePortExport.Slot,Fintype.card_fin,Fintype.card_sum] at h
  nlinarith

/-- One cell has representatives of every table type, including both boundary bits.
Keeping the readout pair and the root therefore preserves the compiled matrix. -/
private def tableAtOne : TableId n → TableId 1
  | .inl _ => .inl (.inl (0,0))
  | .inr (.inl q) => .inr (.inl (0,q.2))
  | .inr (.inr (.inl _)) => .inr (.inr (.inl (0,0)))
  | .inr (.inr (.inr (.inl (_,k)))) => .inr (.inr (.inr (.inl ((0,0),k))))
  | .inr (.inr (.inr (.inr _))) => .inr (.inr (.inr (.inr (0,0))))

private theorem entry_at_one (t : TableId n) : entry (tableAtOne t) = entry t := by
  rcases t with w | (q | (c | (⟨c,k⟩ | c))) <;> rfl

private def selectorAtOne (s : Selector n) : Selector 1 := (tableAtOne s.1,s.2)
private def portAtOne : PortId n → PortId 1
  | ⟨s,k⟩ => ⟨selectorAtOne s,k⟩

theorem matrix_at_one (p : PortId n) : (port (portAtOne p)).matrix = (port p).matrix := by
  rcases p with ⟨s,a | (b | root)⟩
  · rfl
  · rfl
  · cases root
    · simp [portAtOne,selectorAtOne,port,controlMatrix,entry_at_one]
    · rfl

/-- Every rational coefficient, including the tail normalization, already occurs
at order one. This finite alphabet is independent of the matrix size. -/
theorem constants_at_one (e : EdgeId n) (q : ℚ) (h : label e = .inl q) :
    ∃ e₁ : EdgeId 1, label e₁ = .inl q := by
  rcases e with ⟨p,k⟩|d
  · let coeff := fun (m : Mat) (k : LatticePortExport.Slot (RawBilinearPort.parameters m).1.length) =>
      LatticePortExport.atSlot (RawBilinearPort.parameters m).1 (RawBilinearPort.parameters m).2 k
    have transfer (x y : Mat) (eq : x = y) (k : LatticePortExport.Slot (RawBilinearPort.parameters y).1.length) :
        ∃ l : LatticePortExport.Slot (RawBilinearPort.parameters x).1.length, coeff x l = coeff y k := by
      subst x
      exact ⟨k,rfl⟩
    obtain ⟨l,hl⟩ := transfer _ _ (matrix_at_one p) k
    refine ⟨.inl ⟨portAtOne p,l⟩,?_⟩
    change Sum.inl (coeff _ l) = Sum.inl q
    exact congrArg Sum.inl (hl.trans (Sum.inl.inj h))
  · cases h

/-- Binary magnitude length of a reduced rational. Its sign takes at most one extra bit. -/
def coefficientBits (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

theorem uniform_coefficient_bits : ∃ B : ℕ, ∀ (n : ℕ) (e : EdgeId n) (q : ℚ),
    label e = .inl q → coefficientBits q ≤ B := by
  let width (e : EdgeId 1) : ℕ := (label e).elim coefficientBits (fun _ => 0)
  refine ⟨Finset.univ.sup width,?_⟩
  intro n e q h
  obtain ⟨e₁,eq⟩ := constants_at_one e q h
  have le := Finset.le_sup (f := width) (Finset.mem_univ e₁)
  simpa only [width,eq,Sum.elim_inl] using le

/-- Fourteen first-gate roots have distinct private dark neighbors at one selector. -/
private def gateId (s : Selector n) (r : ↥(values.erase s.2.1.val)) : PortId n := ⟨s,.inl r⟩

def gateEdge (s : Selector n) (r : ↥(values.erase s.2.1.val)) : EdgeId n :=
  .inl ⟨gateId s r,.inr 3⟩

theorem gate_neighbors (s : Selector n) (r : ↥(values.erase s.2.1.val)) :
    incidence (gateEdge s r) = (.inl (gateId s r,(2,1)),.inl (.inr (.inl s))) :=
  at_sink _ _ _

theorem neighbor_injective (s : Selector n) :
    Function.Injective (fun r => (incidence (gateEdge s r)).1) := by
  intro a b eq
  simp only [gate_neighbors,Sum.inl.injEq,Prod.mk.injEq,and_true] at eq
  have e := (Sigma.mk.inj_iff.mp eq).2
  exact Sum.inl.inj (eq_of_heq e)

theorem no_four_directions (s : Selector n) :
    ¬ ∃ code : ↥(values.erase s.2.1.val) → Fin 4, Function.Injective code := by
  rintro ⟨f,h⟩
  have le := Fintype.card_le_of_injective f h
  simp only [Fintype.card_coe,Finset.card_erase_of_mem s.2.1.property,native_counts.2.1,
    Fintype.card_fin] at le
  omega

/-- An embedding must be injective on the fourteen neighbors actually used by the graph.
The four allowed positions can depend on the common light endpoint. -/
theorem four_neighbor_obstruction (s : Selector n) {α : Type*}
    (loc : DarkSite (PortId n) (Cell n) → α)
    (h : Function.Injective fun r => loc (incidence (gateEdge s r)).1) (near : Fin 4 → α) :
    ¬ ∀ r, ∃ k, loc (incidence (gateEdge s r)).1 = near k := by
  intro cover
  choose dir hd using cover
  apply no_four_directions s
  exact ⟨dir,fun a b e => h ((hd a).trans ((congrArg near e).trans (hd b).symm))⟩

open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer

/-- Re-read a port from the fixed coefficients of the assembled edge family. -/
def readPort (p : PortId n) (i j : Address) : ℚ :=
  LatticePortExport.readBack (fun k => (label (.inl ⟨p,k⟩)).elim id (fun _ => 0)) i j

theorem readPort_eq (p : PortId n) (i j : Address) :
    readPort p i j = RawBilinearPort.port (port p).matrix i j :=
  (LatticePortExport.readBack_parameters _ i j).trans (RawBilinearPort.port_eq _ i j).symm

noncomputable def readCell (s : Selector n) (i j : Address) : ℚ :=
  ∑ u : Address,
    (∏ r : ↥(values.erase s.2.1.val), readPort ⟨s,.inl r⟩ i u) *
    (∏ r : ↥(values.erase s.2.2.val), readPort ⟨s,.inr (.inl r)⟩ j u) *
    ((∏ r : ↥others, ∑ v : Address, readPort ⟨s,.inr (.inr (some r))⟩ u v) *
      ∑ v : Address, readPort ⟨s,.inr (.inr none)⟩ u v)

theorem readCell_eq (s : Selector n) (i j : Address) :
    readCell s i j = rawCell s.2.1.val s.2.2.val (entry s.1 s.2.1.val s.2.2.val) i j := by
  have g (a : ℚ) (v u : Address) := Finset.prod_coe_sort (values.erase a)
    (fun r => RawBilinearPort.port (coefficients (factor a r)) v u)
  have l (u : Address) := Finset.prod_coe_sort others
    (fun r => ∑ v : Address, RawBilinearPort.port !![-r/64,0;1/64,0] u v)
  simp only [readCell,readPort_eq,port,controlMatrix,g,l]
  rfl

noncomputable def readTable (t : TableId n) (i j : Address) : ℚ :=
  ∏ a : ↥values, ∏ b : ↥values, readCell (t,a,b) i j

theorem readTable_cells (t : TableId n) (i j : Address) :
    readTable t i j = ∏ a ∈ values, ∏ b ∈ values, rawCell a b (entry t a b) i j := by
  let f (a b : ℚ) := rawCell a b (entry t a b) i j
  have row (a : ℚ) := Finset.prod_coe_sort values (f a)
  have rows := Finset.prod_coe_sort values (fun a => ∏ b ∈ values, f a b)
  simp only [readTable,readCell_eq]
  change (∏ a : ↥values, ∏ b : ↥values, f a.val b.val) = _
  simp_rw [row]
  exact rows

theorem readTable_eq (t : TableId n) (i j : Address) :
    readTable t i j = entry t (angle i) (angle j) := by
  rw [readTable_cells,rawTable_eq]

/-- Eliminate in the port and selector order, then sum each remaining tile, data and wire
address. Only the final leaf edge at each cell reads an input entry. -/
noncomputable def readGrid (X : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ a : Wire n → Address,
    (∏ w, ∑ u : Address, readTable (.inl w) (a w) u) *
    ((∏ q : Boundary n, ∑ u : Address, readTable (.inr (.inl q)) (a (endpoint q)) u) *
     ((∏ j : Fin n, ∏ i : Fin n, ∑ t : Address,
        (∑ u : Address, readTable (.inr (.inr (.inl (i,j)))) t u) *
        ∏ k : Fin 5, readTable (.inr (.inr (.inr (.inl ((i,j),k))))) t (incident a i j k)) *
      ∏ j : Fin n, ∏ i : Fin n, ∑ u : Address,
        readTable (.inr (.inr (.inr (.inr (i,j))))) (a (.inl (i,j))) u *
        ∑ v : Address, coupling ((label (.inr (i,j))).elim id (fun c => X c.1 c.2)) u v))

theorem readGrid_eq_network (X : Matrix (Fin n) (Fin n) ℚ) : readGrid X = network X := by
  simp only [readGrid,readTable_cells]
  rfl

theorem readGrid_eq_permanent (X : Matrix (Fin n) (Fin n) ℚ) : readGrid X = X.permanent :=
  (readGrid_eq_network X).trans (network_eq_permanent X)

theorem readGrid_boolean_zero_iff (E : Fin n → Fin n → Bool) :
    readGrid (Matrix.of fun i j => ((E i j).toNat : ℚ)) = 0 ↔
      ∃ s : Finset (Fin n), (s.biUnion (fun j => Finset.univ.filter (fun i => E i j))).card < s.card := by
  rw [readGrid_eq_network]
  exact network_boolean_zero_iff E

end D5.S3.Geometry.AngularReadouts.GridIncidence

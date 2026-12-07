/- GID: D5/S3/Geometry/AngularReadouts/GridPortPartition
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridPortPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid's single conditional sum over all raw port interiors and data leaves contracts to the product on shared sites. -/
import D5.S3.Geometry.AngularReadouts.LatticePortPartition
import D5.S3.Geometry.AngularReadouts.GridIncidence

namespace D5.S3.Geometry.AngularReadouts.GridPortPartition
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridIncidence LatticePortExport RawBilinearPort RawIncidenceGluing
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}
abbrev Part (n : ℕ) := PortId n ⊕ Cell n
private abbrev lengthOf (p : PortId n) := (parameters (GridIncidence.port p).matrix).1.length

def Inner : Part n → Type
  | .inl p => LatticePortSites.Interior (lengthOf p)
  | .inr _ => Unit

def Edges : Part n → Type
  | .inl p => Slot (lengthOf p)
  | .inr _ => Unit

instance (k : Part n) : Fintype (Inner k) := by cases k <;> unfold Inner <;> infer_instance
instance (k : Part n) : DecidableEq (Inner k) := by cases k <;> unfold Inner <;> infer_instance
instance (k : Part n) : Fintype (Edges k) := by cases k <;> unfold Edges <;> infer_instance

def terminal (p : PortId n) (b : Bool) : GridIncidence.Site n :=
  if b then (GridIncidence.port p).second else (GridIncidence.port p).first

def attach (c : Cell n) : GridIncidence.Site n := .inl (.reader c)

def part (X : Cell n → ℚ) : (k : Part n) → Gadget (GridIncidence.Site n) (Inner k) (Edges k)
  | .inl p => {
    left := fun k => ((LatticePortSites.endpoints _ k).1).map (terminal p) id
    right := fun k => ((LatticePortSites.endpoints _ k).2).map (terminal p) id
    parameter := fun k => atSlot (parameters (GridIncidence.port p).matrix).1
      (parameters (GridIncidence.port p).matrix).2 k }
  | .inr c => { left := fun _ => .inr (), right := fun _ => .inl (attach c), parameter := fun _ => X c }

private theorem port_conditional (X : Cell n → ℚ) (p : PortId n) (a : GridIncidence.Site n → Address) :
    conditional (part X (.inl p)) a =
      value (GridIncidence.port p).matrix (a (terminal p false)) (a (terminal p true)) := by
  let A := (GridIncidence.port p).matrix
  rw [← LatticePortPartition.conditional_export A]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro e _
  have read (s : LatticePortSites.Site (lengthOf p)) :
      Sum.elim a h (s.map (terminal p) id) =
        Sum.elim (LatticePortSites.pins (a (terminal p false)) (a (terminal p true))) h s := by
    rcases s with b|v
    · cases b <;> rfl
    · rfl
  exact congrArg₂ (coupling _) (read _) (read _)

private theorem leaf_conditional (X : Cell n → ℚ) (c : Cell n) (a : GridIncidence.Site n → Address) :
    conditional (part X (.inr c)) a = CenterLeafFilter.leaf (a (attach c)) (X c) := by
  change (∑ h : Unit → Address, ∏ _ : Unit, coupling (X c) (h ()) (a (attach c))) = _
  simp only [Fintype.prod_unique]
  unfold CenterLeafFilter.leaf
  refine Fintype.sum_equiv (Equiv.funUnique Unit Address) _ _ (fun h => ?_)
  unfold coupling
  simp only [Equiv.funUnique_apply,D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame.Vertex.dot]
  ac_rfl

/-- Public labels place shared sites and private coordinates on the left, and data leaves
on the right. The original dark-to-light edge orientation can be recovered up to swapping. -/
abbrev VertexName (n : ℕ) := PortIncidence.LightSite (PortId n) (GridIncidence.Site n) ⊕ Cell n

def vertexName : GridIncidence.Site n ⊕ Sigma (@Inner n) → VertexName n
  | .inl s => .inl (.inl s)
  | .inr ⟨.inl p,h⟩ => .inl (.inr (p,LatticePortSites.position _ (.inr h)))
  | .inr ⟨.inr c,_⟩ => .inr c

theorem vertexName_injective (n : ℕ) : Function.Injective (@vertexName n) := by
  rintro (v|⟨p|c,h⟩) (w|⟨q|d,k⟩) eq <;> simp [vertexName] at eq
  · rw [eq]
  · obtain ⟨rfl,eq⟩ := eq
    have ids := LatticePortSites.position_injective _ eq
    obtain rfl := Sum.inr.inj ids
    rfl
  · subst d
    rfl

def edgeId : Sigma (@Edges n) ≃ EdgeId n where
  toFun
    | ⟨.inl p,k⟩ => .inl ⟨p,k⟩
    | ⟨.inr c,_⟩ => .inr c
  invFun
    | .inl ⟨p,k⟩ => ⟨.inl p,k⟩
    | .inr c => ⟨.inr c,()⟩
  left_inv e := by rcases e with ⟨p|c,k⟩ <;> rfl
  right_inv e := by rcases e with ⟨p,k⟩|c <;> rfl

def recordEnds (e : EdgeId n) : VertexName n × VertexName n :=
  let v := incidence e
  (v.1.elim (fun x => .inl (.inr x)) Sum.inr,.inl v.2)

private def localSite (p : PortId n) : LatticePortSites.Site (lengthOf p) → GridIncidence.Site n ⊕ Sigma (@Inner n)
  | .inl b => .inl (terminal p b)
  | .inr h => .inr ⟨.inl p,h⟩

private theorem name_local (p : PortId n) (s : LatticePortSites.Site (lengthOf p)) :
    vertexName (localSite p s) = .inl (PortIncidence.name GridIncidence.port p (LatticePortSites.position _ s)) := by
  rcases s with b|h
  · cases b <;> simp [localSite,vertexName,terminal,PortIncidence.name,LatticePortSites.position,source,sink]
  · have hs : LatticePortSites.position (lengthOf p) (.inr h) ≠ source (lengthOf p) :=
      fun eq => by have h := LatticePortSites.position_injective (lengthOf p) (a₁ := .inr h) (a₂ := .inl false) eq; cases h
    have ht : LatticePortSites.position (lengthOf p) (.inr h) ≠ sink :=
      fun eq => by have h := LatticePortSites.position_injective (lengthOf p) (a₁ := .inr h) (a₂ := .inl true) eq; cases h
    simp [localSite,vertexName,PortIncidence.name,hs,ht]

theorem record_parameter (X : Cell n → ℚ) (e : Sigma (@Edges n)) :
    (glue (part X)).parameter e = (label (edgeId e)).elim id X := by
  rcases e with ⟨p|c,k⟩ <;> rfl

/-- The conditional graph and the indexed edge list have exactly the same
unordered endpoints on each corresponding edge. -/
theorem record_endpoints (X : Cell n → ℚ) (e : Sigma (@Edges n)) :
    let G := glue (part X)
    let q := recordEnds (edgeId e)
    (vertexName (G.left e),vertexName (G.right e)) = q ∨
      (vertexName (G.right e),vertexName (G.left e)) = q := by
  rcases e with ⟨p|c,k⟩
  · let b := key (lengthOf p) k
    let s := LatticePortSites.endpoints (lengthOf p) k
    have l : (glue (part X)).left ⟨.inl p,k⟩ = localSite p s.1 := by
      dsimp [glue,part,s]
      cases (LatticePortSites.endpoints (lengthOf p) k).1 <;> rfl
    have r : (glue (part X)).right ⟨.inl p,k⟩ = localSite p s.2 := by
      dsimp [glue,part,s]
      cases (LatticePortSites.endpoints (lengthOf p) k).2 <;> rfl
    have hl := congrArg Prod.fst (LatticePortSites.endpoints_key (lengthOf p) k)
    have hr := congrArg Prod.snd (LatticePortSites.endpoints_key (lengthOf p) k)
    change LatticePortSites.position _ s.1 = b.start at hl
    change LatticePortSites.position _ s.2 = b.finish at hr
    let name := PortIncidence.name GridIncidence.port p
    have records : recordEnds (edgeId ⟨.inl p,k⟩) =
        (.inl (name (PortIncidence.dark b)),.inl (name (PortIncidence.light b))) := by
      dsimp only [name]
      rw [PortIncidence.name_dark]
      rfl
    dsimp only
    rw [l,r,name_local,name_local,hl,hr,records]
    by_cases h : color b.start = 0
    · right
      simp [name,PortIncidence.dark,PortIncidence.light,h]
    · left
      simp [name,PortIncidence.dark,PortIncidence.light,h]
  · exact Or.inl rfl

/-- The product in the raw graph is exactly the product read from the exported
edge IDs, unordered endpoint records and parameter labels. -/
theorem record_weight (X : Cell n → ℚ) (a : VertexName n → Address) :
    weight (glue (part X)) (fun v => a (vertexName (.inl v))) (fun h => a (vertexName (.inr h))) =
      ∏ e : EdgeId n, coupling ((label e).elim id X) (a (recordEnds e).1) (a (recordEnds e).2) := by
  apply Fintype.prod_equiv edgeId
  intro e
  let G := glue (part X)
  have read (s : GridIncidence.Site n ⊕ Sigma (@Inner n)) :
      Sum.elim (fun v => a (vertexName (.inl v))) (fun h => a (vertexName (.inr h))) s =
      a (vertexName s) := by cases s <;> rfl
  simp only [read,record_parameter]
  obtain h|h := record_endpoints X e
  · have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    change vertexName (G.left e) = (recordEnds (edgeId e)).1 at l
    change vertexName (G.right e) = (recordEnds (edgeId e)).2 at r
    change coupling _ (a (vertexName (G.left e))) (a (vertexName (G.right e))) = _
    rw [l,r]
  · have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    change vertexName (G.right e) = (recordEnds (edgeId e)).1 at l
    change vertexName (G.left e) = (recordEnds (edgeId e)).2 at r
    change coupling _ (a (vertexName (G.left e))) (a (vertexName (G.right e))) = _
    rw [l,r]
    unfold coupling
    simp only [D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame.Vertex.dot]
    ac_rfl

/-- Shared sites can be assigned arbitrarily, including sites that are terminals
of many different ports. Data leaf endpoints and port interiors are all summed together. -/
theorem conditional_grid (X : Cell n → ℚ) (a : GridIncidence.Site n → Address) :
    conditional (glue (part X)) a =
      (∏ p : PortId n, value (GridIncidence.port p).matrix (a (terminal p false)) (a (terminal p true))) *
      ∏ c : Cell n, CenterLeafFilter.leaf (a (attach c)) (X c) := by
  rw [conditional_glue,Fintype.prod_sum_type]
  simp only [port_conditional,leaf_conditional]

/-- Only the shared labels encountered at a port terminal or a data attachment are summed. -/
noncomputable def shared (n : ℕ) : Finset (GridIncidence.Site n) := by
  classical
  exact Finset.univ.image (fun q : PortId n × Bool => terminal q.1 q.2) ∪
    Finset.univ.image (@attach n)

private noncomputable def extend (a : ↥(shared n) → Address) (s : GridIncidence.Site n) : Address := by
  classical
  exact if h : s ∈ shared n then a ⟨s,h⟩ else 0

def activeTerminal (p : PortId n) (b : Bool) : ↥(shared n) := by
  refine ⟨terminal p b,Finset.mem_union_left _ ?_⟩
  exact Finset.mem_image.mpr ⟨(p,b),Finset.mem_univ _,rfl⟩

def activeAttachment (c : Cell n) : ↥(shared n) := by
  refine ⟨attach c,Finset.mem_union_right _ ?_⟩
  exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩

/-- One simultaneous assignment to all active shared sites, all private port sites
and all variable leaves. The standard assignment sum includes the empty grid. -/
noncomputable def partition (X : Cell n → ℚ) : ℚ :=
  ∑ h : (↥(shared n) ⊕ Sigma (@Inner n)) → Address,
    weight (glue (part X)) (extend (fun u => h (.inl u))) (fun v => h (.inr v))

abbrev Active (n : ℕ) := ↥(shared n) ⊕ Sigma (@Inner n)

/-- Read a vertex assignment at the endpoint names of an exported edge record. -/
noncomputable def addressAt (h : Active n → Address) : VertexName n → Address :=
  Function.extend vertexName (Sum.elim (extend (fun u => h (.inl u))) (fun v => h (.inr v))) (fun _ => 0)

/-- Resolve a record label to the single active coordinate it reads. Outside the
active names, both the polynomial and the assignment use the fixed default address. -/
noncomputable def coordinate (v : VertexName n) : Option (Active n) := by
  classical
  exact Function.extend vertexName
    (Sum.elim (fun s => if hs : s ∈ shared n then some (.inl ⟨s,hs⟩) else none)
      (fun t => some (.inr t))) (fun _ => none) v

theorem addressAt_coordinate (h : Active n → Address) (v : VertexName n) :
    addressAt h v = (coordinate v).elim 0 h := by
  classical
  by_cases hv : ∃ s, vertexName s = v
  · obtain ⟨s,rfl⟩ := hv
    simp only [addressAt,coordinate,(vertexName_injective n).extend_apply]
    cases s with
    | inl s => by_cases hs : s ∈ shared n <;> simp [extend,hs]
    | inr t => rfl
  · simp [addressAt,coordinate,hv]

theorem partition_records (X : Cell n → ℚ) : partition X =
    ∑ h : Active n → Address, ∏ e : EdgeId n, coupling ((label e).elim id X)
      (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2) := by
  unfold partition
  apply Finset.sum_congr rfl
  intro h _
  have R := record_weight X (addressAt h)
  simpa only [addressAt,(vertexName_injective n).extend_apply,Sum.elim_inl,Sum.elim_inr] using R

theorem partition_contract (X : Cell n → ℚ) :
    partition X = ∑ a : ↥(shared n) → Address,
      (∏ p : PortId n, value (GridIncidence.port p).matrix (a (activeTerminal p false)) (a (activeTerminal p true))) *
      ∏ c : Cell n, CenterLeafFilter.leaf (a (activeAttachment c)) (X c) := by
  classical
  let : Fintype (Sigma (@Inner n)) := inferInstance
  let : Fintype ((Sigma (@Inner n)) → Address) := inferInstance
  let : Fintype (↥(shared n) → Address) := inferInstance
  let split := Equiv.sumPiEquivProdPi (fun _ : ↥(shared n) ⊕ Sigma (@Inner n) => Address)
  have decompose : partition X =
      ∑ a : ↥(shared n) → Address, conditional (glue (part X)) (extend a) := by
    let F (q : (↥(shared n) → Address) × (Sigma (@Inner n) → Address)) :=
      weight (glue (part X)) (extend q.1) q.2
    exact (Fintype.sum_equiv split _ F (fun _ => rfl)).trans (Fintype.sum_prod_type F)
  rw [decompose]
  apply Finset.sum_congr rfl
  intro a _
  rw [conditional_grid]
  have et (p : PortId n) (b : Bool) : extend a (terminal p b) = a (activeTerminal p b) := by
    have h : terminal p b ∈ shared n := (activeTerminal p b).property
    unfold extend
    simp [h]
    rfl
  have ea (c : Cell n) : extend a (attach c) = a (activeAttachment c) := by
    have h : attach c ∈ shared n := (activeAttachment c).property
    unfold extend
    simp [h]
    rfl
  simp only [et,ea]

end D5.S3.Geometry.AngularReadouts.GridPortPartition

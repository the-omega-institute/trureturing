/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabVisibleProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabVisibleProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unordered slots per frame suffice for an ordinary permanent projection of the native unit-slab polynomial with no pins. -/
import D5.S3.Geometry.AngularReadouts.UnitSlabSlotAlphabet
import D5.S3.Geometry.AngularReadouts.AxisFramePolynomial
import D5.S3.Geometry.AngularReadouts.SlotRegisterWeights
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.UnitSlabVisibleProjection
open UnitSlabRecords UnitSlabSlotAlphabet IntervalSlotReader PrimitiveGateReduction
open IntervalTape IntervalRecordCount SlotCompletion SlotWeightFilter SparsePinnedRay
open RectangularRayQueries AxisRaySums FreeSlotPolynomial BlueprintRayAddress
set_option autoImplicit false

private theorem tests_code (bs : List Bool) (ws : List Window) (ord : ∀ w ∈ ws, w.first≤w.last) :
    tests (bs.map code) ws ↔ passes ws bs := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  rw [← pass_code _ _ (ord w hw)]
  unfold endpointPass
  rw [← endpoint_difference _ _ _ (ord w hw)]
  rfl

variable {R : Type*} [CommRing R]

def row {n : ℕ} (v : Fin n → R) (p : Fin n × Name) := first (v p.1) (readName p.2)

private def weight (vs : List R) (gs : List Gate) :=
  term (vs.map first) (gs.map slot)

private theorem on_bits (vs : List R) (bs : List Bool) :
    weight vs (bs.map code)=bitTerm vs bs := by
  induction vs generalizing bs with
  | nil => cases bs <;> rfl
  | cons v vs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      change first v (slot (code b))*weight vs (bs.map code)=_
      rw [ih]
      cases b <;> simp [bitTerm,first,code,slot]

private theorem supported (vs : List R) (gs : List Gate) (nz : weight vs gs≠0) :
    ∀ g ∈ gs, allowed g := by
  induction vs generalizing gs with
  | nil => cases gs with
           | nil => simp
           | cons g gs => exact False.elim (nz rfl)
  | cons v vs ih =>
    cases gs with
    | nil => simp
    | cons g gs =>
      change first v (slot g)*weight vs gs≠0 at nz
      have tail := ih gs (fun h => nz (by rw [h,mul_zero]))
      have head : allowed g := by
        by_contra! out
        simp [first,out.1,out.2] at nz
      exact List.forall_mem_cons.mpr ⟨head,tail⟩

variable [Algebra ℚ R]

theorem transfer {n : ℕ} (v : Fin n → R) (ws : List Window) (ord : ∀ w ∈ ws, w.first≤w.last) :
    MvPolynomial.aeval (row v) (AxisFramePolynomial.polynomial (∅ : SparseSlotOrientations.Pins n) ws 0 (box n)) =
      ∑ bs ∈ records n ws, bitTerm (List.ofFn v) bs := by
  classical
  let vs := List.ofFn v
  let f := weight vs
  let ps : SparseSlotOrientations.Pins n := ∅
  let src := (records n ws).image point
  have sub : src ⊆ Finset.Iic (box n) := by
    rintro p hp
    obtain ⟨bs,h,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_Iic.mpr (((mem_records ..).mp h).1 ▸ fits bs)
  have inj : Set.InjOn point (records n ws : Set (List Bool)) := by
    intro a ha b hb eq
    have ra : UnitSlabRecords.decode n (point a)=some a := ((mem_records ..).mp ha).1 ▸ read_point a
    have rb : UnitSlabRecords.decode n (point b)=some b := ((mem_records ..).mp hb).1 ▸ read_point b
    exact Option.some.inj (ra.symm.trans (eq ▸ rb))
  have supported_sum (p) (hp : p ∈ Finset.Iic (box n)) (out : p ∉ src) :
      score f ps ws 0 p=0 := by
    by_cases yes : verify ps ws 0 p=true
    · obtain ⟨gs,len,rfl,passesGS,_⟩ := (gate_witness ..).mp yes
      rw [score_address _ _ _ _ _ len yes]
      by_contra nz
      obtain ⟨bs,rfl⟩ := binary _ (supported vs gs nz) (Finset.mem_Iic.mp hp).2.2
      have mem := (mem_records n ws bs).mpr ⟨by simpa using len,(tests_code bs ws ord).mp passesGS⟩
      exact out (Finset.mem_image.mpr ⟨bs,mem,(code_address bs).symm⟩)
    · simp [score,yes]
  have on (bs) (hb : bs ∈ records n ws) : score f ps ws 0 (point bs)=bitTerm vs bs := by
    obtain ⟨len,hw⟩ := (mem_records ..).mp hb
    have l : (bs.map code).length=n := by simpa using len
    rw [← code_address,score_address _ _ _ _ _ l]
    · exact on_bits vs bs
    · exact (gate_witness ..).mpr ⟨_,l,rfl,(tests_code bs ws ord).mpr hw,by simp [ps]⟩
  rw [AxisFramePolynomial.specialize]
  have rows_eq (gs : List Gate) (len : gs.length=n) :
      term (List.ofFn fun i : Fin n => fun s => row v (i,name s)) (gs.map slot)=f gs := by
    obtain ⟨a,rfl⟩ : ∃ a : Fin n → Gate, List.ofFn a=gs := by
      subst n; exact ⟨gs.get,List.ofFn_get gs⟩
    simp only [List.map_ofFn,f,vs,weight,FreeSlotPrefixSum.term_fn,Function.comp_def,row,native]
  have scores_eq (p : Ray) :
      score (fun gs => term (List.ofFn fun i : Fin n => fun s => row v (i,name s)) (gs.map slot)) ps ws 0 p =
        score f ps ws 0 p := by
    by_cases yes : verify ps ws 0 p=true
    · obtain ⟨gs,len,rfl,_,_⟩ := (gate_witness ..).mp yes
      rw [score_address _ _ _ _ _ len yes,score_address _ _ _ _ _ len yes,rows_eq _ len]
    · simp [score,yes]
  change ∑ p ∈ Finset.Iic (box n), score _ ps ws 0 p=_
  simp_rw [scores_eq]
  change ∑ p ∈ Finset.Iic (box n), score f ps ws 0 p=_
  rw [← Finset.sum_subset sub supported_sum,show src=(records n ws).image point from rfl,Finset.sum_image inj]
  exact Finset.sum_congr rfl on

/-- A positive evaluation with two unit slot weights per row detects precisely the proper colorings. -/
theorem graph {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    let n := IntervalGraphCompiler.length es
    0<MvPolynomial.aeval (row (fun _ : Fin n => (1:ℚ))) (AxisFramePolynomial.polynomial
      (∅ : SparseSlotOrientations.Pins n) (IntervalGraphCompiler.compile es) 0 (box n)) ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  dsimp only
  obtain ⟨f⟩ := IntervalGraphCompiler.compiled_fiber (fun _ => 0) es
  rw [transfer _ _ (fun w hw => (f.windows_fit w hw).1),← IntervalGraphCompiler.feasible_iff]
  let n := IntervalGraphCompiler.length es
  let ws := IntervalGraphCompiler.compile es
  have one (bs : List Bool) (h : bs ∈ records n ws) : bitTerm (List.ofFn (fun _ : Fin n => (1:ℚ))) bs=1 := by
    obtain ⟨a,rfl⟩ := represent ((mem_records ..).mp h).1
    rw [SlotRegisterWeights.bit_product]
    simp
  change (0:ℚ)<∑ bs ∈ records n ws, _ ↔ _
  rw [Finset.sum_congr rfl one,Finset.sum_const]
  simp [Finset.card_pos,Finset.Nonempty,mem_records,n,ws]

/-- Plain windows admit a central suffix in one frame that the Boolean register rejects. -/
theorem mask_needed :
    verify (∅ : SparseSlotOrientations.Pins 1) [⟨0,1,2⟩] 0 (3,1,1)=true ∧
    (3,1,1)≤box 1 ∧ ¬∃ bs : List Bool, bs.length=1 ∧ passes [⟨0,1,2⟩] bs := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨bs,len,pass⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  have h := pass ⟨0,1,2⟩ (by simp)
  cases a <;> exact (by unfold Pass; decide : ¬ Pass [_] ⟨0,1,2⟩) h

open IntervalDifferenceCompiler IntervalRookPermanent SlotRegisterWeights
abbrev bans (k : ℕ) := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)

noncomputable def labels {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :=
  row (frameAt (bans k) (projectVariable A))

theorem ordinary {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (i : AxisFramePolynomial.Var (length (bans k)+1)) :
    (∃ q : ℚ, labels A i=algebraMap ℚ R q) ∨ ∃ u v, labels A i=A u v := by
  unfold labels row first frameAt
  split
  · exact Or.inl ⟨1,(map_one _).symm⟩
  split
  · split
    · apply project_image
    · exact Or.inl ⟨1,(map_one _).symm⟩
  · exact Or.inl ⟨0,(map_zero _).symm⟩

/-- Actual source variables are indexed only by the time and the unordered slot. -/
theorem permanent {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    let es := bans k
    let n := length es+1
    MvPolynomial.aeval (labels A) (AxisFramePolynomial.polynomial (∅ : SparseSlotOrientations.Pins n)
      (compile es) 0 (box n)) = A.permanent := by
  let es := bans k
  dsimp only
  rw [labels,transfer _ _ (fun w hw => (compile_fits _ w hw).1),← projection A]
  unfold IntervalTerminalWeight.padded
  apply Finset.sum_congr rfl
  intro bs h
  exact read_weights es _ bs ((mem_records ..).mp h).1

theorem resources (k : ℕ) :
    length (bans k)+1=14*k^3+28*k^2+21*k+1 ∧
      (compile (bans k)).length=8*k^3+14*k^2+10*k := by
  obtain ⟨n,w⟩ := IntervalRookPermanent.sizes k
  change length (bans k)+1=_ at n
  change (compile (bans k)).length=_ at w
  rw [n,w]
  unfold IntervalRookPermanent.jumps ThreeLiteralRookClauses.Clauses ThreeLiteralRookClauses.Half
    ThreeLiteralRookClauses.Area
  constructor <;> ring

/-- Any source giving the permanent under these ordinary labels transfers its circuit gate bound. -/
theorem computes_of_labels {k s : ℕ}
    (p : MvPolynomial (AxisFramePolynomial.Var (length (bans k)+1)) ℚ)
    (eval : ∀ A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) ℚ),
      MvPolynomial.aeval (labels A) p=A.permanent)
    (c : Statement.Computes p s) : Statement.Computes (Statement.perm ℚ k) s := by
  let A := Matrix.of fun i j : Fin k => (MvPolynomial.X (i,j) : MvPolynomial _ ℚ)
  have choices (p) : ∃ v : (Fin k × Fin k) ⊕ ℚ, OmegaMatching.leaf v=labels A p := by
    rcases ordinary A p with ⟨q,eq⟩|⟨i,j,eq⟩
    · exact ⟨.inr q,eq.symm⟩
    · exact ⟨.inl (i,j),eq.symm⟩
  choose ρ eq using choices
  have projected := OmegaMatching.computes_project ρ c
  rw [show OmegaMatching.leaf ∘ ρ=labels A from funext eq,← MvPolynomial.aeval_eq_bind₁,eval] at projected
  exact projected

/-- Substitution changes only the labels of source leaves in the rational arithmetic circuit. -/
theorem size_transfer (k s : ℕ) :
    let es := bans k
    let n := length es+1
    Statement.Computes (AxisFramePolynomial.polynomial (∅ : SparseSlotOrientations.Pins n)
      (compile es) 0 (box n)) s → Statement.Computes (Statement.perm ℚ k) s := by
  dsimp only
  intro c
  exact computes_of_labels _ permanent c

/-- Transfer the bound of the imported rational permanent theorem in its exact circuit model. -/
theorem inherited_bound :
    ∃ k₀, ∀ k ≥ k₀, ∀ s,
      let es := bans k
      let n := length es+1
      Statement.Computes (AxisFramePolynomial.polynomial (∅ : SparseSlotOrientations.Pins n)
        (compile es) 0 (box n)) s → Statement.Beyond (1 / 1600^2) k s := by
  obtain ⟨k₀,bound⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨k₀,fun k hk s c => bound k hk s (size_transfer k s c)⟩

end D5.S3.Geometry.AngularReadouts.UnitSlabVisibleProjection

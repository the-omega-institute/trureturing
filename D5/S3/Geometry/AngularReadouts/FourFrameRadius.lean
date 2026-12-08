/- GID: D5/S3/Geometry/AngularReadouts/FourFrameRadius
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourFrameRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least cubical coordinate cap containing all four-frame gate records is 2560 at every offset. -/
import D5.S3.Geometry.AngularReadouts.PackedPermanentObstruction

namespace D5.S3.Geometry.AngularReadouts.FourFrameRadius
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction
open IntervalSlotReader IntervalBlueprintSlots SortedRayRecords
set_option autoImplicit false

private def child (p : Ray) (d : Fin 4) := primitive (lift d p)
def cube (B : ℕ) : Ray := (B,B,B)

private theorem growth (p : Ray) (d : Fin 4) :
    mass (child p d)≤2*mass p ∧ child p d≤cube (mass p) := by
  have proj (q : Ray) : primitive q≤q :=
    ⟨Nat.div_le_self ..,Nat.div_le_self ..,Nat.div_le_self ..⟩
  have grow : mass (lift d p)≤2*mass p ∧ lift d p≤cube (mass p) := by
    fin_cases d <;> simp [lift,mass,cube,Prod.le_def] <;> omega
  have h := proj (lift d p)
  exact ⟨le_trans (Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2) grow.1,h.trans grow.2⟩

private theorem monotone_cube {a b : ℕ} (h : a≤b) : cube a≤cube b := ⟨h,h,h⟩

private theorem coarse (p : Ray) (d : Fin 4) (ds : Word) :
    (d::ds).foldl child p≤cube (mass p*2^ds.length) := by
  induction ds generalizing p d with
  | nil => simpa using (growth p d).2
  | cons e ds ih =>
    have h := (ih (child p d) e).trans (monotone_cube (Nat.mul_le_mul_right _ (growth p d).1))
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- Stop at a prefix when the remaining coordinate growth fits the cap. -/
private def covers (B : ℕ) : ℕ → Ray → Bool
  | 0,p => decide (p≤cube B)
  | n+1,p => decide (mass p*2^n≤B) || (List.finRange 4).all (fun d => covers B n (child p d))

private theorem covers_sound (B : ℕ) (ds : Word) (p : Ray) (h : covers B ds.length p=true) :
    ds.foldl child p≤cube B := by
  induction ds generalizing p with
  | nil => exact of_decide_eq_true h
  | cons d ds ih =>
    simp only [List.length_cons,covers,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    rcases h with done|more
    · exact (coarse p d ds).trans (monotone_cube done)
    · exact ih (child p d) (more d (List.mem_finRange d))

private theorem canonical (w : Word) : w.reverse.foldl child (1,1,1)=primitive (encode w) := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    change primitive (lift d (primitive (encode ds)))=primitive (lift d (encode ds))
    have pos : 0<content (encode ds) := Nat.gcd_pos_of_pos_left _ (encode_positive ds).1
    rw [←primitive_scale _ pos (lift d (primitive (encode ds))),←lift_scale,recover]

set_option maxRecDepth 16000 in
private theorem finite_check : covers 2560 12 (1,1,1)=true := by decide +kernel

theorem upper (c : Fin 3) (gs : Fin 4 → Gate) : address c (List.ofFn gs)≤cube 2560 := by
  let w := word (blocksFor c (List.ofFn gs))
  have len : w.reverse.length=12 := by simp [w,size]
  change primitive (encode w)≤cube 2560
  rw [←canonical]
  exact covers_sound 2560 w.reverse (1,1,1) (len ▸ finite_check)

private def attainsBlocks : List Block := [(1,0,0),(0,0,0),(0,0,0),(0,0,1)]
theorem attains (c : Fin 3) : ∃ gs : Fin 4 → Gate, address c (List.ofFn gs)=(2560,853,854) := by
  let gs := gates c attainsBlocks
  have length : gs.length=4 := gates_length _ _
  let f : Fin 4 → Gate := fun i => gs.get (i.cast length.symm)
  have back : List.ofFn f=gs := List.ext_get (by simp [length]) (by intros; rfl)
  refine ⟨f,?_⟩
  rw [back]
  have checked : ∀ c : Fin 3, address c (gates c attainsBlocks)=(2560,853,854) := by decide
  exact checked c

theorem threshold (c : Fin 3) (B : ℕ) :
    (∀ gs : Fin 4 → Gate, address c (List.ofFn gs)≤(B,B,B)) ↔ 2560≤B := by
  constructor
  · intro all
    obtain ⟨gs,h⟩ := attains c
    exact (h ▸ all gs).1
  · intro h gs
    exact (upper c gs).trans (monotone_cube h)

private def SmallCode := Fin 7 × Fin 7 × Fin 7 deriving Fintype, DecidableEq
private def decode (x : SmallCode) : Ray := (x.1.val,x.2.1.val,x.2.2.val)
private def readable := Finset.univ.filter (fun x : SmallCode => (primitiveRead 12 (decode x)).isSome)

private theorem count_small : readable.card=91 := by decide +kernel

private theorem decode_word (c : Fin 3) (g : Fin 4 → Gate) :
    primitiveRead 12 (address c (List.ofFn g))=some (word (blocksFor c (List.ofFn g))) :=
  (primitive_iff ..).mpr ⟨by simp [size],rfl⟩

private theorem unique_tape (c : Fin 3) {a b : Fin 4 → Gate}
    (same : address c (List.ofFn a)=address c (List.ofFn b)) : a=b := by
  have first := decode_word c a
  rw [same,decode_word] at first
  have decodeBoth := congrArg (unpack c) (Option.some.inj first)
  exact List.ofFn_injective (by simpa [unpack,parse_word,gates_blocksFor] using decodeBoth.symm)

open FullBoxGradient FourFramePacking SaturatedSlotMultiplicity SharedSlotPermanentBarrier MvPolynomial
open IntervalTape FreeSlotPolynomial RunCoefficientWitness in
private theorem realized {v : ℕ} (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (e : Name → Cell 5 →₀ ℕ) (b : Name → ℚ)
    (table : ∀ s : Name, aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=
      monomial (e s) (b s))
    (eq : aeval f (BoxCoefficientTickets.polynomial B (3*T) c ws row)=Statement.perm ℚ 5) (π : Equiv.Perm (Fin 5)) :
    ∃ a : Fin T → Gate, address c (List.ofFn a)≤(B,B,B) ∧
      matching π=∑ i, e (name (slot (a i))) := by
  classical
  have nz := matching_coeff π
  rw [←eq,BoundedSlotPermanent.frame_sum,map_sum,coeff_sum] at nz
  obtain ⟨a,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one nz)
  split at term
  · rename_i fits
    have wt (g : Gate) := table (name (slot g))
    simp only [native] at wt
    rw [map_prod] at term
    simp only [wt,prod_terms,coeff_monomial] at term
    split at term
    · rename_i matched
      exact ⟨a,fits.1,matched.symm⟩
    · contradiction
  · simp at term

open IntervalTape FreeSlotPolynomial RunCoefficientWitness in
/-- This cap lower bound permits a different monomial exponent at every slot. -/
theorem enough_records {v : ℕ} (B : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (e : Name → Cell 5 →₀ ℕ) (b : Name → ℚ)
    (table : ∀ s : Name, aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=
      monomial (e s) (b s))
    (eq : aeval f (BoxCoefficientTickets.polynomial B 12 c ws row)=Statement.perm ℚ 5) : 7≤B := by
  classical
  by_contra! small
  choose tape fits matched using realized B 4 c ws row f e b table eq
  let point := fun π => address c (List.ofFn (tape π))
  have bound (π) : (point π).1<7 ∧ (point π).2.1<7 ∧ (point π).2.2<7 := by
    obtain ⟨x,y,z⟩ := fits π
    change (point π).1≤B at x
    change (point π).2.1≤B at y
    change (point π).2.2≤B at z
    omega
  let code := fun π => ((⟨(point π).1,(bound π).1⟩,⟨(point π).2.1,(bound π).2.1⟩,
    ⟨(point π).2.2,(bound π).2.2⟩) : SmallCode)
  have mem (π) : code π∈readable := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change (primitiveRead 12 (point π)).isSome=true
    rw [show point π=address c (List.ofFn (tape π)) by rfl,decode_word]
    rfl⟩
  let assignment := fun π => (⟨code π,mem π⟩ : ↥readable)
  have inj : Function.Injective assignment := by
    intro π σ h
    have same := unique_tape c (congrArg (fun x : ↥readable => decode x.val) h)
    exact matching_injective ((matched π).trans (same ▸ (matched σ).symm))
  have limit := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_coe,count_small] at limit
  norm_num [Nat.factorial] at limit

open FullBoxGradient FourFramePacking SaturatedSlotMultiplicity MvPolynomial
open IntervalTape FreeSlotPolynomial RunCoefficientWitness in
theorem packed_cap {v : ℕ} (B : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s : Name, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ),
      aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l))
    (eq : aeval f (BoxCoefficientTickets.polynomial B 12 c ws row)=Statement.perm ℚ 5) :
    B<2560 := by
  by_contra! large
  exact PackedPermanentObstruction.native_box B 4 c ws row f extra ((threshold c B).mpr large) table eq

end D5.S3.Geometry.AngularReadouts.FourFrameRadius

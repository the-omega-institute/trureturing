/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordRestriction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordRestriction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixing any realizable tuple of allowed edge bits leaves exactly the chord cube of the graph with those edges deleted. Two cycle ranks decide surjectivity, including repeated coordinates. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordTrace

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordRestriction
open ExactOneChordTrace ExactOneChordParity ExactOneMatchingChordCode ExactOneMatchingSupport
open SignedMatchingIsolation ForestChordCode Finset
set_option autoImplicit false
variable {n : ℕ} {I : Type*} [Fintype I]

def remainder (E : Edges n) (S : Finset (Cell n)) : Edges n := fun i j => E i j && decide ((i,j)∉S)

theorem mem_remainder (E : Edges n) (S : Finset (Cell n)) (e : Cell n) :
    e∈cells (remainder E S) ↔ e∈cells E ∧ e∉S := by simp [mem_cells,remainder]

/-- Flows agreeing on the removed edges have the same boundary difference before and after deletion. -/
theorem difference (E : Edges n) (S : Finset (Cell n)) {u w : Flow n}
    (same : ∀ e∈S, u e=w e) (f : Vertex n → FieldBit) :
    pairing src dst (cells E) u f-pairing src dst (cells E) w f =
      pairing src dst (cells (remainder E S)) u f-pairing src dst (cells (remainder E S)) w f := by
  have sub : (cells (remainder E S)).toFinset=(cells E).toFinset.filter (·∉S) := by
    ext e; simp [mem_remainder]
  simp only [pairing,←List.sum_toFinset _ (nodup _),←sum_sub_distrib,sub,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases yes : e∈S
  · simp [yes,same e yes]
  · simp [yes]

def removed (cell : I → Cell n) := univ.image cell

/-- The second code reads its bits from a forest chosen after deleting the observations. -/
noncomputable def record (E : Edges n) (p : Perm n) (hp : Supported E p) (cell : I → Cell n) (b : Code E) :
    Set.range (trace E p hp cell) × Code (remainder E (removed cell)) :=
  (⟨trace E p hp cell b,⟨b,rfl⟩⟩,read (remainder E (removed cell)) (lift E p hp b))

theorem record_bijective (E : Edges n) (p : Perm n) (hp : Supported E p) (cell : I → Cell n)
    (mem : ∀ i, cell i∈cells E) : Function.Bijective (record E p hp cell) := by
  let S := removed cell
  let K := remainder E S
  have image (e) : e∈S ↔ ∃ i, cell i=e := by simp [S,removed]
  constructor
  · intro x y eq
    let u := lift E p hp x
    let w := lift E p hp y
    have same (e) (he : e∈S) : u e=w e := by
      obtain ⟨i,rfl⟩ := (image e).mp he
      exact congrArg (fun z => z.1.val i) eq
    have tail : ∀ e∈cells K, u e=w e := by
      apply unique_of_boundary K _ (congrArg Prod.snd eq)
      intro f
      apply sub_eq_zero.mp
      rw [←difference E S same,(lift_spec E p hp x).1 f,(lift_spec E p hp y).1 f,sub_self]
    rw [←(lift_spec E p hp x).2,←(lift_spec E p hp y).2]
    apply read_congr E
    intro e he
    by_cases yes : e∈S
    · exact same e yes
    · exact tail e ((mem_remainder E S e).mpr ⟨he,yes⟩)
  · rintro ⟨⟨a,x,rfl⟩,bits⟩
    let u := lift E p hp x
    obtain ⟨v,boundary,rb⟩ := extend_read K u bits
    let w (e) := if e∈S then u e else v e
    have keep (e) (he : e∈S) : w e=u e := by simp [w,he]
    have other (e) (he : e∈cells K) : w e=v e := by simp [w,((mem_remainder E S e).mp he).2]
    have bal : Balanced E w := by
      intro f
      have delta := difference E S keep f
      have eq : pairing src dst (cells K) w f=pairing src dst (cells K) v f := by
        unfold pairing
        exact congrArg List.sum (List.map_congr_left (fun e he => by rw [other e he]))
      change _ = pairing src dst (cells K) w f-pairing src dst (cells K) u f at delta
      rw [eq,boundary,sub_self] at delta
      exact (sub_eq_zero.mp delta).trans ((lift_spec E p hp x).1 f)
    let b := read E w
    have full := unique E (lift_spec E p hp b).1 bal (lift_spec E p hp b).2
    refine ⟨b,Prod.ext (Subtype.ext (funext (fun i => (full _ (mem i)).trans (keep _ ((image _).mpr ⟨i,rfl⟩))))) ?_⟩
    exact (read_congr K (fun e he => (full e ((mem_remainder E S e).mp he).1).trans (other e he))).trans rb

/-- Every pattern occurs precisely when deleting the observed edges costs one rank for each label. -/
theorem surjective_iff (E : Edges n) (p : Perm n) (hp : Supported E p) (cell : I → Cell n)
    (mem : ∀ i, cell i∈cells E) :
    Function.Surjective (trace E p hp cell) ↔
      rank E=Fintype.card I+rank (remainder E (removed cell)) := by
  classical
  let T := trace E p hp cell
  let K := remainder E (removed cell)
  let := Fintype.ofFinite (Set.range T)
  let incl : Set.range T → (I → FieldBit) := Subtype.val
  have hit : Function.Surjective T ↔ Function.Surjective incl := by
    constructor
    · intro all a
      exact ⟨⟨a,all a⟩,rfl⟩
    · intro all a
      obtain ⟨y,hy⟩ := all a
      exact hy ▸ y.property
  have eq := Fintype.card_congr (Equiv.ofBijective _ (record_bijective E p hp cell mem))
  change Fintype.card (Code E)=Fintype.card (Set.range T × Code K) at eq
  simp only [Fintype.card_prod,Code,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at eq
  rw [hit]
  have inj : Function.Injective incl := Subtype.val_injective
  have target : Fintype.card (I → FieldBit)=2^Fintype.card I := by simp [FieldBit]
  constructor
  · intro all
    have h := Fintype.card_congr (Equiv.ofBijective incl ⟨inj,all⟩)
    apply Nat.pow_right_injective (by decide : 2≤2)
    simpa only [h,target,pow_add] using eq
  · intro good
    apply ((Fintype.bijective_iff_injective_and_card incl).mpr ⟨inj,?_⟩).2
    rw [target]
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^rank K)
    change rank E=Fintype.card I+rank K at good
    rw [←eq,good,pow_add]

/-- Duplicate labels force identical values. For distinct labels, full projection is
    equivalent to preserving the number of connected components, isolated vertices included. -/
theorem components_iff (E : Edges n) (p : Perm n) (hp : Supported E p) (cell : I → Cell n)
    (mem : ∀ i, cell i∈cells E) :
    Function.Surjective (trace E p hp cell) ↔ Function.Injective cell ∧
      (roots src dst (cells (remainder E (removed cell)))).card=(roots src dst (cells E)).card := by
  classical
  let S := removed cell
  let K := remainder E S
  have ranks (inj : Function.Injective cell) :
      (rank E=Fintype.card I+rank K) ↔ (roots src dst (cells K)).card=(roots src dst (cells E)).card := by
    have inE : S⊆(cells E).toFinset := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact List.mem_toFinset.mpr (mem i)
    have eq : (cells K).toFinset=(cells E).toFinset \ S := by
      ext e
      simp [K,mem_remainder]
    have reduced := card_sdiff_of_subset inE
    rw [←eq,List.toFinset_card_of_nodup (nodup _),List.toFinset_card_of_nodup (nodup _)] at reduced
    have size : S.card=Fintype.card I := (card_image_of_injective univ inj).trans card_univ
    have le := card_le_card inE
    rw [List.toFinset_card_of_nodup (nodup _),size] at le
    rw [size] at reduced
    have old := rank_eq E
    have new := rank_eq K
    omega
  constructor
  · intro full
    have inj : Function.Injective cell := by
      intro i j eq
      obtain ⟨b,pat⟩ := full (fun l => if l=i then 1 else 0)
      have same := congrArg (lift E p hp b) eq
      change trace E p hp cell b i=trace E p hp cell b j at same
      rw [pat] at same
      by_contra ne
      simp [Ne.symm ne] at same
    exact ⟨inj,(ranks inj).mp ((surjective_iff E p hp cell mem).mp full)⟩
  · rintro ⟨inj,comp⟩
    exact (surjective_iff E p hp cell mem).mpr ((ranks inj).mpr comp)


end D5.S3.Geometry.AngularReadouts.ExactOneChordRestriction

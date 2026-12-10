/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueFileFamily
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueFileFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Use the actual paired triangle file at each family index, recover every substitution from its serialized directory, and transfer nonuniform VP with the same size exponent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionDirectory
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueFileFamily
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATFirstTrueSignedFile KleinOctantSATFirstTrueProjectionDirectory
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATClauseFreeVariables (Var names)
open scoped Classical
set_option autoImplicit false

noncomputable def faces (F : ℕ → CNF) : Statement.Family ℚ where
  vars n := Address (mesh (F n))
  poly n := polynomial (mesh (F n))

noncomputable def models (F : ℕ → CNF) : Statement.Family ℚ where
  vars n := Label (F n)
  poly n := modelSum (F n)

theorem model_degree (f : CNF) : (modelSum f).totalDegree ≤ (names f).card := by
  apply MvPolynomial.IsHomogeneous.totalDegree_le
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  simpa using IsHomogeneous.prod univ (fun v : Var f => X (R:=ℚ) (v,a.val v))
    (fun _ => 1) (fun v _ => isHomogeneous_X ℚ _)

theorem physical_arity (f : CNF) : Fintype.card (Label f) ≤ Fintype.card (Address (mesh f)) := by
  let t := KleinOctantSATFirstTrueSignedTable.table f
  have n : (names f).card*2 ≤ t.vertices := by
    change _ ≤ (names f).card*2+_+_
    omega
  have v := (KleinOctantSATPathGraphFiles.sizes t).1
  change (mesh f).vertices = 2*t.vertices+_+21 at v
  change Fintype.card (Var f × Bool) ≤ Fintype.card (Fin (mesh f).vertices × Fin 3)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  omega

theorem serialized_projection (F : ℕ → CNF) (n : ℕ) :
    bind₁ (fun p : Address (mesh (F n)) =>
      OmegaMatching.leaf ((lookup (F n) (directory (F n)) p).getD (.inr 0))) ((faces F).poly n) =
      (models F).poly n := by
  simpa only [lookup_directory,Option.getD_some,Function.comp_def,faces,models] using projection (F n)

theorem description_bound (F : ℕ → CNF) (a : ℕ)
    (lengths : ∀ n, (Complexity.SAT.encode (F n)).length ≤ n^a+a) :
    ∃ k : ℕ, ∀ n, (word (F n)).length+(directory (F n)).length ≤ n^k+k := by
  refine ⟨max (23*(a+5)) ((a+5)^23),fun n => ?_⟩
  let L := (Complexity.SAT.encode (F n)).length
  have h : L≤n^a+a := lengths n
  have sz := bit_length (F n)
  have dir := directory_length (F n)
  change (word (F n)).length ≤ 468000*(L+1)^4 at sz
  change (directory (F n)).length ≤ 2592*(L+1)^3 at dir
  have top := SharedSlotBoxVP.power_envelope 23 a n (L+2) (by omega)
  have c : 470592≤(L+2)^19 := (show 470592≤2^19 by decide).trans (Nat.pow_le_pow_left (by omega) 19)
  have p := Nat.mul_le_mul c (Nat.pow_le_pow_left (show L+1≤L+2 by omega) 4)
  rw [←pow_add] at p
  change 470592*(L+1)^4 ≤ (L+2)^23 at p
  have low := Nat.pow_le_pow_right (show 0<L+1 by omega) (show 3≤4 by decide)
  exact (show (word (F n)).length+(directory (F n)).length ≤ (L+2)^23 by omega).trans top

theorem vp_transfer (F : ℕ → CNF) (vp : faces F ∈ Statement.VP ℚ) : models F ∈ Statement.VP ℚ := by
  obtain ⟨a,ha⟩ := vp
  refine ⟨a,fun n => ?_⟩
  obtain ⟨arity,_,circuit⟩ := ha n
  have ar := (physical_arity (F n)).trans arity
  have deg := model_degree (F n)
  change Fintype.card (Label (F n))≤_ ∧ (modelSum (F n)).totalDegree≤_ ∧ _
  refine ⟨ar,?_,same_budget (F n) circuit⟩
  change Fintype.card (Var (F n) × Bool) ≤ _ at ar
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at ar
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueFileFamily

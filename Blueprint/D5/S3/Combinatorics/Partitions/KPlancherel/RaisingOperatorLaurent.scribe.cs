using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class RaisingOperatorLaurentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/RaisingOperatorLaurent";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.", H("RaisingOperatorLaurent"), Blocks(
            Paragraph(Text("Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.")),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exterioreval"),
                DeclarationHandle.Create(Module + ".exteriorEval"), H("exteriorEval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def exteriorEval (g : G → R) : AddMonoidAlgebra R G →+ R"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exponentmonomial"),
                DeclarationHandle.Create(Module + ".exponentMonomial"), H("exponentMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def exponentMonomial (e : G) : AddMonoidAlgebra R G"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-optionalmonomial"),
                DeclarationHandle.Create(Module + ".optionalMonomial"), H("optionalMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def optionalMonomial (e : Option G) : AddMonoidAlgebra R G"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-sum-rectangle-cross-at"),
                DeclarationHandle.Create(Module + ".sum_rectangle_cross_at"), H("sum_rectangle_cross_at"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sum_rectangle_cross_at {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (g : G → R) (w : ℤ) : (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset), if ∀ a, ∀ j ∈ (C a).2, (y j).isSome then ((-1 : R) ^ ∑ a : Fin n, ((C a).1.card + (C a).2.card)) * g (∑ a : Fin n, ((∑ u ∈ (C a).1, x u) + (∑ j ∈ (C a).2, (y j).getD 0))) * (Matrix.of fun a b : Fin n => f (w + b.val - ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det else 0) = (exteriorEval g (∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val)))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-rootmonomial"),
                DeclarationHandle.Create(Module + ".rootMonomial"), H("rootMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def rootMonomial {α : Type*} [DecidableEq α] (p : α × α) : AddMonoidAlgebra R (α → ℤ)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-rootproduct"),
                DeclarationHandle.Create(Module + ".eval_rootProduct"), H("eval_rootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem eval_rootProduct {α : Type*} [DecidableEq α] (g : (α → ℤ) → R) (E : Finset (α × α)) : AddMonoidAlgebra.liftNC (AddMonoidHom.id R) (fun e => g e.toAdd) (∏ p ∈ E, (1 - rootMonomial (R := R) p)) = ∑ U ∈ E.powerset, (-1 : R) ^ U.card * g (fun a => ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-blockexp"),
                DeclarationHandle.Create(Module + ".BlockExp"), H("BlockExp"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("abbrev BlockExp (n : ℕ)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-joint"),
                DeclarationHandle.Create(Module + ".Joint"), H("Joint"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("abbrev Joint (R : Type*) [Semiring R] (G : Type*) (n : ℕ)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-blockrootproduct"),
                DeclarationHandle.Create(Module + ".blockRootProduct"), H("blockRootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def blockRootProduct (R : Type*) [CommRing R] (G : Type*) [AddCommMonoid G] (n : ℕ) : Joint R G n"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-jointeval"),
                DeclarationHandle.Create(Module + ".jointEval"), H("jointEval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def jointEval {n : ℕ} (g : G → R) (f : ℤ → R) (w : ℤ) (e : G × BlockExp n) : R"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-jointcrossproduct"),
                DeclarationHandle.Create(Module + ".jointCrossProduct"), H("jointCrossProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def jointCrossProduct {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) : Joint R G n"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-jointrectangle"),
                DeclarationHandle.Create(Module + ".eval_jointRectangle"), H("eval_jointRectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem eval_jointRectangle {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (g : G → R) (f : ℤ → R) (w : ℤ) : exteriorEval (jointEval g f w) (jointCrossProduct s x y * blockRootProduct R G n) = exteriorEval g (∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exteriorinsert"),
                DeclarationHandle.Create(Module + ".exteriorInsert"), H("exteriorInsert"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def exteriorInsert (G : Type*) [AddCommMonoid G] (n : ℕ) : G →+ G × BlockExp n"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-exterior-mul-jointrectangle"),
                DeclarationHandle.Create(Module + ".eval_exterior_mul_jointRectangle"), H("eval_exterior_mul_jointRectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem eval_exterior_mul_jointRectangle {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val) (g : G → R) (f : ℤ → R) (w : ℤ) (p : AddMonoidAlgebra R G) : exteriorEval (jointEval g f w) (AddMonoidAlgebra.mapDomainRingHom R (exteriorInsert G n) p * (jointCrossProduct s x y * blockRootProduct R G n)) = exteriorEval g (p * ∏ a : Fin n, ∏ u ∈ s a, (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val))) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exterioreval-mapdomain"),
                DeclarationHandle.Create(Module + ".exteriorEval_mapDomain"), H("exteriorEval_mapDomain"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem exteriorEval_mapDomain {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (g : N → R) (F : M →+ N) (p : AddMonoidAlgebra R M) : exteriorEval g (AddMonoidAlgebra.mapDomainRingHom R F p) = exteriorEval (g ∘ F) p"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-rootfactors"),
                DeclarationHandle.Create(Module + ".rootFactors"), H("rootFactors"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def rootFactors {α : Type*} [Fintype α] {H : Type*} [AddCommGroup H] (edge : α → α → Prop) [DecidableRel edge] (v : α → H) : AddMonoidAlgebra R H"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-reindexed-rootfactors"),
                DeclarationHandle.Create(Module + ".eval_reindexed_rootFactors"), H("eval_reindexed_rootFactors"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem eval_reindexed_rootFactors {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {H : Type*} [AddCommGroup H] (q : β → β → Prop) [DecidableRel q] (d : α ≃ β) (F : (β → ℤ) →+ H) (g : H → R) : exteriorEval g (rootFactors (R := R) (fun a b => q (d a) (d b)) (fun a => F (Pi.single (d a) 1))) = ∑ U ∈ (univ.filter (fun p : β × β => q p.1 p.2)).powerset, (-1 : R) ^ U.card * g (F (fun a => ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ)))"))), DescribeRole.Theorem)), []));
}

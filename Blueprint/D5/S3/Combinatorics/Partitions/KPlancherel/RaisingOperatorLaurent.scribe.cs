using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class RaisingOperatorLaurentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/RaisingOperatorLaurent";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.", H("RaisingOperatorLaurent"), Blocks(
            Paragraph(Text("Additive evaluation of Laurent monomials packages root selections. An inserted rectangular block factors after summing the signed cross-root choices.")),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exterioreval"),
                DeclarationHandle.Create(Module + ".exteriorEval"), H("exteriorEval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exponentmonomial"),
                DeclarationHandle.Create(Module + ".exponentMonomial"), H("exponentMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-optionalmonomial"),
                DeclarationHandle.Create(Module + ".optionalMonomial"), H("optionalMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-sum-rectangle-cross-at"),
                DeclarationHandle.Create(Module + ".sum_rectangle_cross_at"), H("sum_rectangle_cross_at"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-rootmonomial"),
                DeclarationHandle.Create(Module + ".rootMonomial"), H("rootMonomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-rootproduct"),
                DeclarationHandle.Create(Module + ".eval_rootProduct"), H("eval_rootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-blockexp"),
                DeclarationHandle.Create(Module + ".BlockExp"), H("BlockExp"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-joint"),
                DeclarationHandle.Create(Module + ".Joint"), H("Joint"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-blockrootproduct"),
                DeclarationHandle.Create(Module + ".blockRootProduct"), H("blockRootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-jointeval"),
                DeclarationHandle.Create(Module + ".jointEval"), H("jointEval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-jointcrossproduct"),
                DeclarationHandle.Create(Module + ".jointCrossProduct"), H("jointCrossProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-jointrectangle"),
                DeclarationHandle.Create(Module + ".eval_jointRectangle"), H("eval_jointRectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exteriorinsert"),
                DeclarationHandle.Create(Module + ".exteriorInsert"), H("exteriorInsert"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-exterior-mul-jointrectangle"),
                DeclarationHandle.Create(Module + ".eval_exterior_mul_jointRectangle"), H("eval_exterior_mul_jointRectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-exterioreval-mapdomain"),
                DeclarationHandle.Create(Module + ".exteriorEval_mapDomain"), H("exteriorEval_mapDomain"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-rootfactors"),
                DeclarationHandle.Create(Module + ".rootFactors"), H("rootFactors"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatorlaurent-eval-reindexed-rootfactors"),
                DeclarationHandle.Create(Module + ".eval_reindexed_rootFactors"), H("eval_reindexed_rootFactors"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}

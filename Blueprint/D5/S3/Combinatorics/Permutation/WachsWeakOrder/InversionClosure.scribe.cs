using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsInversionClosureDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ranking the transitive closure of block inversions", H("Ranking the transitive closure of block inversions"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-inversionclosure-closure-cotransitive"),
                DeclarationHandle.Create(Root + "closure_coTransitive"), H("Cotransitivity survives transitive closure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Split a path at an intermediate index. If its final edge crosses the index, cotransitivity supplies an edge on one of the two sides."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-inversionclosure-exists-blockranking"),
                DeclarationHandle.Create(Root + "exists_blockRanking"), H("Realization by a permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A transitive and cotransitive relation on ordered pairs gives a strict total comparison. Ranking this comparison gives a bijection of the finite index set."))), DescribeRole.Theorem))));
}

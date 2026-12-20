using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Recursion;

internal sealed class LinFuRecursionRankedFactorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical tree cut gives an invertible product with corrected right factors.",
        H("The weighted readout of a ranked fiber"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-recursion-ranked-factors"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Recursion/RankedFactors.rankedFiber_C"),
                H("The weighted readout of a ranked fiber"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a positive right factor, the inverse cut recovers the ordered rooted factors. The weighted readout of the joined tree is the sum of the two local weighted counts with their own thresholds."))),
                DescribeRole.Theorem)),
        []));
}

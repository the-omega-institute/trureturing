using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesDistinctValuesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stream records the distinct positive values and hence repetition counts.",
        H("Repeated positions and leaves"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-distinct-values"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues.treeEquiv_repeatCount"),
                H("Repeated positions and leaves"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A repeat is an entry value already encountered earlier in the sequence. Its count is the length minus the number of distinct values. Left growth relates that difference to the number of leaves minus one in the associated tree."))),
                DescribeRole.Theorem)),
        []));
}

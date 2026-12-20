using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsStandardizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ranking a distinct list preserves the exact 23-1-4 avoidance relation.",
        H("Avoidance under standardization"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-standardization"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/Standardization.avoid_standardize_iff"),
                H("Avoidance under standardization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Replace each given label by its rank and retain the sorted alphabet for the inverse. This preserves the three strict comparisons among the four values of a forbidden 23-1-4 occurrence and keeps their index positions."))),
                DescribeRole.Theorem)),
        []));
}

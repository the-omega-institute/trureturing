using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsAvoidanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 23-1-4 avoiders are standard lists with no adjacent 23 in a forbidden occurrence.",
        H("Avoidance after splicing at the minimum"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-avoidance"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/Avoidance.avoid_splice_iff"),
                H("Avoidance after splicing at the minimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On disjoint alphabets above one, splice the list L, the minimum one and the list R. The result avoids 23-1-4 exactly when each factor avoids it and every right label is below every adjacent ascent top in the left factor."))),
                DescribeRole.Theorem)),
        []));
}

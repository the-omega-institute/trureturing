using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class AlternatingStirlingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Partitions/AlternatingStirling";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binomially bounded weights preserve the sign of a truncated alternating Stirling sum.",
        H("A binomial bound for alternating Stirling sums"),
        Blocks(
            Describe.Lean(DescribeId.Create("bounded-alternating-stirling-sum"),
                DeclarationHandle.Create(Owner + ".bounded_alternating_stirling_sum"),
                H("The truncated sum with binomially bounded weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("For a linearly ordered commutative ring, let K < R and 0 ≤ a(v) ≤ choose(R,v) for v ≤ R with a(R) = 1. Multiplication by (−1)^K makes the weighted sum of the truncated alternating factorial Stirling sums nonnegative. For K ≥ 2 the top term dominates the full adverse parity class. The cases K = 0 and K = 1 follow directly from the weight bounds."))),
                DescribeRole.Theorem))));
}

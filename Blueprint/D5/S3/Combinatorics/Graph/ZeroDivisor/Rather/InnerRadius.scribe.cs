using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor.Rather;

internal sealed class InnerRadiusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For natural numbers p, q, h with 2 ≤ p, p < q, and 3 ≤ h, the shifted expression is nonzero at every complex y with 0 < |y| ≤ ½.",
        H("The inner radius of the shifted polynomial"),
        Blocks(Describe.Lean(
            DescribeId.Create("innerradius"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/InnerRadius.shifted_nonzero_inner"),
            H("The inner radius of the shifted polynomial"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For natural numbers p, q, h with 2 ≤ p, p < q, and 3 ≤ h, the shifted expression is nonzero at every complex y with 0 < |y| ≤ ½.")),
                Paragraph(Text("Factoring out the least exponent leaves the final clique-layer term. Geometric estimates bound the total norm of all remaining terms strictly below its norm."))),
            DescribeRole.Theorem))));
}

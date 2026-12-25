using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ExchangeBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exchanges between supported bundles.",
        H("Exchanges between supported bundles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-exchangebounds"),
                DeclarationHandle.Create(Module + ".high_support_oriented"),
                H("Exchanges between supported bundles"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the third bundle remains above the first after one deletion for its supporter, the two supporting agents can be oriented so that the fourth bundle maximizes their values after two deletions."))),
                DescribeRole.Theorem))));
}

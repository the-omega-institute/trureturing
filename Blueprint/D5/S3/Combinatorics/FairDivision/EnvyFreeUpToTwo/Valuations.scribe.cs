using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ValuationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Valuations";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Valuations, trimming and bisection.",
        H("Valuations, trimming and bisection"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-valuations"),
                DeclarationHandle.Create(Module + ".threshold_split"),
                H("Valuations, trimming and bisection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("One agent can divide the pool so that both parts meet a stated threshold. If the other agent values the pool at twice her threshold, her preferred part meets it. A maximizing bisection provides the first agent's threshold and the one-deletion comparison."))),
                DescribeRole.Theorem))));
}

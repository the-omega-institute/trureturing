using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ValuationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Valuations";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Valuations, trimming and bisection.",
        H("Valuations, trimming and bisection"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-valuations"),
                DeclarationHandle.Create(Module + ".threshold_split"),
                H("Valuations, trimming and bisection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Suppose both agents have nonnegative additive values. Some split of the pool reaches the cutter's threshold on both parts, and the chooser values the entire pool at least twice her own threshold. There is a disjoint split of the entire pool such that both agents receive a part meeting their own threshold. Each agent values her part at least as much as the other part after any one deletion, with the empty remainder used for an empty part."))),
                DescribeRole.Theorem))));
}

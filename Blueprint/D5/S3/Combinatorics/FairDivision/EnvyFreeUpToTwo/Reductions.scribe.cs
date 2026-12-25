using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ReductionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Reductions";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-agent reduction.",
        H("Four-agent reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-reductions"),
                DeclarationHandle.Create(Module + ".exact_stage_star"),
                H("Four-agent reduction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Existence of a complete EF2X allocation for every instance with one to four agents and nonnegative additive valuations is equivalent to existence in the following restricted configurations. There are four agents and more than ten goods. Every item has positive value to every agent, and each agent assigns distinct values to distinct bundles. The compatible partition reaches the extremal bound. For the fourth bundle's supporter, that bundle's one-deletion value is maximal among the four bundles and exceeds the full values of the first two."))),
                DescribeRole.Theorem))));
}

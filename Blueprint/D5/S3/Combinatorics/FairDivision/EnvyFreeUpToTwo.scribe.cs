using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision;

internal sealed class EnvyFreeUpToTwoDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every instance of up to four agents with nonnegative additive valuations has a complete EF2X allocation.",
        H("Envy-free allocation up to any two goods"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("up-to-two-goods-existence"),
                DeclarationHandle.Create(Module + ".exists_ef2x"),
                H("Existence for one through four agents"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For one to four agents and any finite set of goods, each good is assigned to exactly one agent. Valuations are nonnegative and additive, including zero values.")),
                    Paragraph(Text("For each ordered pair of agents, remove any set of two goods from the second agent's assigned bundle, or the entire bundle if it contains fewer than two. The first agent values her full bundle at least as much as the remaining goods in the second bundle, using her own additive valuation on both.")),
                    Paragraph(Text("The additive proof uses a finite extremum of two unassigned bundle values. Normalized exchanges preserve the supported bundles. A second extremum on the size of one bundle forces a transfer, after which Hall matching or threshold bisection completes the argument."))),
                DescribeRole.Theorem))));
}

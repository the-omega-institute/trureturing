using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ReductionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Reductions";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-agent reduction.",
        H("Four-agent reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-reductions"),
                DeclarationHandle.Create(Module + ".exact_stage_star"),
                H("Four-agent reduction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("It suffices to complete the remaining four-agent configurations. Each good has positive singleton value and each agent gives distinct values to different bundles. The designated fourth bundle is best after one deletion for its holder."))),
                DescribeRole.Theorem))));
}

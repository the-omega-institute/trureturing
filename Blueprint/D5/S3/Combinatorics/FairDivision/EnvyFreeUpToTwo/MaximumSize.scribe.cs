using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class MaximumSizeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Largest supported bundle.",
        H("Largest supported bundle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-maximumsize"),
                DeclarationHandle.Create(Module + ".low_support_common"),
                H("Largest supported bundle"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume no complete EF2X allocation exists and that each agent has positive item values and distinct values for distinct bundles. Start at the extremal bound with an ordered StageStar configuration. The third bundle has maximum cardinality among LargeLast configurations and its one-deletion value is at most the first bundle's full value for the third bundle's supporter. Both supporters weakly prefer the fourth bundle to the third after two deletions and strictly prefer it to either of the first two full bundles. For the fourth bundle's supporter, inserting one of its cheapest goods into the third bundle makes that enlarged bundle's one-deletion value strictly greater than the fourth bundle's original one-deletion value."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ExtremalConfigurationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExtremalConfigurations";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Supported bundles at a finite extremum.",
        H("Supported bundles at a finite extremum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-extremalconfigurations"),
                DeclarationHandle.Create(Module + ".first_stage"),
                H("Supported bundles at a finite extremum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Consider four agents and at least four goods, with positive item values and distinct bundle values for the designated evaluator. Maximize that evaluator's minimum value among the unassigned bundles over the compatible configurations. Either there is a complete EF2X allocation, or there is a complete partition with two distinct other agents supporting the third and fourth bundles up to any one deletion. The evaluator supports both first bundles up to any one deletion, values the first at the global maximum, and values the second strictly above it."))),
                DescribeRole.Theorem))));
}

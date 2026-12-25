using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ExtremalConfigurationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExtremalConfigurations";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Supported bundles at a finite extremum.",
        H("Supported bundles at a finite extremum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-extremalconfigurations"),
                DeclarationHandle.Create(Module + ".first_stage"),
                H("Supported bundles at a finite extremum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Maximize the least valuation of the undesignated bundles. Either a complete allocation is already available or a complete partition has two supported bundles and two bundles supported by the same evaluator."))),
                DescribeRole.Theorem))));
}

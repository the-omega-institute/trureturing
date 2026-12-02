using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class ExtensionCoverageDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/ExtensionCoverage";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coverage of compatible row types", H("Coverage of compatible row types"), Blocks(
            Describe.Lean(DescribeId.Create("extensioncoverage-covers-extensions-sound"),
                DeclarationHandle.Create(Module + ".covers_extensions_sound"), H("covers_extensions_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("If the finite extension check succeeds, every compatible type set containing the mandatory core types is contained in a listed extension."))), DescribeRole.Theorem))));
}

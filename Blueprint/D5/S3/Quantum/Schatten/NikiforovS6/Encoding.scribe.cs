using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class EncodingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Encoding";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite encodings of normalized sign data", H("Finite encodings of normalized sign data"), Blocks(
            Describe.Lean(DescribeId.Create("encoding-exists-core-code"),
                DeclarationHandle.Create(Module + ".exists_core_code"), H("exists_core_code"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every normalized symmetric sign core has a 15-bit encoding."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-exists-type-code"),
                DeclarationHandle.Create(Module + ".exists_type_code"), H("exists_type_code"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A row whose first entry is one is encoded by its five remaining signs."))), DescribeRole.Theorem))));
}

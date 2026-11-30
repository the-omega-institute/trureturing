using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class PivotCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/PivotCertificate";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inertia certificates for integer cores", H("Inertia certificates for integer cores"), Blocks(
            Describe.Lean(DescribeId.Create("pivotcertificate-pivot-signature-sound"),
                DeclarationHandle.Create(Module + ".pivot_signature_sound"), H("pivot_signature_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The checked integer pivots give the difference between the positive and negative inertia indices."))), DescribeRole.Theorem))));
}

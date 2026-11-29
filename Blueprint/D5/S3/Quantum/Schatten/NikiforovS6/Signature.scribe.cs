using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class SignatureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Signature";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Diagonal signs and the core signature", H("Diagonal signs and the core signature"), Blocks(
            Describe.Lean(DescribeId.Create("signature-principal-core-signature"),
                DeclarationHandle.Create(Module + ".principal_core_signature"), H("principal_core_signature"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Reconstruction from an invertible principal core preserves the nonzero inertia of the full matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signature-flat-signature-zero"),
                DeclarationHandle.Create(Module + ".flat_signature_zero"), H("flat_signature_zero"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("For a real symmetric matrix with trace zero and equal nonzero singular values, the positive and negative inertia counts are equal."))), DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class PrincipalCoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/PrincipalCore";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reconstruction from principal columns", H("Reconstruction from principal columns"), Blocks(
            Describe.Lean(DescribeId.Create("principalcore-exists-principal-core-containing"),
                DeclarationHandle.Create(Module + ".exists_principal_core_containing"), H("exists_principal_core_containing"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("For a symmetric matrix over a field, a specified nonzero column belongs to an invertible principal block of size equal to the rank. Its full selected columns give the Schur reconstruction."))), DescribeRole.Theorem))));
}

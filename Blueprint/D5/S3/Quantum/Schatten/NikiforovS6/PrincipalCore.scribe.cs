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
                Blocks(Paragraph(Text("A nonzero diagonal index lies in an invertible principal block with size equal to the rank."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("principalcore-principal-core-gram-identity"),
                DeclarationHandle.Create(Module + ".principal_core_gram_identity"), H("principal_core_gram_identity"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The selected columns and the inverse principal block reconstruct the symmetric matrix."))), DescribeRole.Theorem))));
}

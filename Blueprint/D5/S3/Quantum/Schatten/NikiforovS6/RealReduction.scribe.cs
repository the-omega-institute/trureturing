using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class RealReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/RealReduction";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real matrices give finite weight models", H("Real matrices give finite weight models"), Blocks(
            Describe.Lean(DescribeId.Create("realreduction-weight-model-from-matrix"),
                DeclarationHandle.Create(Module + ".weight_model_from_matrix"), H("weight_model_from_matrix"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("An actual normalized flat rank-six sign matrix with an eligible core gives the frequencies, sign masses, compatibility and semidefinite constraints used by the checker."))), DescribeRole.Theorem))));
}

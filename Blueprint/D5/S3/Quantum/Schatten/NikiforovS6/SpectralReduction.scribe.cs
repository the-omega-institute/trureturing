using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class SpectralReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectrum of a symmetric rank-six sign matrix", H("Spectrum of a symmetric rank-six sign matrix"), Blocks(
            Describe.Lean(DescribeId.Create("spectralreduction-rank-six-spectral-reduction"),
                DeclarationHandle.Create(Module + ".rank_six_spectral_reduction"), H("rank_six_spectral_reduction"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("For a real symmetric sign matrix A of order n and rank six with equal nonzero singular values, the common value is n divided by the square root of six, the trace is zero, and A cubed equals n squared divided by six times A."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectralreduction-flat-spectrum-psd"),
                DeclarationHandle.Create(Module + ".flat_spectrum_psd"), H("flat_spectrum_psd"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The flat spectrum gives positive semidefinite inequalities used in the frequency obstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectralreduction-eigenvalues-of-flat-singular-values"),
                DeclarationHandle.Create(Module + ".eigenvalues_of_flat_singular_values"), H("eigenvalues_of_flat_singular_values"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A real symmetric matrix whose Gram singular values are zero or s has each eigenvalue equal to zero, s or −s."))), DescribeRole.Theorem))));
}

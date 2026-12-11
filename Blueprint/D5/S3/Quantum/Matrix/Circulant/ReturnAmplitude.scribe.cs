using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Circulant;

internal sealed class ReturnAmplitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Diagonal entries of circulant matrix exponentials",
        H("Diagonal entries of circulant matrix exponentials"),
        Blocks(
            Describe.Lean(DescribeId.Create("exp-diagonal-entry"), DeclarationHandle.Create(Prefix + "exp_diagonal_entry"),
                H("exp diagonal entry"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive n, a complex row b indexed by the residues modulo n, a complex scalar c and any residue u, the u,u entry of exp(c times circulant(b)) equals the sum of exp(c times the Fourier transform of b at j) over all residues j, divided by n. The proof uses unitarity and the circulant spectral identity, then the squared modulus 1/n of each entry of the normalized Fourier matrix."))), DescribeRole.Theorem)), []));
}

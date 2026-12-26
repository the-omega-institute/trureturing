using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class KramersSharedVertexObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three permuted shared quaternionic Fourier vertices are incompatible with the two literal cyclic autocorrelations.",
        H("Kramers shared-vertex obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("kramers-no-permuted-shared-vertices"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction.no_permuted_shared_vertices"),
                H("Permuted shared quaternionic Fourier vertices contradict flatness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the protected actual quaternion matrix embedding. The three sector transfers obey the left and right diagonal character transport laws, the two column lists are permutations, and both top-row components are nonzero. "
                    + "The finite order-three permutation dichotomy makes either the difference or the sum of the two character exponents constant. The corresponding literal cyclic complex autocorrelation cannot vanish, giving a contradiction. "
                    + "The rank-two physical alignment argument supplies the permutation and nonzero-component hypotheses separately; the native statement does not claim unrestricted antiunitary or MUB6 closure."))), DescribeRole.Theorem))));
}

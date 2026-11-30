using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9TransverseEigenSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exterior cancellation is detected by inclusion-minimal Huang eigenvector supports.",
        H("Minimal transverse Huang eigenvector supports"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-transverse-minimal-eigen-support"),
                DeclarationHandle.Create(Module + ".exists_minimal_eigen_support"),
                H("Every occupied bank has an inclusion-minimal eigenvector witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The signed adjacency of the transverse four-cube squares to one over the field of three elements. An exterior row witness and its image are supported on the same allowed set. Their sum is fixed by adjacency, and the difference becomes fixed after multiplication by the parity sign. At least one of these two fixed vectors detects the prescribed bank.")),
                    Paragraph(Text("Choose a witness of least support size at that bank. If a smaller nonzero eigenvector is supported within it and misses the prescribed bank, subtraction of a scalar multiple cancels a shared nonzero coordinate while preserving the value at the prescribed bank. This contradicts the least support choice.")),
                    Paragraph(Text("Thus a transverse mask passes the exterior row test exactly when it is a union of inclusion-minimal eigenvector supports. Cube symmetries act on these supports, allowing one support per orbit to specify a complete catalogue. This reduction applies to the five-free-axis branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}

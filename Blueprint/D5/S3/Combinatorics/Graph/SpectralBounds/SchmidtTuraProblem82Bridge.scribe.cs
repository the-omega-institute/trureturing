using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class SchmidtTuraProblem82BridgeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/schmidttura2026thresholdinertia");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signature boxes give upper bounds on the strictly positive distance spectrum.",
        H("Signature boxes and distance inertia"),
        Blocks(
            Describe.Lean(DescribeId.Create("signature-dual"),
                DeclarationHandle.Create(Prefix + "signatureDual"), H("Dual matrix at zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Subtract two from each original endpoint size. The only nonzero off-diagonal entries are the couplings √2 between consecutive original cells."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("masked-positive-index"),
                DeclarationHandle.Create(Prefix + "sigPos_masked_eq_principal"), H("Padding the principal matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Keep the bounded coordinates at their finite box tops in the original order and put zero rows and columns at all unbounded coordinates. Restriction and extension by zero give the same strictly positive index for the padded and principal forms, including when the principal form is singular."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-certificate-criterion"),
                DeclarationHandle.Create(Prefix + "graph_positiveCount_ge_two_iff_of_signature_certificates"),
                H("A uniform criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a graph with k levels and the surjective alternating cell representation, the existing graph-to-dual theorem gives the dual positive index as the distance positive count plus k − 1. Each generator must have dual positive index at least k + 1. Each box must have finite principal positive index plus the number of unbounded coordinates at most k. Every positive signature above none of the generators must lie in at least one such box.")),
                    Paragraph(Text("Increasing coordinates adds a nonnegative diagonal form. Inside a box, intersect a positive subspace with the vectors vanishing at the unbounded coordinates. Its dimension decreases by at most the number of those coordinates. The remaining form is bounded above by the finite principal form at the box top. These two bounds give at least two strictly positive distance eigenvalues exactly when the signature dominates a generator."))),
                DescribeRole.Theorem))));
}

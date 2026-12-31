using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class LocalMarginalGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry.";

    private static DocumentBlock Theorem(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native complex-matrix commutator mass, conjugate Hilbert-Schmidt cancellation, and exact graph-projection attenuation for contextual unbiased marginal witnesses.",
        H("Exact local marginal geometry of the selected-parent hierarchy"),
        Blocks(
            Paragraph(Text("The analytic all-level local-functional upper bound for three measurements in Designolle and Farkas, arXiv:2609.20728v1, uses a doubled conjugate Hilbert-Schmidt pair and a graph projection. This module verifies the actual finite complex-matrix overlap, commutator mass and graph-compression identities, including the precise attenuation two over the number of outcomes. The full local positivity/gluing construction and the uniform separation from physical incompatibility remain in the accompanying independently reviewed written proof and exact certificate.")),
            Theorem("pair-projection-overlap-trace", "trace_projection_overlap", "The projection sandwich determines the overlap trace",
                "Cyclic trace and idempotence identify the two-factor trace with the trace of the prescribed sandwich, and unit trace gives the overlap scalar."),
            Theorem("pair-commutator-gram-trace", "commutator_gram_trace", "Actual mutually unbiased projection commutator Gram trace",
                "Expand the true conjugate-transpose commutator Gram. The four products reduce through the two sandwich relations and idempotence, giving twice the overlap minus twice its square."),
            Theorem("normalized-half-commutator-mum-mass", "halfCommutatorMass_mum", "Normalized Hilbert-Schmidt mass of the actual half-commutator",
                "The literal half scaling and trace normalization by the Hilbert dimension produce the exact mass (n-1)/(2 n cubed)."),
            Theorem("doubled-conjugate-hilbert-schmidt-cancellation", "conjugate_pair_inner_zero", "Hermitian/skew-Hermitian conjugate-pair traces cancel",
                "Conjugating the actual Hilbert-Schmidt trace reverses factors and changes its sign. Adding the conjugate copy annihilates this inner product exactly."),
            Theorem("graph-projection-is-hermitian", "graphProjection_hermitian", "The actual doubled graph matrix is Hermitian",
                "Each diagonal block is a real multiple of the Hermitian supported projection, and the off-diagonal blocks are equal real multiples."),
            Theorem("graph-projection-is-idempotent", "graphProjection_idempotent", "The actual doubled graph matrix is a projection",
                "Literal block matrix multiplication and the scalar cross-coefficient identity reduce the square of the matrix to itself."),
            Theorem("graph-gram-first-copy-compression", "graphProjection_gram_compression", "First-copy compression of the actual graph Gram",
                "Since the doubled graph is Hermitian and idempotent, its Gram is itself and the first-copy block is exactly the attenuation scalar times the supported projection."),
            Theorem("supported-vector-gram-attenuation", "graphProjection_supported_gram", "Graph attenuation holds on the actual supported vector matrices",
                "For a matrix of vectors supported by the original projection, conjugate and compress the graph Gram; their full pairwise Gram scales by the exact attenuation."),
            Theorem("literal-outcome-graph-projection", "outcomeGraphProjection_exact", "The literal outcome-number graph is Hermitian idempotent with exact Gram compression",
                "For n at least two, attenuation two over n lies in the unit interval. The real square-root cross coefficient satisfies the required quadratic relation, making the specified doubled graph a true projection."),
            Theorem("reference-cyclic-overlap-imaginary-square", "referenceBargmann_im_sq", "The literal reference cyclic overlap has the exact imaginary square",
                "Square the positive radical coordinate and divide by the fourth power of the outcome count."),
            Theorem("attenuated-pair-matches-reference", "attenuated_mum_matches_reference", "Actual MUM half-commutator attenuation equals reference imaginary square",
                "The real attenuation two over n cancels the factor two in the exact Hilbert-Schmidt mass, matching the reference selected triple's cyclic-overlap imaginary square.")
        )));
}

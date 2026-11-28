using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class PositiveGramSampleRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/PositiveGramSampleRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive definite matrices can share trace, determinant and one resolvent trace while having different inverse traces.",
        H("A blind sample of a positive spectral Gram"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-gram-one-sample-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("A proposed scalar reconstruction criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any two real three-by-three positive definite matrices A and B, the proposed criterion assumes equal traces, equal determinants, and equal traces of the inverses after adding three halves times the identity. " +
                    "It asserts that the traces of the unshifted inverses must then be equal. The inverse is the ordinary nonsingular matrix inverse; positive definiteness makes both unshifted matrices invertible."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("positive-gram-one-sample-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Two positive spectra refute the criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take A diagonal with entries one, six, six, and B diagonal with entries two, two, nine. Both matrices are positive definite, with trace thirteen and determinant thirty-six. " +
                    "At shift three halves both resolvent traces equal two thirds. Their inverse traces are four thirds and ten ninths, respectively, separated by two ninths. " +
                    "Each matrix is a Hilbert Gram: its positive diagonal square root is a factor. Repeated eigenvalues are allowed by the proposed criterion."))),
                DescribeRole.Theorem),
            H("Why this shift loses the missing coefficient"),
            Paragraph(Text(
                "For a triple of spectral values let S be their sum, P their product and q the sum of the three pairwise products. The shifted determinant is the cubic with coefficients one, S, q and P, in descending order. " +
                "The resolvent trace is its logarithmic derivative at every regular shift a. For two triples sharing S and P, subtraction factors into q minus the other middle coefficient, times P minus S times a squared minus twice a cubed, divided by the two shifted determinants. " +
                "Thus the sampled traces are equal exactly when the middle coefficients agree or P equals S times a squared plus twice a cubed. This equivalence holds over any field whenever both shifted determinants are nonzero. " +
                "The two displayed positive spectra have middle coefficients forty-eight and forty; at a equal to three halves the second alternative holds. The proof of their common matrix reading uses this general classification.")),
            H("The arithmetic information still required"),
            Paragraph(Text(
                "A theta-lift Gram must retain the original Hermitian metrics and all normalization factors. Positivity, a determinant and the listed scalar samples alone cannot identify its full spectral divisor. " +
                "If a theta adjoint identity writes the Gram as kappa times a Rallis operator R, with kappa a nonzero complex scalar, the positive matrix is the full scaled operator. Its resolvent trace at a is the trace of (kappa R + a I) inverse. " +
                "This equals the reciprocal of kappa times the trace of (R + (a/kappa) I) inverse, whenever these resolvents exist. A positive real shift of the Gram can therefore become a complex shift of R. A positive-real normalization requires a separate sign statement. " +
                "The counterexample grants an extra trace and an actual resolvent sample in addition to the positive determinant. It concerns sufficiency of those readings for abstract positive matrices; it does not assert that either matrix is an arithmetic theta lift, refute the full Rallis operator identity, or identify a determinant with completed zeta. " +
                "An independent arithmetic construction and an identity controlling the spectral function remain separate obligations.")))));
}

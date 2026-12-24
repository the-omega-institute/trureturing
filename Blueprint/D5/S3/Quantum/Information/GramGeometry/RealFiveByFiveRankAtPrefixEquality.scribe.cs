using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveRankAtPrefixEqualityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among real positive semidefinite Grams on ℝ⁵ ⊗ ℝ⁵ with the unit product cap and leading-five sum 19, " +
        "the greatest attained rank is eight.",
        H("Maximum Gram rank at leading-five equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-five-by-five-greatest-rank-at-prefix-equality"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRankAtPrefixEquality." +
                    "raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality"),
                H("The maximum rank is eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let G be a real positive semidefinite matrix on ℝ⁵ ⊗ ℝ⁵. For every x, y in ℝ⁵, " +
                        "assume its quadratic form on x ⊗ y is at most ‖x‖² ‖y‖². If the five largest " +
                        "eigenvalues of G, counted with multiplicity, sum to 19, then the rank of the " +
                        "full 25 × 25 matrix G is at most eight. The octonion witness attains this bound.")),
                    Paragraph(Text(
                        "The sharp leading-five equality profile gives the first two eigenvalues as 5 and 4. " +
                        "In a spectral Gram factorization G = FᵀF, these are the squared Frobenius norms of " +
                        "the first two rows of F reshaped as 5 × 5 matrices. The product cap makes each " +
                        "such matrix a contraction. The first is orthogonal, so a local coordinate change " +
                        "makes it the identity. Saturation on pairs of equal vectors forces every other " +
                        "matrix to be skew-symmetric. The second matrix is skew-symmetric in odd dimension, " +
                        "so one singular value vanishes. Its squared Frobenius norm of 4 forces the other " +
                        "four singular values to be one. It acts as an orthogonal complex structure J on " +
                        "the orthogonal complement of its kernel.")),
                    Paragraph(Text(
                        "In these orthogonal coordinates, the second matrix saturates the cap on pairs " +
                        "(Ju, u) in the four-dimensional subspace. The remaining bilinear forms vanish " +
                        "on these pairs. Polarization then forces each remaining matrix's compression " +
                        "to that subspace to anticommute with J. A skew-symmetric anticommuting block has " +
                        "two free coordinates, and the skew entries linking the subspace to the kernel " +
                        "contribute four more. Adding the first two matrices bounds the row-span dimension " +
                        "by eight. Orthogonal changes preserve rank, and FᵀF has the same rank as F."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octonion-five-by-five-rank-eight-attainment"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRankAtPrefixEquality." +
                    "octonion_five_by_five_rank_eight_attainment"),
                H("The octonion compression attains rank eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "There exists a real positive semidefinite matrix G on ℝ⁵ ⊗ ℝ⁵ whose quadratic " +
                        "form on every x ⊗ y equals ‖x‖² ‖y‖², whose five largest eigenvalues sum to 19, " +
                        "and whose rank is eight.")),
                    Paragraph(Text(
                        "Take the normalized octonion compression B from the sharp flat product purity " +
                        "theorem and set G = 25B. Scaling gives the exact product readings. The equality " +
                        "spectrum of G has positive eigenvalues 5, 4, 4, 4, 2, 2, 2, 2 and seventeen " +
                        "zeros. The first five values sum to 19 and the eight positive values give the rank."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.RootSystem;

internal sealed class ExceptionalEightMomentsDocument : IScribeDocumentDefinition
{
    private const string MomentPrefix = "D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polarized root moments and matrix contractions for the E8 root system.",
        H("E8 root moments and contraction energies"),
        Blocks(
            Paragraph(Text("The existing doubled integral E8 enumeration realizes the 240 norm-two roots in eight-dimensional Euclidean space. The second and fourth coordinate tensors give multilinear identities for arbitrary real vectors and exact matrix trace formulas.")),
            MomentEntry("e8-second-root-moment", "root_second_moment_polarized", "Bilinear root moment",
                "For arbitrary real ambient vectors u and v, the sum over all 240 roots of the products of the two inner products is 60 times the inner product of u with v."),
            MomentEntry("e8-fourth-root-moment", "root_fourth_moment_polarized", "Polarized fourth root moment",
                "For four arbitrary real ambient vectors, the sum of the products of their four root inner products is 12 times the sum of the three pairwise inner-product contractions. The diagonal specialization is 36 times the fourth power of the vector norm."),
            MomentEntry("e8-quadratic-mean", "root_quadratic_mean", "Trace from root quadratic values",
                "The root sum of the quadratic values of any real eight by eight matrix is 60 times its trace."),
            MomentEntry("e8-quadratic-bilinear", "root_quadratic_moment", "Bilinear matrix root moment",
                "For any two real matrices M and N, the sum of products of their root quadratic values is 12 times the sum of the product of their traces, their entrywise contraction, and the trace of their product."),
            MomentEntry("e8-quadratic-square", "root_quadratic_square_moment", "Second moment of a symmetric matrix",
                "For any symmetric real eight by eight matrix M, the root sum of squared quadratic values is 12 times the sum of the squared trace and twice tr(M*M)."),
            MomentEntry("e8-quadratic-variance", "root_quadratic_variance_eleven", "Centered contraction-energy variance",
                "When a symmetric operator M has trace 44, the root sum of squared deviations of its quadratic values from 11 equals 24 times the difference between tr(M*M) and 242. For an exterior four-form of squared norm 11 on an eight-dimensional Euclidean space the contraction Gram operator has trace 44. To apply the identity to a centered Q9 cut one must identify its sum-zero hyperplane and root set isometrically with the E8 model and verify the contraction correspondence. The theorem provides the matrix variance identity."))));

    private static DocumentBlock MomentEntry(string id, string declaration, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(MomentPrefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

}

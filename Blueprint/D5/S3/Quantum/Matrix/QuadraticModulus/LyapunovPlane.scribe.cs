using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class LyapunovPlaneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual faithful complementary modulus determines a positive Lyapunov price.",
        H("A faithful complementary trace identity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-positive-lyapunov-price"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/LyapunovPlane.exists_positive_lyapunov_price"),
                H("An actual positive solution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite complex square positive "
                    + "definite T and positive semidefinite D there exists a "
                    + "positive semidefinite Hermitian N with TN+NT=D. "
                    + "In T's actual orthonormal eigenbasis its entries are "
                    + "D_ij/(t_i+t_j). The denominators are strictly positive. "
                    + "For an eigenvector of that constructed N, the SAME "
                    + "equation and positivity of T and D show that its "
                    + "eigenvalue is nonnegative. Empty finite carriers are "
                    + "included. No separate positive factor is fitted."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-faithful-covariance-price-decomposition"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/LyapunovPlane.faithful_covariance_price_decomposition"),
                H("The same noncommuting square difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix all block data h,B,F,W0, full price "
                    + "D and full tests E. Suppose the actual Q(A(W0)) is "
                    + "diag(mu,T), T is positive definite, D's complementary "
                    + "block is positive semidefinite, and T squared minus "
                    + "U squared equals F F*. Construct positive N with "
                    + "TN+NT equal to that SAME complementary price. Then "
                    + "the evaluated covariance price equals the full plane "
                    + "trace Tr(Dperp U)-sum Tr(Eperp_a B_a), taking real "
                    + "parts, plus mu times the scalar price, minus the "
                    + "scalar test pairing, plus Re Tr(N(T-U)^2), plus "
                    + "Re Tr(N F F*), minus twice the evaluated covariance "
                    + "support radical for the SAME actual coupling. The "
                    + "order of every noncommuting product is retained. "
                    + "This exact identity supplies no uniform sign of the "
                    + "covariance price and makes no faithful assertion "
                    + "about a singular complementary T."))), DescribeRole.Theorem))));
}

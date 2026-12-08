using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class SignedSquareLossDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact price retains the actual signed remainder and the PLUS square loss.",
        H("A full signed plane contribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-signed-plus-square-price"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/SignedSquareLoss.signed_plus_square_price"),
                H("Actual supported square completion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let P be any positive semidefinite complex "
                    + "square matrix and H two actual Hermitian matrices "
                    + "with sum H_a squared equal to P squared. Fix full "
                    + "complex vectors x and y_a and any real c. Put "
                    + "E_a=Herm(x y_a*) and "
                    + "D=((1+c)x x*+sum y_a y_a*)/2. Define "
                    + "R=sum H_a Pdagger H_a-P using the genuine supported "
                    + "inverse. Let K be the sum of the squared Hilbert "
                    + "norms of Pdaggerhalf H_a x minus Phalf y_a. "
                    + "Then twice the full price Tr(DP)-sum Tr(E_a H_a), "
                    + "taking real parts, equals K PLUS Re(x*(cP-R)x). "
                    + "The half powers are spectral on the SAME P and "
                    + "zero on its kernel. Both kernelcross conditions "
                    + "come from the actual square equation. The full "
                    + "complex overlaps and both output directions remain "
                    + "in K, which is nonnegative. At c=1/4 this is the "
                    + "specified-support signed price identity."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-faithful-signed-covariance-price"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/SignedSquareLoss.faithful_signed_covariance_price"),
                H("The actual plane uses its own inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix real h, Hermitian complementary B, "
                    + "actual factors F,W0, real mu, and positive definite "
                    + "T. Assume the original Q is diag(mu,T), and "
                    + "T squared minus U squared equals F F*=W0 W0*, "
                    + "and W0 satisfies the full complex cancellation. "
                    + "Here U=sqrt(sum B_a squared). Choose full x,y and c at "
                    + "least minus one, with the SAME D,E just defined. "
                    + "Construct a positive Hermitian N with TN+NT=Dperp. "
                    + "The evaluated covariance price equals one half "
                    + "of the FULL signed PLUS-square expression of the "
                    + "actual zero-scalar, zero-coupling plane original, "
                    + "using that plane's OWN Q and supported inverse, "
                    + "plus mu times the scalar price, minus the scalar "
                    + "test pairing, plus Re Tr(N(T-U)^2), plus "
                    + "Re Tr(N F F*), minus twice the SAME evaluated "
                    + "coupling support radical. This identity retains "
                    + "all terms and makes no global sign claim. The "
                    + "plane itself may be singular or zero; only the "
                    + "complementary T used for N is required faithful. "
                    + "For that VERY SAME N,h,B,F,W0 and test coupling, "
                    + "the mass-sphere price, with its original modulus "
                    + "trace and diagonal pairing retained and its actual "
                    + "quadratic N-energy subtracted, is at most this "
                    + "evaluated covariance price. The physical covariance "
                    + "attainer supplies this comparison, without independently "
                    + "attaining any marginal term."))), DescribeRole.Theorem))));
}

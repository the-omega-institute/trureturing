using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class RectangularSchattenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every actual complex rectangular matrix has a same-exponent trace-dual normer.",
        H("Full rectangular Schatten tests"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-rectangular-finite-normer"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/RectangularSchatten.exists_finite_normer"),
                H("All finite real exponents, including one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let M and N be arbitrary finite index types, "
                    + "Z any complex M-by-N matrix and p any real number at least one. "
                    + "Write PZ=sqrt(Z* Z). There exists a complex M-by-N test Y. "
                    + "Its dual quantity is the operator norm of Y when p=1, and "
                    + "the Schatten p/(p-1) quantity of sqrt(Y* Y) when p>1. "
                    + "That dual quantity is at most one. For EVERY complex "
                    + "M-by-N matrix X, Re Tr(Y* X) is at most the Schatten "
                    + "p quantity of sqrt(X* X). The SAME Y attains equality "
                    + "at Z. If Z is nonzero its dual quantity is exactly one. "
                    + "For the zero input the zero test suffices. The construction "
                    + "uses the actual spectral coefficients of PZ, zero on "
                    + "its kernel, and a genuine equal-Gram unitary on the full "
                    + "zero-padded carrier. There is no restriction on either "
                    + "rectangular dimension, rank, singular-value multiplicity "
                    + "or complex phase."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-rectangular-operator-normer"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/RectangularSchatten.exists_operator_normer"),
                H("The direct operator endpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite complex rectangular Z there "
                    + "exists a same-shaped Y with trace norm of sqrt(Y* Y) at "
                    + "most one, Re Tr(Y* X) at most the operator norm of X for "
                    + "every same-shaped complex X, and Re Tr(Y* Z) equal to "
                    + "the operator norm of Z. The trace dual quantity is one "
                    + "for nonzero Z. A maximal positive spectral direction "
                    + "of the SAME PZ gives the test; repeated maximal values "
                    + "are allowed. The zero branch uses Y=0. This endpoint "
                    + "does not substitute infinity into a finite-exponent "
                    + "product inequality."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-full-stack-modulus"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/RectangularSchatten.stackMap_modulus"),
                H("The actual Cartesian stack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any complex square matrix A, stack its "
                    + "actual Hermitian real and imaginary components in TWO "
                    + "full sets of rows. This map is real linear. Its right "
                    + "modulus sqrt(stack(A)* stack(A)) equals the actual "
                    + "quadratic modulus Q(A)=sqrt((A* A+A A*)/2). "
                    + "Every row is retained; singular and nonnormal originals "
                    + "are included. The finite positive-exponent Schatten "
                    + "quantity of the padded stack equals the SAME-exponent "
                    + "quantity of Q(A), and the full rectangular operator "
                    + "norm equals the operator norm of Q(A)."))), DescribeRole.Theorem))));
}

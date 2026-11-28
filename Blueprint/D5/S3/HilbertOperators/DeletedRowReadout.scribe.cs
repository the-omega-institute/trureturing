using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class DeletedRowReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/DeletedRowReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The boundary amplitude at a blind point inherits its derivative from a deleted-row residual.",
        H("Boundary readout at a blind point"),
        Blocks(Describe.Lean(
            DescribeId.Create("readout-derivative-and-positive-determinant-factor"),
            DeclarationHandle.Create(Owner + ".hasFDerivAt_readout_with_positive_det_factor"),
            H("The positive coefficient in the boundary-readout Jacobian"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the real parameter plane be represented by ℂ and let z be the base point. "
                    + "In a complex inner-product space take a fixed trial vector v and a nonzero "
                    + "observation vector e orthogonal to v. Near z the operator A(x) is symmetric, "
                    + "the unit vector u(x) is an eigenvector with real eigenvalue a(x), "
                    + "and A(x)v = p(x)e. Write P(x) for the projection onto u(x). "
                    + "Assume R(x) is a left inverse of A(x)+P(x) near z and a right inverse at z.")),
                Paragraph(Text(
                    "Assume u(z)=v, both u and R are continuous at z, p has real Fréchet "
                    + "derivative D at z, and A(z)+P(z) has strictly positive real quadratic form "
                    + "on nonzero vectors. Then the diagonal coefficient ⟨e,R(z)e⟩ is real and "
                    + "strictly positive. Writing it as G, the derivative of f(x)=⟨e,u(x)⟩ is "
                    + "−G D. The absolute real determinant of this derivative is G² times "
                    + "the absolute real determinant of D.")),
                Paragraph(Text(
                    "Apply the inverse to the projected trial residual. The scalar identity is "
                    + "⟨u,v⟩f = −p⟨e,R(I−P)e⟩. The overlap tends to one at z and p(z)=0, "
                    + "so continuity of the coefficient gives the stated derivative. The positive "
                    + "quadratic form evaluated on R(z)e gives the sign of G.")),
                Paragraph(Text(
                    "The result applies to the local readout once the spectral hypotheses are "
                    + "verified. The global list of blind points and its relation to zeta ordinates "
                    + "require their own inputs."))),
            DescribeRole.Theorem))));
}

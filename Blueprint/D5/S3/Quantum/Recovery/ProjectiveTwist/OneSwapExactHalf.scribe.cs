using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class OneSwapExactHalfDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact-half one-swap polynomial exclusion",
        H("The exact-half one-swap polynomial exclusion"), Blocks(
            Describe.Lean(DescribeId.Create("rt-one-swap-exact-half-no-common-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common"),
                H("The residual exact-half equations have no common physical-range root"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A literal Bezout combination eliminates the pivot coordinate. Its remaining real factor expands into two nonnegative squares and a positive constant, hence the two specified polynomials do not vanish together for s greater than one quarter. The physical gauge derivation of those polynomials and the complete one-swap assembly are written separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-one-swap-discriminant-square-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.square_coefficient_forces_factor"),
                H("The square discriminant coefficients force a nonzero factor relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Compare the literal constant, linear, quadratic and quartic coefficients. Nonzero constant and residual terms exclude one sign of the squared comparison, leaving the required product relation."))), DescribeRole.Theorem))));
}

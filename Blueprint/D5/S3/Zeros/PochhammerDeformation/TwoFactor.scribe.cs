using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.PochhammerDeformation;

internal sealed class TwoFactorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/PochhammerDeformation/TwoFactor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-factor Pochhammer Root Preservation",
        H("Two-factor Pochhammer Root Preservation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twofactor-l-op-mul-preserves-unit-interval"),
                DeclarationHandle.Create(Prefix + "lOp_mul_preserves_unit_interval"),
                H("Vishnyakova Open Problem 1.9"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every a>0 and nonzero real polynomials f and g with transformed zeros in [-1,0], the transform of f*g is nonzero and all its complex roots lie in the same interval. At any point outside the interval a common square-root scale puts the reciprocal differences from all roots of both factors in the open right half-plane. The weighted derivative product identity, negative kernel roots and polarization exclude a zero there. Both endpoints and nonzero constants are included. This is Open Problem 1.9 of arXiv:2608.03723v1 with the operator of Definition 1.4."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("vishnyakova-2026-open-problem-1-9"),
                    ResolutionKind.Proved)))));
}

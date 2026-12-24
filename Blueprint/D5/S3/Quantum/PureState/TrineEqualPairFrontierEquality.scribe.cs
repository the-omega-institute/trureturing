using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrineEqualPairFrontierEqualityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/TrineEqualPairFrontierEquality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At each greatest common success probability, the even and odd coordinate blocks yield unique Grams and exact ranks.",
        H("Rigidity along the equal-pair trine frontier"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("equal-pair-success-maximum-rigidity"),
                DeclarationHandle.Create(Module + "equal_pair_success_maximum_rigidity"),
                H("The complex Gram pair attaining the upper boundary is unique"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a primitive cube root, a label order and a designated success probability p. "
                        + "At the greatest common success probability q, set b = min(q, 6 − 8q) and "
                        + "a = √(p(q + b)/2). In the phase-adjusted coordinates the success Gram has "
                        + "diagonal (p,q,q) and off-diagonal entries (−a,−a,b). Eight times the "
                        + "residual Gram has diagonal (8(1−p),8(1−q),8(1−q)) and entries (2−a,2−a,2+b).")),
                    Paragraph(Text(
                        "For q < 6/7 maximality forces equality in the scalar feasibility bound. "
                        + "The residual radius is strictly increasing in the real part of the equal-label "
                        + "entry, so both compressed bounds force that real part to equal b. One Gram "
                        + "then kills the difference of the equal-label basis vectors. This fixes the "
                        + "entry to be real and makes the remaining two cross entries equal. The complex "
                        + "compression fixes the common entry to −a. When q = 6/7 the previous paired-label "
                        + "equality theorem supplies the plateau. The invertible phase adjustment gives uniqueness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equal-pair-success-maximum-ranks"),
                DeclarationHandle.Create(Module + "equal_pair_success_maximum_ranks"),
                H("The success and residual Gram ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In success and residual order the ranks are (1,2) at p = 0, "
                        + "(2,2) at 0 < p < 9/16, (2,1) at 9/16 ≤ p < 338/363, "
                        + "(1,1) at p = 338/363, and (1,2) at 338/363 < p ≤ 14/15.")),
                    Paragraph(Text(
                        "The normalized sum and difference of the equal-label coordinates give the even blocks "
                        + "and the antisymmetric entries q−b and 6−8q−b. The even success block has "
                        + "rank one for positive p and vanishes at zero. The residual even determinant "
                        + "is zero on the curved branches and equals (128/7)(9/16−p) on the plateau "
                        + "for the scaled matrix. At the second junction both antisymmetric entries vanish."))),
                DescribeRole.Theorem))));
}

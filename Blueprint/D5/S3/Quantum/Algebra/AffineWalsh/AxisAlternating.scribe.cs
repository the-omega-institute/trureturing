using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisAlternatingDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine units on one digit form the alternating permutation group.",
        H("The one-axis affine unit group"),
        Blocks(Describe.Lean(
            DescribeId.Create("axis-affine-units-equal-even-permutations"),
            DeclarationHandle.Create(Gid + ".axisAffineUnits_eq_even"),
            H("Affine units are exactly the even permutations"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Use the same multiplication and addition tables as the affine operator. "
                + "A nonzero translation consists of two disjoint swaps. A nonzero scaling "
                + "has cube equal to the identity, so its sign also has cube one and must be one. "
                + "Their composition is even. Evaluation at zero and one recovers the two "
                + "coefficients, giving twelve distinct permutations. The alternating group "
                + "on four letters also has twelve elements, so every even permutation occurs."))),
            DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineGroupOrderDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The encoded affine action has a strict unit-group hierarchy and divides one reset wreath layer.",
        H("Unit groups and reset division of the encoded affine action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chapter-affine-divides-regular-reset-wreath"),
                DeclarationHandle.Create(Gid + ".chapterAffine_divides_regularResetWreath"),
                H("One regular reset wreath layer suffices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The quadratic field over the two-element field has digit order zero, one, omega, "
                    + "and one plus omega. The digit addition and multiplication tables agree with "
                    + "its field operations. Each encoded coordinate update is therefore the scalar "
                    + "affine endomorphism determined by its two coefficients. Componentwise "
                    + "composition transfers the three-axis product of the scalar division to the "
                    + "actual encoded affine monoid."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chapter-affine-not-aperiodic-divisor"),
                DeclarationHandle.Create(Gid + ".chapterAffine_not_aperiodic_divisor"),
                H("No aperiodic divisor realizes the full encoded affine monoid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The scalar translation by one is a nonidentity unit. Consecutive powers "
                    + "can never agree, by group cancellation. The same witness transfers to "
                    + "the encoded product. Eventual stabilization passes to submonoids and "
                    + "surjective homomorphic images, hence no aperiodic divisor realizes "
                    + "this action."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chapter-affine-unit-coordinates"),
                DeclarationHandle.Create(Gid + ".chapterAffineUnitCoordinates"),
                H("Unit coordinates of the encoded affine group"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Transport units through the encoded monoid equivalence. Units in the product "
                    + "are coordinatewise units, which are the invertible scalar affine maps."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("strict-affine-unit-hierarchy"),
                DeclarationHandle.Create(Gid + ".strict_affine_unit_hierarchy"),
                H("Three proper inclusions of finite affine unit groups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Pure scalar actions fix zero while a nonzero translation moves it. "
                    + "In the binary coordinates of one axis the shear fixes zero and one but moves omega, "
                    + "which a scalar affine map fixing those two points cannot do. "
                    + "On the six-bit space a shear between axes makes one output axis depend on another "
                    + "input axis, which cannot occur for a product of separate axis actions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-affine-order"),
                DeclarationHandle.Create(Gid + ".scalarAffineOrder"),
                H("Cardinality of scalar affine units"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A scalar affine unit is determined by its nonzero multiplier and its shift. "
                    + "Over a finite field with q elements the two choices give (q minus one) times q units."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-affine-order"),
                DeclarationHandle.Create(Gid + ".binaryAffineOrder"),
                H("Cardinality of binary affine units"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In n binary coordinates, an affine unit consists of an invertible linear map "
                    + "and an arbitrary translation. Its order is the general linear group order "
                    + "times two to the nth power. This formula applies to two and six coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-affine-endomorphism-order"),
                DeclarationHandle.Create(Gid + ".binaryAffineEndomorphismOrder"),
                H("Cardinality of binary affine endomorphisms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An arbitrary n by n binary matrix and n translation bits determine the map. "
                    + "The total therefore has exponent n squared plus n, giving 42 bits for six coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chapter-affine-unit-alternating"),
                DeclarationHandle.Create(Gid + ".chapterAffineUnitAlternating"),
                H("The encoded affine unit group is a product of three alternating groups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Transport the scalar-affine unit action through the original quadratic "
                    + "field digit equivalence. Its image is exactly the even permutations "
                    + "on the four digits by the one-axis affine permutation theorem. "
                    + "The field digit action is faithful, and the three axes compose independently."))),
                DescribeRole.Definition))));
}

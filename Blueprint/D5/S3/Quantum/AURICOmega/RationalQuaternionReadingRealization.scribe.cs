using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class RationalQuaternionReadingRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which complementary probe readings can an entire group realize?",
        H("Rational quaternion realization of three readings"),
        Blocks(Describe.Lean(DescribeId.Create("whole-group-reading-realization"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalQuaternionReadingRealization.exists_rational_group_kernel_with_readings"),
            H("Prescribed rational overlap and complementary probe readings"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let t and d be rational, with t nonnegative and d squared at most "
                    + "one minus t. There is a nonabelian group G, a rational kernel K on G, and "
                    + "two points y and z such that K(1, y) equals t, K(1, z) equals (1 + d)/2, "
                    + "and K(y, z) equals (1 − d)/2. The probe readings sum to one and differ "
                    + "by d. The same symmetric kernel takes values in [0, 1], takes the "
                    + "value one precisely on the diagonal, and attains zero. Both left and "
                    + "right translation preserve all readings. Every finite Gram form is "
                    + "nonnegative for weights in any linearly ordered field.")),
                Paragraph(Text("Choose positive rational parameters A and B in a quaternion algebra. "
                    + "The group consists of the rational elements of weighted square norm one. "
                    + "The kernel is half of one plus their weighted inner product. Multiplicativity "
                    + "of the norm gives both translation laws, and the finite Gram form is a sum "
                    + "of five weighted squares. The negative identity has zero reading against "
                    + "the identity. Explicit elements in the i and j directions do not commute.")),
                Paragraph(Text("Choose y with real component 2t − 1. For t below one, take the "
                    + "component of z along 1 − y to be d times (1 − y) divided by 2(1 − t). "
                    + "A perpendicular coordinate fills the remaining square norm "
                    + "1 − d²/(1 − t). The real component of z is d, which gives the two "
                    + "complementary readings. At t equal to one, d is zero. Take y to be the "
                    + "identity and z to be the unit imaginary quaternion j of square −1. "
                    + "Both readings then equal one half. The group and the kernel may depend on (t, d).")),
                Paragraph(Text("The range of K forces t to be nonnegative. For example, t = −1 and "
                    + "d = 0 satisfy the squared bound, but K(1, y) cannot be negative. The squared "
                    + "bound also cannot simply be dropped. For t = d = 1, separation forces y = 1, "
                    + "whereas the prescribed probe readings would assign both one and zero to "
                    + "K(1, z). This obstruction shows why the unrestricted assertion fails. "
                    + "For the weighted quaternion kernels the region is exact. The prescribed "
                    + "readings give N(1 − y) = 4(1 − t) and the inner product of 1 − y with z "
                    + "equals 2d. Expanding N(1 − y − 2d z) gives 4(1 − t − d²), which is "
                    + "nonnegative. The abstract group theorem gives existence throughout that region."))),
            DescribeRole.Theorem)),
        []));
}

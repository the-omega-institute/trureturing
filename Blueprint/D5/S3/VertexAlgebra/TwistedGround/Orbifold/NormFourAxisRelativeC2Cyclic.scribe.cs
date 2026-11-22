using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class NormFourAxisRelativeC2CyclicDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six indexed classes span the relative C2 image of a single axis cyclic span.",
        H("Six Relative Classes for One Axis"),
        Blocks(
            Paragraph(Text("Use lattice data with det(D.G) a unit and a fixed norm-four axis with "
                + "B(a,a) = 4 and s² = 1. Write X and Y for the induced L(−2) and L(−1) on the axis "
                + "relative quotient, and q for the projection.")),
            Describe.Lean(DescribeId.Create("axis-relative-c2-cyclic-span-six"),
                DeclarationHandle.Create(Prefix + "cyclic_image_span_six"),
                H("Cyclic span under a level-two relation on its generator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose an odd twisted state v obeys L(−1)²v = c L(−2)v "
                    + "for a complex scalar c. The image of its negative-mode cyclic span equals the span "
                    + "of XⁱYʲq(v) with i in {0, 1, 2} and j in {0, 1}. The two operators commute, "
                    + "X³ is zero and all modes of index at most −3 vanish. These identities and the relation "
                    + "on q(v) make the displayed span stable under all negative modes. Each listed class "
                    + "comes from a negative word."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("axis-relative-c2-highest-weight-level-two"),
                DeclarationHandle.Create(Prefix + "odd_highest_weight_level_two"),
                H("Level two for the two nonzero Ising weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume L(0)v = hv and L(n)v = 0 for all n > 0, with h = 1/2 "
                    + "or h = 1/16. Rescaling the corresponding fixed-source null identity gives "
                    + "L(−1)²v = ((4h+2)/3)L(−2)v on the odd sector. This supplies the hypothesis for the "
                    + "six-class spanning statement. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_half_level_two"),
                    Text(" and "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_sixteenth_level_two"),
                    Text("."))), DescribeRole.Theorem))));
}

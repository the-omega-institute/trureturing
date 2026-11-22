using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class NormFourAxisRelativeC2ProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual minus-one iterate reduces to composition on relative C2 classes.",
        H("Minus-One Products Modulo Relative C2"),
        Blocks(
            Describe.Lean(DescribeId.Create("axis-relative-c2-minus-one-iterate"),
                DeclarationHandle.Create(
                    "D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod"),
                H("The fixed minus-one product acts by composition modulo relative C2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. Take two axis vacuum "
                        + "descendants u and v and an odd twisted state m. The minus-one mode of the actual "
                        + "fixed product u_(−1)v on m has the same relative C2 class as ρ(u,−1)ρ(v,−1)m.")),
                    Paragraph(Text("In the fixed-source Borcherds iterate, both families have finite support. "
                        + "The first family at i = 0 gives the composition. At i > 0 its outer index is "
                        + "−1−i ≤ −2, and the second family's outer index is −2−i for every i. "
                        + "Their classes vanish by "),
                        Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem"),
                        Text(". Dong, Li, and Mason use this type of mode reduction in arXiv:q-alg/9703016v2, §12."))),
                DescribeRole.Theorem))));
}

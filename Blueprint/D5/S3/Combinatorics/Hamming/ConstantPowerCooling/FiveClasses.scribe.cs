using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FiveClassesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A reduction to five biplane classes.",
        H("From biplane classification to a packing bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("examples-valid"),
                DeclarationHandle.Create(Prefix + "examples_valid"),
                H("The five designs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each support has 56 rows of width 56 and weight 11. Distinct positions have intersection weight two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("examples-separate"),
                DeclarationHandle.Create(Prefix + "examples_separate"),
                H("Distinct isomorphism classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Row permutations and permutations of bit positions preserve the four-row count. Its five values are distinct."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("five-cover"),
                DeclarationHandle.Create(Prefix + "five_cover"),
                H("A conditional ten-point witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume that among five valid mask designs and a sixth design on a point set, two are isomorphic. Applying this to the five examples forces a match with the sixth design, which transports the ten-point witness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("five-bound"),
                DeclarationHandle.Create(Prefix + "five_bound"),
                H("A conditional packing bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same classification hypothesis, a linear packing of eleven-element blocks on 112 points preserved by a fixed-point-free involution has at most 102 blocks. The classification hypothesis remains open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover"))]));
}

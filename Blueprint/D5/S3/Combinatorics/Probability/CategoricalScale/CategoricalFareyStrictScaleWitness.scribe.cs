using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFareyStrictScaleWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyStrictScaleWitness", H("Strict integral realization of the exact-cap witness at a sufficiently large scale"), Blocks(
            Paragraph(Text("The actual exact-cap rank-two quotient has both the stated integral primitive kernel and its corresponding real line. A strict real preimage of an integral target therefore admits a strict integral unit-box realization at a sufficiently large positive scale, by rounding the real kernel coefficient after scaling. This witness is useful for transporting the positive target to actual signed categorical carriers.")),
            Describe.Lean(DescribeId.Create("farey-witness-real-kernel"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_real_kernel"),
                H("Exact real kernel line"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal Bezout readout works over the reals as well: every real vector annihilated by the explicit quotient matrix is a real scalar multiple of its primitive integral circuit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-witness-strict-integer-scale"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_strict_integer_scale"),
                H("Actual strictly positive integral scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An integral preimage is available by surjectivity. Translate along its real kernel line to the supplied strict preimage, choose a scale whose margins exceed the original coordinate bound, and round down the scaled kernel coordinate. This preserves the matrix image and leaves every integral coordinate strictly between zero and the scale."))), DescribeRole.Theorem)
        )));
}

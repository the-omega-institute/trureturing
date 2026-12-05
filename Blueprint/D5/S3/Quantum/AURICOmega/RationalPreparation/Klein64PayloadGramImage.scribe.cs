using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64PayloadGramImageDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational rank-one image of two sheets with k payload coordinates is classified by the deficit 1-x^2-z^2 for every k, including k = 0, and only k = 3 and k = 4 give the image of four coordinates.",
        H("Rational rank-one Gram images by payload dimension"),
        Blocks(
            Paragraph(Text(
                "A point (x,z) is pure preparable with k payload coordinates when two rational vectors u, v of length k satisfy x = 2 u.v / d and z = (u.u - v.v) / d for d = u.u + v.v positive. " +
                "The deficit of (x,z) is 1-x^2-z^2.")),
            Describe.Lean(
                DescribeId.Create("klein64-payload-pure-image-classification"),
                DeclarationHandle.Create(Module + "pure_image_classification"),
                H("The image for every payload dimension"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With no coordinate no point occurs, since the Gram trace is zero. With one coordinate the deficit is zero. With two it is a rational square. With three or four it is a sum of three rational squares. From five on every point of the closed rational disk occurs. " +
                    "Lagrange's identity gives the deficit times the squared Gram trace as the squared norm of the wedge of u and v. In dimension three the cross product with a rational perpendicular of a target vector realizes any sum of three squares, " +
                    "and the pair (0,1) covers the negative pole. In dimension four the quaternion form of the rank-one reachability criterion gives the same image, and four rational squares fill the disk from five coordinates on. " +
                    "The statement has no hypothesis; the five clauses cover every k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-payload-same-pure-image"),
                DeclarationHandle.Create(Module + "samePureImage_iff"),
                H("Only three and four coordinates give the four-coordinate image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every k, including k = 0, the pure preparable points with k coordinates are those with four coordinates exactly when k is three or four. The statement has no hypothesis. " +
                    "The point (1/2,0) has deficit 3/4, a sum of three squares but neither zero nor a rational square. The point (0,1/4) has deficit 15/16; four times its square roots would write 15 as three rational squares, which Legendre's criterion excludes, while five coordinates reach it. With no coordinate nothing is preparable, while (1/2,0) is preparable with four."))),
                DescribeRole.Theorem))));
}

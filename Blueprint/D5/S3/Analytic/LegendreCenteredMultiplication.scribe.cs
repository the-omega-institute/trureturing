using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class LegendreCenteredMultiplicationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/LegendreCenteredMultiplication.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered multiplication of normalized Legendre modes has one boundary column in the occupied determinant.",
        H("Centered Legendre Multiplication"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centered-legendre-mode"),
                DeclarationHandle.Create(Prefix + "centered_mul_mode"),
                H("Normalized centered multiplication"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a real midpoint c and positive interval length h, the mode of degree j "
                    + "evaluates the pinned shifted polynomial at (v−c)/h + 1/2. The factor (−1)^j "
                    + "sets its leading sign, and the ratio of square roots of 2j+1 and h supplies its "
                    + "Lebesgue normalization. For every real v, multiplication by v−c gives the upper "
                    + "and lower adjacent modes with coefficients h r_(j+1) and h r_j respectively, "
                    + "where r_j is j divided by twice the square root of 4j²−1. At degree zero the "
                    + "lower coefficient is zero. Positive length permits the affine rescaling."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("occupied-legendre-boundary-column"),
                DeclarationHandle.Create(Prefix + "centered_sum_mul_det"),
                H("Single boundary column of an occupied determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any positive length h, real midpoint c, natural k, and tuple of k+1 "
                    + "real points, take rows indexed by the points and columns indexed by the modes of "
                    + "degrees zero through k. Multiplying this determinant by the sum of the centered "
                    + "coordinates gives h r_(k+1) times the determinant with its last column replaced "
                    + "in place by degree k+1. The permutation expansion sends the coordinate sum into "
                    + "one-column actions. The lower coefficient at degree zero vanishes and repeated "
                    + "columns cancel, leaving the last upward transition. The identity applies on "
                    + "the ordered chamber and on tuples with repeated points."))),
                DescribeRole.Theorem))));
}

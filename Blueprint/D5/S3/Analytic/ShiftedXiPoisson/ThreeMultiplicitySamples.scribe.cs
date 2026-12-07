using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class ThreeMultiplicitySamplesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/ThreeMultiplicitySamples";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The locations of three samples decide exact recovery of three multiplicity weights.",
        H("Exact recovery from three Nyman samples"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-nyman-multiplicity-samples"),
                DeclarationHandle.Create(Module + ".three_samples_distinguish_iff"),
                H("When three samples determine the weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a known bound of three, set t = k/(1 + k) for each sample k. "
                        + "The full-line deficit integral multiplies the powers of the depth "
                        + "by strictly positive moments. Divide each observation by the positive "
                        + "factor 1 − t. Invertible column operations give the evaluation row "
                        + "(1, t², t³(1 − t)).")),
                    Paragraph(Text(
                        "Write the three rescaled sampling parameters as a < b < c. "
                        + "The matrix with rows (1, t², t³(1 − t)) has determinant equal to "
                        + "the three pairwise differences times ab + ac + bc − (a+b)(a+c)(b+c). "
                        + "The coefficient matrix in Lean, after division by 1 − t, has this "
                        + "determinant multiplied by −4096 π I₂ I₃, where I₂ and I₃ are the "
                        + "positive second and third integral moments. The bracketed factor "
                        + "decides whether the readings distinguish every nonnegative "
                        + "weight vector.")),
                    Paragraph(Text(
                        "The original sampling parameters k = 26/79, 13/22, and 52/53 lie "
                        + "in [0, 1]. They rescale to 26/105, 13/35, and 52/105, which make "
                        + "the determinant zero. The coordinatewise positive and negative "
                        + "parts of a nonzero kernel vector give distinct nonnegative weights "
                        + "with the same three readings. The model uses exact readings and "
                        + "allows the total mass to vary."))),
                DescribeRole.Theorem)),
        []));
}

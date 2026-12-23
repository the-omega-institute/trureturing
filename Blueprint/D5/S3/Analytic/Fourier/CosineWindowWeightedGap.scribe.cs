using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CosineWindowWeightedGapDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Fourier/CosineWindowWeightedGap";
    private const string Digest =
        "Nearby positive spectral measures agree on finite cosine windows and differ under positive lag weights.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Positive spectral measures with identical finite cosine observations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cosine-window-weighted-gap"),
                DeclarationHandle.Create(Gid + ".cosine_window_near_weighted_gap"),
                H("Positive lag weights distinguish two laws with the same finite window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write the background measure as a finite positive measure plus a positive "
                        + "multiple of a probability measure. For every nonnegative lag radius R and "
                        + "positive tolerance, two positive spectral measures have the background mass "
                        + "and cosine kernels uniformly within that tolerance of the background kernel. "
                        + "They agree on the entire window |t| ≤ R. Their difference is a positive "
                        + "multiple of the sum of a smooth bump about R+1 of outer radius 1/2 and its "
                        + "reflection. Thus any observations using only lags in the window agree.")),
                    Paragraph(Text(
                        "For every continuous weight on the real line that is positive on "
                        + "(R+1/2, R+3/2), the integral of the weighted difference over positive "
                        + "lags is strictly positive. The same pair works for every such weight. "
                        + "In particular, the exponential weights in the clock curvature difference "
                        + "formula distinguish the two laws whenever the common subtraction and "
                        + "curvature formula apply.")),
                    Paragraph(Text(
                        "The smooth compactly supported even lag function has a Schwartz inverse Fourier "
                        + "transform. Its real density splits into two nonnegative integrable densities "
                        + "of equal mass. Pushing both measures forward by multiplication by 2π gives "
                        + "the angular-frequency convention cos(tx). Removing an equal amount of the "
                        + "background probability component and adding either positive density preserves "
                        + "the mass. Both added measures have finite absolute moments of every "
                        + "order. Taking the removable component to be a finite atomic probability "
                        + "measure gives the same moment property for the removed part. "
                        + "The total changed mass bounds the uniform cosine distance. "
                        + "The positive-lag weighted difference is continuous and compactly supported, "
                        + "nonnegative everywhere and positive at R+1.")),
                    Paragraph(Text(
                        "This result concerns finite positive spectral measures. Identifying the "
                        + "arithmetic measure uses the complete prime formula. The Bessel tail and its "
                        + "sharp asymptotic require additional estimates."))),
                DescribeRole.Theorem))));
}

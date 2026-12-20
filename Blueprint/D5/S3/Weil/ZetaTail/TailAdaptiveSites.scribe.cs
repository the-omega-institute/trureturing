using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailAdaptiveSitesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailAdaptiveSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adaptive logarithmic cells control the absolute readout error with a linear site budget.",
        H("Original-site grids on the strict ordinate tail"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-adaptive-sites-upper"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_adaptive_sites_upper"),
                H("Uniform upper bound for adaptive original-site grids"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 2 < s < 3 and put F(u) = u/(log u)ˢ. There is C > 0 such "
                        + "that for every full-measure set S, all sufficiently large cutoffs H "
                        + "for that S, every Y ≥ log H and every 0 < θ ≤ 1, there is a "
                        + "measurable map on the real line taking values in a finite set "
                        + "of at most C Y/θ + 1 sites in S ∩ (H,∞). Its absolute readout "
                        + "distortion over (H,∞) under the original law is at most "
                        + "C(1 + θ)Y^(2−s).")),
                    Paragraph(Text(
                        "In logarithmic height, double the band starts from log H until the "
                        + "terminal height first reaches Y. Divide the band starting at b into "
                        + "cells of width at most θ(b/Y)^((s−1)/2), open at the left and closed "
                        + "at the right. Pick a representative from the allowed set in each "
                        + "cell that meets the allowed set. Beyond the terminal cutoff, use a "
                        + "representative from the one-site tail bound.")),
                    Paragraph(Text(
                        "The logarithm of the readout has increments between zero and the "
                        + "height increment. In a cell of width d ≤ 1 this gives pointwise "
                        + "distortion at most 2d F(u). The strict tail first moment at the band start "
                        + "is bounded by a constant times b^(2−s). Both the number of cells "
                        + "and the moment-weighted cell "
                        + "errors therefore sum with the positive exponent (3−s)/2. "
                        + "The estimate concerns absolute readout distortion."))),
                DescribeRole.Theorem))));
}

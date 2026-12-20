using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailOrdinateBandGridDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailOrdinateBandGrid";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite partition by logarithmic height controls the site count and the integrated readout error.",
        H("Measurable grids with prescribed logarithmic widths"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-ordinate-band-grid"),
                DeclarationHandle.Create(Gid + ".construct_ordinate_band_grid"),
                H("Finite band grid under moment and anchor bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix s > 2, a positive cutoff H with log H ≥ s, a measure μ on ℝ, "
                        + "and a set S of full μ measure. Write F_s(x) = x/(log x)^s. "
                        + "For every t ≥ H, assume F_s is integrable on (t,∞) and its "
                        + "integral there against μ is at most A(log t)^(2−s). Also "
                        + "assume there is v in S above t such that the integral of "
                        + "|F_s(x) − F_s(v)| on (t,∞) against μ is at most B(log t)^(2−s).")),
                    Paragraph(Text(
                        "For b_j = 2^j log H, prescribe a cell width d_j in (0,1] for j < N. "
                        + "There is a measurable map Q on ℝ with values in S above H, using "
                        + "at most one site plus the sum of ceil(b_j/d_j) over j < N. The "
                        + "integral of |F_s(x) − F_s(Q(x))| on (H,∞) against μ is bounded by "
                        + "2A times the sum of d_j b_j^(2−s) over j < N plus B b_N^(2−s).")),
                    Paragraph(Text(
                        "Choose representatives in the left-open, right-closed logarithmic "
                        + "cells that intersect the allowed set. A cell of width d_j contributes "
                        + "at most 2d_j times the readout pointwise. Bound each band by its "
                        + "strict first moment and add the cost of the anchor above the terminal "
                        + "cutoff exp(b_N). The initial cutoff is excluded and the terminal "
                        + "endpoint belongs to the last band when N is positive. For N = 0, "
                        + "the anchor alone covers (H,∞)."))),
                DescribeRole.Theorem))));
}

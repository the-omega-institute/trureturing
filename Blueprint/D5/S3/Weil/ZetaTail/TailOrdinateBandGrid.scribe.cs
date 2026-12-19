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
                        "Fix s > 2 and an initial positive cutoff H with log H ≥ s. "
                        + "For b_j = 2^j log H, prescribe a width d_j in (0,1] for each of "
                        + "the first N bands. Under the strict moment bound with coefficient A "
                        + "and the allowed anchor bound with coefficient B, a measurable map "
                        + "to the full-measure allowed set above H uses at most one site plus "
                        + "the sum of ceil(b_j/d_j). Its absolute distortion is at most "
                        + "2A times the sum of d_j b_j^(2−s) plus B b_N^(2−s).")),
                    Paragraph(Text(
                        "Choose representatives in the left-open, right-closed logarithmic "
                        + "cells that intersect the allowed set. A cell of width d_j contributes "
                        + "at most 2d_j times the readout pointwise. Bound each band by its "
                        + "strict first moment and add the cost of the anchor above the terminal "
                        + "cutoff. The initial cutoff is excluded and the terminal endpoint "
                        + "belongs to the last band when N is positive."))),
                DescribeRole.Theorem))));
}

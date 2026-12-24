using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitProductStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Product statistics and the purity of real positive matrices.",
        H("Paired computational entries bound the purity"),
        Blocks(
            Describe.Lean(DescribeId.Create("paired-purity-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitProductStatistics.trace_mul_self_le_half_trace_sq"),
                H("Purity bound for a positive matrix with balanced orthogonal pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Index the real positive semidefinite matrix by one bit and a finite set. "
                        + "At each fixed value of the remaining index, suppose the two diagonal "
                        + "entries agree and the entry joining the two bits vanishes. "
                        + "Then the trace of the square is at most half the squared trace.")),
                    Paragraph(Text(
                        "For a fixed row and a pair with common diagonal a > 0, apply the "
                        + "positive quadratic form to a times the row basis vector minus the two "
                        + "column basis vectors weighted by their entries in that row. The sum of "
                        + "the two squared entries is at most a times the row diagonal. A zero "
                        + "diagonal pair has zero columns by positivity. Summing the row inequalities "
                        + "gives the bound, since the total of the common pair diagonals is half the trace.")),
                    Paragraph(Text(
                        "The product-statistics fiber of the uniform rebit state has this diagonal "
                        + "and these paired zeros. The retained-square readout uses the bound in each "
                        + "block conditioned on the site being read."))),
                DescribeRole.Theorem)),
        []));
}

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
                H("Purity bound for a positive matrix with flat diagonal and paired zero entries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Index the real positive semidefinite matrix by one bit and a finite set. "
                        + "Suppose all diagonal entries have the same value a and the entries "
                        + "that connect the two bits at a fixed value of the remaining index vanish. "
                        + "Then the trace of the square is at most half the squared trace.")),
                    Paragraph(Text(
                        "A positive semidefinite matrix of trace zero is zero. For positive trace, "
                        + "the common diagonal value is positive. For a fixed row and one such pair "
                        + "of columns, apply the positive quadratic form "
                        + "to a times the row basis vector minus the two column basis vectors weighted "
                        + "by their entries in that row. The sum of the two squared row entries is at most "
                        + "a squared. Sum the inequalities over the pairs and rows.")),
                    Paragraph(Text(
                        "The product-statistics fiber of the uniform rebit state has this diagonal "
                        + "and these paired zeros. The retained-square readout uses the bound in each "
                        + "block conditioned on the site being read."))),
                DescribeRole.Theorem)),
        []));
}

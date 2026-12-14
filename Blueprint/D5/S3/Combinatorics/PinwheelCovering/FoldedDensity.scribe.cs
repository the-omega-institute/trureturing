using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class FoldedDensityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/FoldedDensity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rounding bounds for balanced folds and a conditional large-period covering theorem.",
        H("Density After a Balanced Pinwheel Fold"),
        Blocks(
            Describe.Lean(DescribeId.Create("density"), DeclarationHandle.Create(Prefix + "density"),
                H("Density"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Density sums the reciprocal of the period over the finite set of agents. Agents with the same "
                    + "period contribute separately."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("density-le-folded"),
                DeclarationHandle.Create(Prefix + "density_le_folded"),
                H("Density Bound for a Balanced Fold"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let x agents have period a, with 0 < x < a, and let every remaining period p be at least b > 0. "
                    + "Write τ = (a − x)/a and q = ceil(pτ). The ceiling bound gives q/p ≤ τ + 1/b, so each agent's "
                    + "original contribution 1/p is at most (τ + 1/b)/q. Summing these inequalities and adding "
                    + "the first team's density 1 − τ gives D ≤ 1 − τ + (τ + 1/b)D_fold. The sum includes every "
                    + "agent even when their folded periods coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-period-threshold"),
                DeclarationHandle.Create(Prefix + "ThreePeriodThreshold"),
                H("Three-Period Threshold on Integer Slots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The threshold input says that any finite family of positive periods with at most three "
                    + "distinct values and density at least 13/12 admits a schedule on all integer slots. "
                    + "This is the upper half of Jalan's Theorem 1.1 in the integer-slot model. The periodic "
                    + "schedules of Theorem 7.1 give the integer-slot interpretation by repeating the positive-slot "
                    + "schedule in both directions. https://arxiv.org/pdf/2612.00099v1"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("second-period-cutoff"),
                DeclarationHandle.Create(Prefix + "cover_of_second_period_ge_fifteen"),
                H("Covering When the Second Period Is at Least Fifteen"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the three-period threshold input, a first team of size 0 < x < a can be folded out "
                    + "when the remaining periods are at least 15 and take at most three distinct values. "
                    + "If the folded density were below 13/12, the original density would be at most "
                    + "1 + 1/12 + 13/180 = 52/45 < 139/120. Rounding preserves positivity and can only reduce the "
                    + "number of distinct periods. The threshold therefore supplies the folded schedule, which "
                    + "the balanced fold lifts to the original calendar."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-ceiling-folds"),
                DeclarationHandle.Create(Prefix + "ceilDiv_three_folds_le"),
                H("One Ceiling Bounds Three Folds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For fixed successive fold ratios r/a, s/c and t/f with positive denominators, the result of "
                    + "three ceiling folds on a period n is at most the ceiling of "
                    + "(n r s t + (a − 1) s t + a (c − 1) t)/(a c f). The first two rounding errors "
                    + "are bounded by the corresponding denominator minus one after scaling. The third rounding "
                    + "is retained as a ceiling."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ceil-rounding-error"), DeclarationHandle.Create(Prefix + "mul_ceilDiv_le_add_pred"),
                H("Ceiling Rounding Error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scaling the ceiling quotient back by its positive denominator adds at most the denominator minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fold-period-pos"), DeclarationHandle.Create(Prefix + "foldPeriod_pos"),
                H("Positive Folded Periods"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive original period stays positive after a balanced fold with positive remaining capacity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mul-two-folds-le"), DeclarationHandle.Create(Prefix + "mul_two_folds_le"),
                H("Affine Bound for Two Rounded Folds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After multiplying the twice-folded period by the two denominators, its value is bounded by the unrounded product plus the two scaled rounding allowances."))),
                DescribeRole.Theorem))));
}

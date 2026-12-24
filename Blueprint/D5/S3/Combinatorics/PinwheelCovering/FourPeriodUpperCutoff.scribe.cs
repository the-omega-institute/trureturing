using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class FourPeriodUpperCutoffDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperCutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Four-Period Tail Cutoff.",
        H("The Four-Period Tail Cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-period-tail-cutoff"), DeclarationHandle.Create(Prefix + "cover_of_second_period_le_fourteen_of_tail_ge_thirty_five"),
                H("Four Periods with a Large Third Period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two nonempty teams have periods a < b ≤ 14. At most two period values remain and each is at least 35. At density at least 139/120, all integer slots can be covered. In the nonsaturated case, the affine bound for two rounded folds bounds the ratio of the twice-folded period to the original one. The remaining density budget exceeds that bound by at least 9/280. The twice-folded instance has density at least one, so its two-period schedule lifts."))),
                DescribeRole.Theorem))));
}

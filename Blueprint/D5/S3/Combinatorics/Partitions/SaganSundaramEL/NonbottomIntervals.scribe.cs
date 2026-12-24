using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramEL;

internal sealed class SaganNonbottomIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026questiontwoeight");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The native least-label rule transfers above a divisible nonbottom face.",
        H("Labels on nonbottom intervals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("divisible-strict-el-above-bottom"),
                DeclarationHandle.Create(Module + ".registered_strict_el_above_bottom"),
                H("Strict labels above bottom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For d > 0 and n = dm, a closed interval between nonbottom divisible faces has a unique strictly rising ascending cover path, and its label word is strictly lexicographically lower than every competing word.")),
                    Paragraph(Text("The full native interval above a retained face already lies in the restriction. The strict label subtracts n−m from the native bad range and preserves the good range. Native merge labels on retained faces are at least n−m. On that range the transformation preserves strict comparisons, including comparisons across the bad and good ranges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("divisible-weak-el-above-bottom"),
                DeclarationHandle.Create(Module + ".registered_weak_el_above_bottom"),
                H("Weak labels above bottom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On each merge edge the weak label subtracts the shifted source rank m−k, where k is the number of source blocks. Each strict label is at least this shifted rank, which rises by one at every merge. The rank in the full poset is m−k+1.")),
                    Paragraph(Text("Along two paths of the same interval the rank subtracted at the same position agrees. A strict rise of the original labels is equivalent to a weak rise after subtraction, and strict lexicographic comparison is preserved. For d > 0 and n = dm, the weak label yields a unique weakly rising ascending cover path between ordered nonbottom divisible faces, and its word is strictly lexicographically earlier than the word of every distinct path."))),
                DescribeRole.Theorem))));
}

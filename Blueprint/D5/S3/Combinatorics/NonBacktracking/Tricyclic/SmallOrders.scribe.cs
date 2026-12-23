using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class SmallOrdersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The table covers n=4 through 9, or total edge length m=6 through 11. A translated upper bound eliminates all other cases except those with zero or one unit of excess.",
        H("Sharp small-order comparison"),
        Blocks(
            Describe.Lean(DescribeId.Create("small-witness-spec"),
                DeclarationHandle.Create(Prefix + "smallWitness_spec"), H("Six feasible optimal tuples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The listed tuples satisfy their bases, totals, numerators and exact coordinate lists."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-optimum"),
                DeclarationHandle.Create(Prefix + "small_optimum"), H("Small-order bound and equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every feasible normalized row of these total lengths, the exact bound holds with equality precisely for the listed row and tuple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-maximum-table"),
                DeclarationHandle.Create(Prefix + "smallMaximum_table"), H("Six Kemeny values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In order, the six constants are 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22."))), DescribeRole.Theorem))));
}

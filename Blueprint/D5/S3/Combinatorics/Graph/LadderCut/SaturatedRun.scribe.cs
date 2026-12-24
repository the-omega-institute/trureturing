using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class SaturatedRunDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Anchored splits of a saturated interior run have a uniform finite extension cutoff for every marker.",
        H("Child generation for saturated ladder runs"),
        Blocks(
            Node("ladder-run-opposite-range", "opposite_range", "Clipped length on the growing side",
                "Start with a run of cap C and extend it by any nonnegative length. Fix an offset d less than C from either end and overwrite that column. The clipped length on the opposite side takes every integer from C − 1 − d through C."),
            Node("ladder-run-canonical-scan", "canonical_of_decomposition", "Canonical interior scan",
                "A decomposition into positive-length chunks with distinct adjacent symbols specifies the maximal runs of the interior. Clip each run to its symbol cap, expand it, and append the original terminal column."),
            Node("ladder-run-zero-side", "normalize_merge_across_zero", "Merge across an empty side",
                "Equal-symbol chunks separated by a zero-length chunk normalize exactly as their joined chunk in the full surrounding context. The join may merge into further context before clipping."),
            Node("ladder-run-literal-child", "child_eq_normalize", "Normalize an anchored overwrite",
                "Inserting extra columns before the selected run and overwriting the anchored column gives the same canonical word as inserting the three split chunks between the surrounding chunks and normalizing together. Either side may be empty. The terminal column is appended separately."),
            Node("ladder-run-child-range", "anchored_child_range", "Exact child range under extension truncation",
                "For either anchor and offset d less than the run cap, extensions from zero through d + 1 give all normalized children for each fixed marker. Every larger inclusive extension bound gives the same range, preserving the marker in each witness. The strict offset bound ensures the split run has positive cap. Other symbols, including those in the surrounding context, may have cap zero. Finite marker choices give a finite total child set. With natural numbers as symbols and markers, constant cap one, empty contexts, offset zero, and terminal zero, extension zero gives the distinct children [n, 0] for markers n."),
            Node("ladder-run-portable-overwrite", "saturatedSuccessor_eq_child", "Portable saturated branch",
                "The portable verifier decodes the column and row by dividing the vertex label by two and taking its remainder. The original run offset j ranges from zero through 30. For j at most 15 the overwrite stays at j. For j greater than 15 it advances by the inserted length, fixing the distance 30 − j from the right. The assigned row takes either forbid or require. The doubly forbidden symbol has cap one and is excluded from this branch."),
            Node("ladder-run-portable-range", "saturated_successor_range", "Exact portable child range",
                "With d the distance from the selected end, any inclusive extension bound at least d + 1 yields the exact set of children for the two assignments and all extensions. Here d is at most 15, so the uniform bound 16 suffices. The portable loop uses the inclusive bound 32. This describes child words at a specified split. Transferring the good-split predicate between physical families is a separate graph statement."))));

    private static DocumentBlock Node(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}

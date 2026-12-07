using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class OctantDistanceAndErasuresDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The terminal trace and conjugacy-class instruments have the same sharp fixed-list distances and marked-erasure budgets.",
        H("Distance and marked erasures for octant transport"),
        Blocks(
            Result("relative-distance", "fixed_relative_bound", "Upper bound at every fixed length",
                "For either readout alphabet and every list of n proper cube-rotation references, there are "
                + "two distinct hidden rotations whose outcome words differ at no more than floor(5n/12) positions. "
                + "Repetitions count as separate positions. Pairing each hidden rotation with its product by "
                + "one fixed axial half-turn produces twelve pairs, of which each reference separates five."),
            Result("fixed-fault-criteria", "fixed_fault_criteria", "Exact ambiguity criteria for a fixed list",
                "Two hidden rotations can give the same flagged-erasure report with at most one missing "
                + "symbol exactly if their fixed outcome words differ in at most one position. They can both "
                + "give a common legal report with at most one substituted symbol each exactly if their "
                + "words differ in at most two positions."),
            Result("fixed-budgets", "fixed_budgets", "Exact fixed-list lengths for distance two and three",
                "Even with the full conjugacy class, no fixed list of at most five references separates "
                + "every distinct pair twice, and no fixed list of at most nine separates every pair three times. "
                + "Lists of six and ten attain the respective distances using only traces and therefore also "
                + "using full classes. The lower bounds count separations inside the four-element cosets "
                + "of the Klein four subgroup and use the two parity totals."),
            Result("repeated-scan", "repeated_scan_optimum", "Exact distance of repeated complete scans",
                "Repeating a complete twenty-four-reference scan k times gives minimum Hamming distance "
                + "10k for both alphabets. In each alphabet every distinct pair is separated at least 10k times "
                + "and some pair attains 10k."),
            Result("marked-erasure-optimum", "marked_erasure_optimum", "Optimal adaptive marked-erasure budget",
                "With at most e marked erasures, a guaranteed adaptive strategy for either alphabet "
                + "needs four plus e readings. It suffices to retry a lost reading of the four-reference trace "
                + "schedule. Erasing the first e readings leaves a clean strategy whose three-reading "
                + "capacity is only twenty outcomes for the twenty-four rotations.")),
        []));

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures." + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))),
            DescribeRole.Theorem);
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TernaryDoubleCover;

internal sealed class SignedIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/white2026doublecovers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed incidence and coordinate avoidance",
        H("Signed incidence and coordinate avoidance"),
        Blocks(
            Node("colorSign", "One-coordinate sign",
                "The sign is minus one at the selected color and plus one at the other two colors.", DescribeRole.Definition),
            Node("pointSign", "Point sign",
                "Multiply the one-coordinate signs of a point.", DescribeRole.Definition),
            Node("boxSign", "Box sign",
                "Multiply the side sums of the one-coordinate signs.", DescribeRole.Definition),
            Node("pairCoords", "Two-element coordinates",
                "Select the coordinates where the box side has cardinality two.", DescribeRole.Definition),
            Node("active", "Active box",
                "At every two-element coordinate, the test point selects the omitted color.", DescribeRole.Definition),
            Node("singletonSign_eq_sign", "Singleton-side sign",
                "For every box and test point, the product of the side signs over the singleton coordinates is either plus one or minus one.", DescribeRole.Theorem),
            Node("boxSign_eq", "Box sign by activity",
                "An active box contributes its singleton-side sign times 2 to the power k. An inactive box contributes zero.", DescribeRole.Theorem),
            Node("lowSign", "Small-box signed sum",
                "Sum the signs of all box occurrences with zero or one two-element side.", DescribeRole.Definition),
            Node("activePairs", "Active two-test boxes",
                "Select active box occurrences with exactly two two-element sides.", DescribeRole.Definition),
            Node("pairsAt", "Two-test incidence at an axis",
                "Select two-test occurrences incident to the given axis.", DescribeRole.Definition),
            Node("lowSign_mod_eight", "Signed residue modulo eight",
                "At every test point the small-box signed sum plus four times the number of active two-test occurrences is congruent to two modulo eight under exact double coverage.", DescribeRole.Theorem),
            Node("avoidance_degree", "Coordinate avoidance",
                "For an exact double cover, fix an axis j with a nonempty allowed color set and at least s allowed colors at each other axis. If every allowed test point admits a change along j with distinct small-box signed residues modulo eight, at least s two-test boxes are incident to j.", DescribeRole.Theorem),
            Node("boxesWith", "Size classes",
                "Select the occurrence indices with a specified number of two-element sides.", DescribeRole.Definition),
            Node("pointMatches", "Point-box color counts",
                "Count point-box occurrences whose selected coordinate contains the chosen color.", DescribeRole.Definition),
            Node("oneTests", "One-test color class",
                "Select the occurrences with one two-element side whose two-element coordinate is the given axis and whose side omits the given color.", DescribeRole.Definition),
            Node("oneMatches", "One-test color counts",
                "Count the occurrences in the selected one-test color class.", DescribeRole.Definition),
            Node("point_count_even", "Even point-box count",
                "Every exact double cover has an even number of point-box occurrences.", DescribeRole.Theorem),
            Node("local_parity_constant", "Coordinate parity",
                "For an exact double cover, at a fixed coordinate the parity of the combined point-box and one-test color counts is independent of the chosen color.", DescribeRole.Theorem),
            Node("point_single", "Singleton point-box side",
                "When k is zero, each coordinate side has cardinality one.", DescribeRole.Theorem),
            Node("unique_omitted", "Unique omitted color",
                "Every two-element side omits exactly one color.", DescribeRole.Theorem),
            Node("oneTest_unique", "Unique test of a one-test box",
                "A box with one two-element side determines a unique pair of coordinate and omitted color.", DescribeRole.Theorem),
            Node("oneMatches_sum", "Total one-test count",
                "Summing one-test color counts over all coordinates and colors counts each one-test occurrence once.", DescribeRole.Theorem),
            Node("parity_of_one_count", "Parity of the one-test count",
                "Modulo two, the count of one-test occurrences equals one plus half the count of point-box occurrences in an exact double cover.", DescribeRole.Theorem),
            Node("sum_pairsAt", "Total two-test incidence",
                "Summing the two-test incidence counts over all coordinates counts every two-test occurrence twice.", DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/BoxModel"))]));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("signed-incidence-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}

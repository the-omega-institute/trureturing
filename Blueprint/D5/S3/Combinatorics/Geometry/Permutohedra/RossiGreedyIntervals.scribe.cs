using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Permutohedra;

internal sealed class RossiGreedyIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/rossi2026permutohedron");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least available merge labels give the unique rising chain above bottom.",
        H("Rising chains above the bottom"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rossi-strict-el-above-bottom"),
                DeclarationHandle.Create(Module + ".strict_el_above_bottom"),
                H("The strict labeling above bottom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every n at least two and every pair of faces x at most y with x above bottom, a saturated chain from x to y has a strictly increasing merge-label word. Every strictly increasing saturated chain equals this chain, and its word is strictly lexicographically smaller than the word of each different saturated chain.")),
                    Paragraph(Text("Set N to n choose two and r to the rank of the source partition. A bad cut receives r plus the number of bad cuts strictly to its right. A good cut receives N minus the number of good cuts strictly to its right. Both counts use all present cuts, including those that survive to the target. Each cover determines the deleted cut.")),
                    Paragraph(Text("A cut is available exactly when it is absent from the target. The unique least label is at the rightmost available bad cut, or at the leftmost available good cut when no available bad cut remains. The locality lemmas imply that successive least labels rise. A rising chain that bypasses the rightmost available bad cut would encounter a nonincrease at the first deletion at or beyond that cut. With only good available cuts a backward deletion also causes a nonincrease. The first differing edge decides the strict lexicographic comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-nonbottom-rank-adjustment"),
                DeclarationHandle.Create(Module + ".weak_rising_iff_strict"),
                H("Rank adjustment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n at least two and every saturated chain whose lower endpoint is above bottom, the rank-adjusted labels are weakly increasing exactly when the original labels are strictly increasing. The adjustment subtracts the source rank. Each label is at least its subtracted rank and each cover raises rank by one. The same positionwise subtraction preserves strict lexicographic comparison between chains in an interval."))),
                DescribeRole.Theorem))));
}

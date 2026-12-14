using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class FoldingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/Folding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Balanced folding and a four-team covering family on the integer calendar.",
        H("Folding Pinwheel Covering Schedules"),
        Blocks(
            Describe.Lean(DescribeId.Create("integer-slot-schedule"),
                DeclarationHandle.Create(Prefix + "IsSchedule"),
                H("Integer-Slot Schedule"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A schedule assigns one agent to every integer slot. If the same agent occupies s and t with s < t, "
                    + "its period must be at most t − s. Agents that share a period retain separate identities."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fold-team"),
                DeclarationHandle.Create(Prefix + "fold_team"),
                H("Fold a Balanced Team"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let x agents have common period a, where 0 < x < a, and let p be the period of a remaining agent. "
                    + "A schedule for all remaining agents with periods rounded up from p(a − x)/a extends to a schedule "
                    + "for the original instance. The first team takes the slots where the count floor(tx/a) increases, "
                    + "and the remaining agents use the complementary count as their residual slot index. The proof "
                    + "checks the rank and gap inequalities at both endpoints of the occupied intervals. "
                    + "This is the balanced fold of Jalan, Lemma 5.1, on integer slots. "
                    + "https://arxiv.org/pdf/2612.00099v1#page=4"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-kernel"),
                DeclarationHandle.Create(Prefix + "cover_kernel"),
                H("Fill the Thirteen-Slot Residual Calendar"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The team word ABBABCBABBABR repeats every thirteen slots. A has one agent of period 3, "
                    + "B has three agents of period 5, and C has one agent of period 7. B assignments cycle "
                    + "through the agents across block boundaries. The complete assignment of A, B and C repeats "
                    + "after thirty-nine slots, and checking shorter gaps than each required period over these phases "
                    + "certifies their separation. R consists of the slots 13j + 12 for all integers j. Any schedule "
                    + "with remaining periods rounded up after division by 13 fills these R slots."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-kernel-fourth"),
                DeclarationHandle.Create(Prefix + "cover_kernel_fourth"),
                H("A Four-Team Family at Density 139/120"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Add z agents of a common positive period p to the three fixed teams. If the total density is "
                    + "at least 139/120, the fourth team contributes at least 23/280. This gives 23p ≤ 280z, "
                    + "so p ≤ floor(280z/23) ≤ 13z. Thus ceil(p/13) ≤ z, and the z agents cycle through all residual slots. "
                    + "The conclusion concerns these fixed first three teams with an arbitrary fourth team."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("round-robin"), DeclarationHandle.Create(Prefix + "roundRobin"),
                H("Integer Residue Cycling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The assigned index is the Euclidean remainder of the slot number modulo the positive team size."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("round-robin-gap"), DeclarationHandle.Create(Prefix + "roundRobin_gap"),
                H("Repeated Residues and Team Size"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two increasing integer slots with equal residue indices differ by a positive multiple of the team size."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("splice"), DeclarationHandle.Create(Prefix + "splice"),
                H("Filling a Calendar"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A partial calendar with valid gaps combines with a residual schedule when the residual ranking is strictly increasing and takes each required residual gap back to a valid original gap."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence;

internal sealed class VasilyevQuestion73CyclesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/vasilyev2026upordown");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily high avoiding returns give distinct cycles for one common up-down map.",
        H("Realizing infinitely many cycles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-question73"),
                DeclarationHandle.Create(Module + ".Question73"),
                H("Infinitely many cycles and divergence from 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Vasilyev’s Question 7.3 allows the divergent orbit to start anywhere among the"
                        + " positive integers. The repository’s formulation fixes the start to 1 and requires"
                        + " convergence to positive infinity. One set S of positive integers chooses the up"
                        + " step at its members and the down step elsewhere. The formulation counts periodic"
                        + " orbits of positive points modulo cyclic rotation."
                        + " https://arxiv.org/html/2611.20344v2#S7.Thmtheorem3"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-question73-of-avoiding-returns"),
                DeclarationHandle.Create(Module + ".question73_of_avoiding_returns"),
                H("A common set from arbitrarily high avoiding returns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Assume that every natural threshold admits a return starting above that threshold at a"
                        + " vertex at least 2. It has a positive up run followed by a positive down run, and both"
                        + " runs avoid the all-up orbit of 1.")),
                    Paragraph(Text(
                        "Follow the up run to its first positive index that also occurs on the down run before"
                        + " the return. Keep the down suffix from that intersection. The least-index choice makes"
                        + " the up and down source sets disjoint, and the shortened cycle retains the original"
                        + " start and stays above the threshold.")),
                    Paragraph(Text(
                        "Vasilyev’s Remark 4.4 constructs coexistence with finitely many cycles. Here arbitrarily"
                        + " high avoiding returns let us choose each successive cycle above the greatest vertex"
                        + " of its predecessor. Put the all-up orbit of 1 and all selected up-source sets into S."
                        + " Cycle separation and avoidance keep every down source outside S. The selected periodic"
                        + " orbits are pairwise distinct modulo cyclic rotation, and the iterates from 1 are the"
                        + " up iterates, which tend to positive infinity."
                        + " https://arxiv.org/html/2611.20344v2#S4.Thmtheorem4"))),
                DescribeRole.Theorem))));
}

using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesEighteenNineteenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/EighteenNineteen";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quotient orbits and losses of the majority edits.",
        H("Quotient orbits and losses of the majority edits"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-rank-four-low-shift-loss"),
            DeclarationHandle.Create(Module + ".rankFour_low_shift_loss"),
            H("Losses below eighteen or nineteen after majority rounding"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Round B to full or empty cosets of the span of four independent directions. Let C be the rounded set, x≥y the two edit sizes, and l the number of shifts with loss below q. For q in {18,19} the basis loss bounds the edits by 4(q−1). A shift that moves C has a mixed three-coset orbit with occupancies 81−m,u,v after complementing if necessary. Comparing both translation directions gives loss at least 81−m−min(u,v), which is at least 81−floor((4(q−1)+m)/2). With m≤40, every shift of loss below q therefore stabilizes C, and its original loss splits into the two edit losses.")),
                Paragraph(Text("The rounded size is a multiple of 81. Hence x−y is q or 81−q. In the latter case, a transverse shift of loss below q through a maximal edit fiber M forces its other occupancies u,v to be at least M−q+1. At q=18 the partition profiles force (x,y)=(63,0), and the three marked occupancies force M≤32. The checked partition cost P₃₂(63)=71 exceeds the budget 68.")),
                Paragraph(Text("At q=19, the mark bounds give M≤floor((x+36)/3). The recurrence checks the three marked profile costs, the remaining dominant mass with that cap, and the smaller sign with cap 40. Maximum occupancy at most eight already costs at least twice the dominant mass. In every case a transverse shift violates the budget 72.")),
                Paragraph(Text("The remaining shifts lie in the rank-four span. Within a fiber of size z≤40 every omitted direction contributes at least max(0,z−27) overlap. Thus the fiber loss is at least d(z)+(l−27)min(z,27), where d(z)=(z mod 27)(27−z mod 27). Cyclic subadditivity gives total deficit at least d(x)≥152, and the sum of min(z,27) over the dominant fibers is at least 31. The total loss is at least 183+31(l−28)≥q(l−q)."))),
            DescribeRole.Theorem))));
}

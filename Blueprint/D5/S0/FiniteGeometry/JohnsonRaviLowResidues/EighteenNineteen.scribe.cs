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
                Paragraph(Text("Let L be a set of shifts each with directional loss on B below q, where q=min(|B| mod 81,81−|B| mod 81) is 18 or 19. Take four independent directions with total basis loss at most 4(q−1), and let H be their span. Round B to full or empty H-cosets to obtain C. Write X=B∖C, Y=C∖B, x=max(|X|,|Y|), y=min(|X|,|Y|), and l=|L|. The total edit count x+y is at most 4(q−1). Every shift in L stabilizes C, and its original loss equals the sum of its losses on X and Y. This equality also holds after summing over L.")),
                Paragraph(Text("A shift that moves C has a mixed three-coset orbit with original occupancies 81−m,u,v after complementing if necessary. Comparing both translation directions gives loss at least 81−m−min(u,v), which is at least 81−floor((4(q−1)+m)/2). Since m≤40, the loss is at least 27 for q=18 or 25 for q=19.")),
                Paragraph(Text("The rounded size is a multiple of 81, so x−y is q or 81−q. In the wrapped case x−y=81−q, every shift in L belongs to H. At q=18 the partition profiles already force (x,y)=(63,0). A transverse shift of loss below q through a maximal edit fiber of occupancy M forces the other occupancies u,v to be at least M−q+1. At q=18 this forces M≤32, and the checked partition cost P₃₂(63)=71 exceeds the budget 68.")),
                Paragraph(Text("At q=19 the marked occupancies give M≤floor((x+36)/3). The recurrence bounds the three marked profile costs, the remaining dominant mass with that cap, and the smaller sign with cap 40. A maximum occupancy at most eight costs at least twice the dominant mass. The resulting lower bounds for a transverse shift exceed the budget 72.")),
                Paragraph(Text("In the wrapped case with l≥28, let z run over the fiber occupancies of the larger edit set. Each omitted horizontal direction contributes at least max(0,z−27) overlap, so the fiber loss is at least d(z)+(l−27)min(z,27), where d(z)=(z mod 27)(27−z mod 27). Cyclic subadditivity gives a dominant-sign loss of at least d(x)+(l−27)∑ min(z,27). Since d(x)≥152 and the sum is at least 31, the dominant-sign loss is at least 183+31(l−28), strictly greater than q(l−q). When L is the full set of selected low-loss shifts of a maximizer and l≥28, the remaining shifts contribute at least q(s−l), so the wrapped case is impossible."))),
            DescribeRole.Theorem))));
}

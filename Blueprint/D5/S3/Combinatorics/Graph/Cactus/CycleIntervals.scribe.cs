using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class CycleIntervalsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/CycleIntervals.";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/Combinatorics/alghafridossouolory2026connectedsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orient the standard cycle on m+3 vertices. A proper connected vertex set is a cyclic interval and its complement is a cyclic interval. A required vertex provides a reference coordinate for the omitted intervals.",
        H("Connected intervals in a cycle"),
        Blocks(
            Describe.Lean(DescribeId.Create("cactus-arc"),
                DeclarationHandle.Create(Prefix + "arc"), H("Cyclic arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Starting at a, take the vertices with forward modular offsets less than the specified length."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-mem-arc"),
                DeclarationHandle.Create(Prefix + "mem_arc"), H("Membership in a cyclic arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vertex is in the arc exactly when its forward modular offset from the starting vertex is below the length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-arc-connected"),
                DeclarationHandle.Create(Prefix + "arc_connected"), H("Connectivity of an arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An arc of positive length induces a connected subgraph. Consecutive offsets form a walk from the initial vertex to every included vertex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-eq-arc-of-connected"),
                DeclarationHandle.Create(Prefix + "eq_arc_of_connected"), H("A proper connected set is an arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let S be a finite set of vertices of the standard cycle on m+3 vertices. If S omits some vertex and its induced graph is connected, then there exist a start u and a length i with 1 ≤ i and S = arc u i. Cutting the cyclic order at the omitted vertex gives an ordinary interval of occupied positions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-card-arc"),
                DeclarationHandle.Create(Prefix + "card_arc"), H("Size of a cyclic arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cardinality is the smaller of the requested length and the order of the cycle."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-arc-injective"),
                DeclarationHandle.Create(Prefix + "arc_injective"), H("The start of a proper positive arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed positive length below the cycle order, different starting vertices give different arcs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-interval"),
                DeclarationHandle.Create(Prefix + "interval"), H("A discrete open-left interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an anchor a on the cycle of order m+3 and natural numbers l and r, include exactly the vertices x with l < (x−a).val ≤ r, using the forward modular offset. The discrete interval (l,r] is open on the left and closed on the right."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-marked-cycle-sets"),
                DeclarationHandle.Create(Prefix + "MarkedCycleSets"), H("Connected cycle sets through marks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("These are vertex sets of the standard cycle that contain the given finite set of marks and induce a connected graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-boundaries"),
                DeclarationHandle.Create(Prefix + "boundaries"), H("Cyclic gap boundaries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Record the forward offsets of all marks from the anchor, together with the cycle length so that the final gap ends at a copy of the anchor."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-deleted-intervals"),
                DeclarationHandle.Create(Prefix + "deletedIntervals"), H("Allowed deleted intervals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a natural order k and finite boundary set B, take the pairs (l,r) of natural offsets with l < r < k and no b in B satisfying l < b ≤ r. A left endpoint may be 0 or another boundary."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-complement-intervals-equiv"),
                DeclarationHandle.Create(Prefix + "complementIntervalsEquiv"), H("Complementation into the gaps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the standard cycle of order k=m+3, let the finite mark set M contain the anchor a and take the boundaries to be the marked offsets together with k. The forward map sends none to the full cycle and an admissible pair (l,r) in deletedIntervals k B to the complement of the interval with offsets l < (x−a).val ≤ r, where B is the boundary set. The inverse sends the full cycle to none and every proper marked connected set to the unique pair for its complement. The left endpoint may be a boundary."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-gaps"),
                DeclarationHandle.Create(Prefix + "gaps"), H("Consecutive boundary pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A gap is an increasing pair of boundary offsets with no boundary strictly between them."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-card-marked-cycle"),
                DeclarationHandle.Create(Prefix + "card_marked_cycle"), H("Connected sets through any nonempty marks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text("For the standard cycle of order k=m+3, let M be a finite mark set and a ∈ M. This is §2.4, Lemma 8: the count is one for the full cycle plus the sum of choose(r−l,2) over consecutive boundary pairs (l,r) of boundaries a M. The paper’s gap has g=r−l−1 unmarked vertices, with T(g)=choose(r−l,2). The repository proof uses its explicit complementation equivalence and finite interval count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-card-cycle-singleton"),
                DeclarationHandle.Create(Prefix + "card_cycle_singleton"), H("Connected cycle sets through one vertex"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("rooted"))), [new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("cycleGraph"))), [Seq(FormulaDsl.Id("m"), Sp, Plus, Sp, D(3))]), FormulaDsl.Id("a")]), Sp, Eq, Sp, Seq(D(1), Sp, Plus, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("choose"))), [Seq(FormulaDsl.Id("m"), Sp, Plus, Sp, D(3)), D(2)]))))), AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text("For any vertex a of the standard cycle of order k=m+3, the singleton mark gives one gap of k−1 unmarked vertices. Its count is one plus choose(k,2), the singleton case of §2.4, Lemma 8. The repository proof specializes the explicit marked-cycle count."))), DescribeRole.Theorem)),
        []));
}

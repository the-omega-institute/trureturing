using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGGeneralizedOrnamentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact internal arc minima and the sharp base order for four high vertices.",
        H("Generalized DDMOG ornaments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-generalized-internal-arc-classification"),
                DeclarationHandle.Create(Prefix + "counts_classification"),
                H("Exact internal arc counts and four-high base order"),
                StatementSource.FromAuthor(Disp(Classification())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("This is the internal-arc question of Question 1.11 in the "
                        + "generalized attachment model of Definition 4.1 and equation (7), "
                        + "in Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1. "
                        + "The weighted sum of Definitions 1.4 and 1.5 has its own attachment rule.")),
                    Paragraph(Text("The base has a specified consecutive DDM labeling. The "
                        + "oriented join retains both internal arc relations and permits cross arcs "
                        + "in either direction. Consecutive labeling leaves the ornament the upper "
                        + "block of labels. The parameter s counts base vertices incident to a "
                        + "cross arc. Internal arcs are counted in the ornament digraph.")),
                    Paragraph(Text("Counts(s,k) is the set of feasible internal arc counts over "
                        + "bases of unrestricted order. For positive s and k below four it is empty. "
                        + "For k at least four, its minimum is 4 for s = 1, 3 for s = 2 and k = 4, "
                        + "2 for s = 2 and k at least five, and 0 for s at least three.")),
                    Paragraph(Text("Let ZeroBaseOrders(s,k) be the set of base orders that admit "
                        + "zero internal ornament arcs, and EdgelessZeroBaseOrders(s,k) its "
                        + "counterpart restricted to edgeless bases. For at least three sites and "
                        + "four high vertices, the least unrestricted base order R(s) is s in "
                        + "residues 0 and 3 modulo 4 and s + 1 in residues 1 and 2. "
                        + "An edgeless base attains it.")),
                    Paragraph(Text("Both the base and joined weights are zero, so the two sums "
                        + "of high labels at each attachment site agree. An active row has at "
                        + "least three neighbors. At base order n greater than zero, the first "
                        + "two high labels sum to 2n + 3, strictly larger than the third label "
                        + "n + 3. Orders below four are therefore infeasible.")),
                    Paragraph(Text("With one site, each nonisolated internal vertex has at least "
                        + "two internal neighbors, since every nonisolated joined vertex has at "
                        + "least three neighbors. At most three internal arcs would force a triangle "
                        + "on the three high vertices incident to the site. At each vertex the "
                        + "difference between the other two high labels would have magnitude equal "
                        + "to the site label. Three distinct real numbers cannot have all pairwise "
                        + "differences of equal magnitude.")),
                    Paragraph(Text("With two sites, each high vertex adjacent to a site has "
                        + "positive internal degree. At least three such vertices force two "
                        + "internal arcs. For four high labels, each nonzero balanced cross row "
                        + "has signs (+,-,-,+) or their negatives. Thus all four vertices have "
                        + "the same absolute cross contribution. Two internal arcs would form a "
                        + "matching on four vertices, where the absolute internal weight at each "
                        + "endpoint is its partner's distinct label. Hence three arcs are required.")),
                    Paragraph(Text("Every base has at least as many vertices as there are sites. "
                        + "With equality, every row is active, so the first high column has a "
                        + "sign of plus or minus one at each base vertex. Zero internal arcs "
                        + "force its signed sum of base labels to vanish. Modulo two, either sign "
                        + "contributes the base label itself, so the total s(s + 1)/2 must be even. "
                        + "That total is odd for residues 1 and 2 modulo 4, which excludes "
                        + "base order s in those residues.")),
                    Paragraph(Text("For one site take the directed cycle 3 to 4 to 5 to 6 to 3. "
                        + "Base label 2 receives from 3 and 6 and sends to 4 and 5. For two sites "
                        + "and four highs use arcs 4 to 3, 5 to 3, and 3 to 6. Base labels 1 "
                        + "and 2 each receive from 3 and 6 and send to 4 and 5. For two sites "
                        + "and at least five highs use arcs 4 to 3 and 3 to 7. Each site receives "
                        + "from 7 and sends to 3 and 4. All base graphs in these witnesses are "
                        + "edgeless. Additional high labels are isolated.")),
                    Paragraph(Text("For s at least three, start with equal-sum partitions "
                        + "1 + 2 = 3, 1 + 4 = 2 + 3, 1 + 3 + 4 = 2 + 6, and "
                        + "4 + 7 = 1 + 2 + 3 + 5 for three, four, five, and six sites respectively. "
                        + "An unused base label has sign zero. Append consecutive blocks of four "
                        + "base labels with signs (+,-,-,+), whose signed sum is zero. "
                        + "Give the four high labels signs (+,-,-,+). The products specify cross "
                        + "directions, so each weight factors through one of two vanishing signed "
                        + "sums. Both internal graphs are edgeless. For four highs this reaches "
                        + "base order R(s). Isolated high vertices extend the zero arc witness "
                        + "to larger ornament orders."))),
                DescribeRole.Theorem))));

    private static Formula Classification()
    {
        var s = F.Id("s");
        var k = F.Id("k");
        var counts = Call("Counts", s, k);
        var empty = Seq(Open, k, Sp, Lt, Sp, D(4), Close, Sp, To, Sp, counts, Sp, Eq, Sp, Emptyset);
        var one = Seq(s, Sp, Eq, Sp, D(1), Sp, To, Sp, D(4), Sp, Le, Sp, k, Sp, To, Sp,
            Call("IsLeast", counts, D(4)));
        var twoFour = Seq(s, Sp, Eq, Sp, D(2), Sp, To, Sp, k, Sp, Eq, Sp, D(4), Sp, To, Sp,
            Call("IsLeast", counts, D(3)));
        var twoFive = Seq(s, Sp, Eq, Sp, D(2), Sp, To, Sp, D(5), Sp, Le, Sp, k, Sp, To, Sp,
            Call("IsLeast", counts, D(2)));
        var three = Seq(D(3), Sp, Le, Sp, s, Sp, To, Sp, D(4), Sp, Le, Sp, k, Sp, To, Sp,
            Call("IsLeast", counts, D(0)));
        var order = Call("R", s);
        var sharp = Seq(D(3), Sp, Le, Sp, s, Sp, To, Sp, k, Sp, Eq, Sp, D(4), Sp, To, Sp,
            Open, Call("IsLeast", Call("ZeroBaseOrders", s, k), order), Sp, Land, Sp,
            new Formula.Relation(order, FormulaRelationOperator.MemberOf,
                Call("EdgelessZeroBaseOrders", s, k)), Close);
        return Seq(Forall, Sp, s, Comma, k, Colon, Sp, F.Id("Nat"), Comma, Sp, D(0), Sp, Lt, Sp,
            s, Sp, To, Sp, Open, Open, empty, Close, Sp, Land, Sp, Open, one, Close,
            Sp, Land, Sp, Open, twoFour, Close, Sp, Land, Sp, Open, twoFive, Close,
            Sp, Land, Sp, Open, three, Close, Sp, Land, Sp, Open, sharp, Close, Close);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}

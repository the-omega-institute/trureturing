using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments;

internal sealed class DDMOGBaseOrderClassificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All base orders admitting a generalized ornament with zero internal arcs.",
        H("Base orders for generalized DDMOG ornaments with zero internal arcs"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-generalized-zero-base-orders"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification.zero_base_orders_classification"),
            H("Exact base orders with zero internal ornament arcs"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("In the generalized attachment model of Definition 4.1 and "
                    + "equation (7), the join preserves the given consecutively labeled DDM base "
                    + "and gives the ornament the next k labels. A site is a base vertex incident "
                    + "to at least one cross arc. ZeroBaseOrders(s,k) gives the feasible base "
                    + "orders with exactly s sites and no internal ornament arcs. "
                    + "EdgelessZeroBaseOrders(s,k) also requires the base to have no arcs.")),
                Paragraph(Text("For s at least three and k at least four, both sets are upper "
                    + "intervals with the same endpoint L(s,k). The endpoint is s + 1 for k "
                    + "equal to four or five and s congruent to one or two modulo four. "
                    + "In every other case it is s.")),
                Paragraph(Text("There must be at least s base vertices. The four-high minima "
                    + "give the lower bound for k = 4 and supply the four-column constructions. "
                    + "For k = 5 in the exceptional residues, full attachment forces n = s "
                    + "at least five. Each site has a balanced row of five signs in "
                    + "{-1,0,1}. At n = 5 a nonzero total sign forces the weighted row sum to "
                    + "have that sign, and increasing n preserves it. The finite check at n = 5 "
                    + "also shows that every nonzero row of weight zero uses the second column. "
                    + "Its balanced signed sum of all base labels would make s(s + 1)/2 even, "
                    + "which is impossible in those residues.")),
                Paragraph(Text("For six high vertices take A = (1,-1,0,0,-1,1), "
                    + "B = (0,0,1,-1,-1,1), and C = A - B. At five sites use the rows "
                    + "A, -B, C, -A, B in increasing base-label order. At six sites use "
                    + "B, A, C, -B, -A, B. Repeating the four rows A, -A, -A, A preserves "
                    + "the zero column sums weighted by consecutive base labels and adds "
                    + "four sites.")),
                Paragraph(Text("Every witness row has zero signed count and zero signed "
                    + "offset sum. Appending isolated base vertices leaves the column sums "
                    + "unchanged and shifts all high labels by a common amount, preserving "
                    + "every row balance. Additional high vertices can be isolated too."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var s = F.Id("s");
        var k = F.Id("k");
        var interval = Call("Ici", Call("L", s, k));
        return Seq(Forall, Sp, s, Comma, k, Colon, Sp, F.Id("Nat"), Comma, Sp,
            D(3), Sp, Le, Sp, s, Sp, To, Sp, D(4), Sp, Le, Sp, k, Sp, To, Sp,
            Open, Call("ZeroBaseOrders", s, k), Sp, Eq, Sp, interval, Sp, Land, Sp,
            Call("EdgelessZeroBaseOrders", s, k), Sp, Eq, Sp, interval, Close);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}

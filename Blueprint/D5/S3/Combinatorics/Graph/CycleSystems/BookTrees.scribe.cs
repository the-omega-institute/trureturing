using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsBookTreesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/BookTrees.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Book cycle systems correspond bijectively to labelled trees on the spine-to-spine paths.",
        H("Exact enumeration of book cycle systems"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-book-count-exact"), DeclarationHandle.Create(Prefix + "book_count_exact"),
                H("Exact book count"), StatementSource.FromAuthor(Disp(BookCountExact())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The equality proves the enumeration clause of Conjecture 6.5."))), DescribeRole.Theorem),
            Paragraph(Text("Each member is a pair of path labels and becomes an edge. In a nonempty subfamily the exclusive path labels are exactly the degree-one vertices. A cycle subfamily has none, while a nonempty forest has at least two. There are n − 2 edges on n − 1 labels, so acyclicity forces a tree.")),
            Paragraph(Text("Conversely the edges of each labelled tree give a cycle system by the same leaf criterion. The two constructions recover their original objects. Apply CayleyCore.rootedCode at the direct spine path, count the possible functions and cancel the positive number of possible roots to obtain Cayley's formula."))),
        []));

    private static Formula BookCountExact()
    {
        var order = F.Id("n");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var count = Call("cycleSystemCount", Call("bookOn", order));
        var power = new Formula.Power(Subtract(order, D(1)), Subtract(order, D(3)));
        return Seq(Forall, Sp, Open, order, Colon, Sp, naturals, Close, Comma, Sp,
            D(3), Sp, Le, Sp, order, Sp, To, Sp, Equal(count, power));
    }
}

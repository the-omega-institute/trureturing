using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsBookDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/Book.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common spine edge and the two-edge paths through the page vertices partition the edges.",
        H("Circuits of a book graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-book-adjacency"), DeclarationHandle.Create(Prefix + "book"),
                H("The graph on the nested option carrier"), StatementSource.FromAuthor(BookDefinition()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two spine vertices are none and some none. The tip with index i is some (some i). The direct spine path has label none in Option (Fin m), and the path through tip i has label some i."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-book"), DeclarationHandle.Create(Prefix + "bookOn"),
                H("The book of order n"), StatementSource.FromAuthor(BookOnDefinition()), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For n at least three, bookOn n has a common spine edge and n − 2 triangular pages. The page tips are distinct and have degree two. The spine edge itself is one path between the two spine vertices."))), DescribeRole.Definition),
            Paragraph(Text("A circuit contains exactly two distinct spine-to-spine paths. A circuit that reaches a tip must use both of its incident edges, and degree two at a spine vertex then forces exactly two paths. Conversely two distinct paths give a triangle or a quadrilateral. This partitions every cycle-system member into whole path blocks."))),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Apply(string name, Formula arg) =>
        Seq(Name(name), Sp, Open, arg, Close);

    private static Formula Carrier(Formula size) =>
        Apply("Option", Apply("Option", Apply("Fin", size)));

    private static Formula BookOnDefinition()
    {
        var n = F.Id("n");
        var pages = Seq(n, Sp, Minus, Sp, D(2));
        return Disp(Seq(Forall, Sp, n, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            Apply("bookOn", n), Colon, Sp, Apply("SimpleGraph", Carrier(pages)),
            Sp, Colon, Eq, Sp, Apply("book", pages)));
    }

    private static Formula BookDefinition()
    {
        var m = F.Id("m");
        var x = F.Id("x");
        var y = F.Id("y");
        var i = F.Id("i");
        var j = F.Id("j");
        var none = Name("none");
        var adj = Seq(Open, Apply("book", m), Close, Dot, Name("Adj"), Sp, x, Sp, y);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, m, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                Apply("book", m), Colon, Sp, Apply("SimpleGraph", Carrier(m))),
            Seq(adj, Sp, Colon, Eq, Sp, Name("match"), Sp, x, Comma, Sp, y, Sp, Name("with")),
            Seq(Bar, Sp, none, Comma, Sp, none, Sp, Mapsto, Sp, Name("False")),
            Seq(Bar, Sp, none, Comma, Sp, Name("some"), Sp, F.Id("i"), Sp, Mapsto, Sp, Name("True")),
            Seq(Bar, Sp, Name("some"), Sp, F.Id("i"), Comma, Sp, none, Sp, Mapsto, Sp, Name("True")),
            Seq(Bar, Sp, Name("some"), Sp, i, Comma, Sp, Name("some"), Sp, j, Sp,
                Mapsto, Sp, i, Sp, Eq, Sp, none, Sp, Iff, Sp, j, Sp, Neq, Sp, none)
        ]));
    }
}

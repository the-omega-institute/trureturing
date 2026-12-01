using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsCorryConjecture65Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The connected triangular windmill on 49 vertices has strictly more cycle systems than the 49-vertex book.",
        H("A windmill refutes book maximality"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-maximality"), DeclarationHandle.Create(Prefix + "Conjecture65Maximality"),
                H("The maximality clause"), StatementSource.FromAuthor(Disp(Maximality())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every n at least three, every finite vertex type of cardinality n and every simple graph on it are quantified. The comparison makes no connectedness assumption on the competing graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 6.5"), StatementSource.FromAuthor(Disp(Claim())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The claim conjoins the exact count for the n-vertex book for every n at least three with the maximality clause over all n-vertex simple graphs."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of Conjecture 6.5"), StatementSource.FromAuthor(Disp(new Formula.Not(ExpandedClaim()))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The 24-blade triangular windmill is connected and has 49 vertices. Its 276 independent Boolean choices give at least 2^276 = 64^46 cycle systems. The book count at order 49 is 48^46. The strict inequality refutes maximality and hence the conjunction."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("corry-et-al-2025-book-cycle-system-maximality"), ResolutionKind.Refuted))),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Apply(string name, Formula arg) =>
        Seq(Name(name), Sp, Open, arg, Close);

    private static Formula Paren(Formula formula) => Seq(Open, formula, Close);

    private static Formula BookCount(Formula n) => Apply("cycleSystemCount", Apply("bookOn", n));

    private static Formula ForBookOrders(Formula body) =>
        Seq(Forall, Sp, F.Id("n"), Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            D(3), Sp, Le, Sp, F.Id("n"), Sp, To, Sp, body);

    private static Formula Enumeration()
    {
        var n = F.Id("n");
        return ForBookOrders(Seq(BookCount(n), Sp, Eq, Sp,
            new Formula.Power(Paren(Seq(n, Minus, D(1))), Seq(n, Minus, D(3)))));
    }

    private static Formula Maximality()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var n = F.Id("n");
        var graphComparison = Seq(
            Apply("cycleSystemCount", graph), Sp, Le, Sp, BookCount(n));
        return ForBookOrders(Seq(Forall, Sp, Paren(Seq(vertex, Colon, Sp, Name("Type"))), Sp,
            OpenBracket, Apply("Fintype", vertex), CloseBracket, Sp,
            OpenBracket, Apply("DecidableEq", vertex), CloseBracket, Sp,
            Paren(Seq(graph, Colon, Sp, Apply("SimpleGraph", vertex))), Comma, Sp,
            Name("Nat"), Dot, Name("card"), Sp, vertex, Sp, Eq, Sp, n, Sp, To, Sp, graphComparison));
    }

    private static Formula Claim() =>
        Seq(Paren(Enumeration()), Sp, Land, Sp, Name("Conjecture65Maximality"));

    private static Formula ExpandedClaim() =>
        Seq(Left, Open, new Formula.Aligned([Paren(Enumeration()), Seq(Land, Sp, Paren(Maximality()))]), Right, Close);
}

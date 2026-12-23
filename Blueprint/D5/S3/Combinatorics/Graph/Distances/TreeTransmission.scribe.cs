using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class TreeTransmissionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/TreeTransmission";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tree transmission changes and threshold bounds.",
        H("Tree transmission changes and threshold bounds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("treepath"),
                DeclarationHandle.Create(Module + ".treePath"),
                H("The unique tree path"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("x"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp, Comma, Sp,
                    Named("treePath"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp,
                    Close, Sp, Eq, Sp, Named("uniquePath"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("u"), Sp,
                    Comma, Sp, F.Id("x"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Use the chosen witness of the tree's unique path property between the two vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("treepath-ispath"),
                DeclarationHandle.Create(Module + ".treePath_isPath"),
                H("The chosen walk is a path"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("x"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp, Comma, Sp,
                    Named("IsPath"), Sp, Open, Sp, Named("treePath"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The chosen walk satisfies the path predicate from the unique path property."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-distance-of-mem"),
                DeclarationHandle.Create(Module + ".edge_distance_of_mem"),
                H("Moving toward a vertex across the cut"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("DecidableEq"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("v"), Sp, F.Id("x"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp,
                    Comma, Sp, Named("Adj"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp,
                    F.Id("v"), Sp, Close, Sp, Land, Sp, F.Id("v"), Sp, InMacro, Sp, Named("support"), Sp, Open, Sp,
                    Named("treePath"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp,
                    Close, Sp, Close, Sp, Implies, Sp, Named("dist"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Eq, Sp, Named("dist"), Sp, Open, Sp,
                    F.Id("G"), Sp, Comma, Sp, F.Id("v"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Plus, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "If the neighbor occurs on the path to the destination, traversing the edge reduces the "
                        + "remaining distance by one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-distance-of-notmem"),
                DeclarationHandle.Create(Module + ".edge_distance_of_notMem"),
                H("Moving away from a vertex across the cut"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("v"), Sp, F.Id("x"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp,
                    Comma, Sp, Named("Adj"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp,
                    F.Id("v"), Sp, Close, Sp, Land, Sp, F.Id("v"), Sp, Neg, Sp, Sp, Sp, InMacro, Sp,
                    Named("support"), Sp, Open, Sp, Named("treePath"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Close, Sp, Implies, Sp, Named("dist"), Sp,
                    Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("v"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Eq, Sp,
                    Named("dist"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp,
                    Close, Sp, Plus, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "If the neighbor is absent from the path to the destination, traversing the edge "
                        + "increases the remaining distance by one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("transmission"),
                DeclarationHandle.Create(Module + ".transmission"),
                H("Vertex transmission"),
                StatementSource.FromAuthor(Disp(TransmissionFormula())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/EdgeLabeling/tamurapalaciospetojevic2026asymmetry")),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Sum the shortest-path distances to all vertices, including distance zero at the "
                        + "starting vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("childside"),
                DeclarationHandle.Create(Module + ".childSide"),
                H("Vertices beyond the oriented cut"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("DecidableEq"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    OpenBracket, Sp, Named("Fintype"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("v"), Sp, F.Id("x"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp,
                    Comma, Sp, F.Id("x"), Sp, InMacro, Sp, Named("childSide"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Comma, Sp, F.Id("v"), Sp, Close, Sp, Leftrightarrow, Sp, F.Id("v"), Sp, InMacro, Sp,
                    Named("support"), Sp, Open, Sp, Named("treePath"), Sp, Open, Sp, F.Id("h"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "This finite set contains the destinations whose path from the first endpoint includes "
                        + "the second endpoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transmission-edge"),
                DeclarationHandle.Create(Module + ".transmission_edge"),
                H("Transmission difference across an edge"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("DecidableEq"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    OpenBracket, Sp, Named("Fintype"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp,
                    Named("IsTree"), Sp, Open, Sp, F.Id("G"), Sp, Close, Sp, Close, Sp, Comma, Sp, Forall, Sp,
                    Open, Sp, F.Id("u"), Sp, F.Id("v"), Sp, Colon, Sp, F.Id("V"), Sp, Close, Sp, Comma, Sp,
                    Named("Adj"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("u"), Sp, Comma, Sp, F.Id("v"), Sp,
                    Close, Sp, Implies, Sp, Named("transmission"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp,
                    F.Id("v"), Sp, Close, Sp, Minus, Sp, Named("transmission"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp,
                    F.Id("u"), Sp, Close, Sp, Eq, Sp, Named("card"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, Minus, Sp,
                    D(2), Sp, Cdot, Sp, Named("card"), Sp, Open, Sp, Named("childSide"), Sp, Open, Sp, F.Id("h"), Sp,
                    Comma, Sp, F.Id("u"), Sp, Comma, Sp, F.Id("v"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The change in transmission is the tree order minus twice the number of vertices on the "
                        + "destination side."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spread-threshold"),
                DeclarationHandle.Create(Module + ".spread_threshold"),
                H("Two-tail threshold bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("Fintype"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("h"), Sp, Colon, Sp, F.Id("V"), Sp, Rightarrow, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("A"), Sp, F.Id("B"), Sp,
                    Colon, Sp, Named("Finset"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, Close, Sp, Comma, Sp,
                    Forall, Sp, Open, Sp, F.Id("k"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, Alpha, Sp, Beta, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Named("card"), Sp, Open, Sp, F.Id("A"), Sp, Close, Sp, Eq, Sp, F.Id("k"), Sp,
                    Land, Sp, Named("card"), Sp, Open, Sp, F.Id("B"), Sp, Close, Sp, Eq, Sp, F.Id("k"), Sp,
                    Implies, Sp, new Formula.Subscript(Sum, Grp(F.Id("v"), Sp, InMacro, Sp, F.Id("A"))), Sp,
                    F.Id("h"), Sp, Open, Sp, F.Id("v"), Sp, Close, Sp, Minus, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("v"), Sp, InMacro, Sp, F.Id("B"))), Sp, F.Id("h"), Sp,
                    Open, Sp, F.Id("v"), Sp, Close, Sp, Leq, Sp, F.Id("k"), Sp, Cdot, Sp, Beta, Sp, Plus, Sp, Open, Sp,
                    Named("card"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, Minus, Sp, F.Id("k"), Sp, Close, Sp,
                    Cdot, Sp, Alpha, Sp, Minus, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("v"), Sp, InMacro, Sp, F.Id("V"))), Sp, Open, Sp,
                    Named("min"), Sp, Open, Sp, F.Id("h"), Sp, Open, Sp, F.Id("v"), Sp, Close, Sp, Comma, Sp,
                    Alpha, Sp, Close, Sp, Minus, Sp, Named("max"), Sp, Open, Sp, D(0), Sp, Comma, Sp, F.Id("h"), Sp,
                    Open, Sp, F.Id("v"), Sp, Close, Sp, Minus, Sp, Beta, Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The difference of any two equal-cardinality sums is bounded by the two thresholds and "
                        + "the full sum of capped heights minus upper excesses."))),
                DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
    private static Formula V => F.Id("V");
    private static Formula G => F.Id("G");
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, variable, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula FiniteGraph(Formula body) =>
        All(V, Named("Type"), Seq(OpenBracket, Call("Fintype", V), CloseBracket, Sp,
            All(G, Call("SimpleGraph", V), body)));

    private static Formula TransmissionFormula()
    {
        Formula v = F.Id("v"), x = F.Id("x");
        Formula sum = new Formula.Subscript(Sum, Grp(x, Sp, InMacro, Sp, V));
        return FiniteGraph(All(v, V, Seq(Call("transmission", G, v), Sp, Eq, Sp,
            sum, Sp, Call("dist", G, v, x))));
    }
}

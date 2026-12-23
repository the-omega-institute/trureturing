using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class ColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An interval coloring on a finite labeled vertex set gives a lower bound on the internal edges of a color matching.",
        H("Interval edge colorings and matching capacity"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-vertex"),
                DeclarationHandle.Create(Prefix + "Vertex"), H("Vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The vertices of an order-n graph have carrier Fin n."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-pair"),
                DeclarationHandle.Create(Prefix + "Pair"), H("Endpoint pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both coordinates belong to Fin n. Each included edge is stored with its smaller endpoint first."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-ends"),
                DeclarationHandle.Create(Prefix + "ends"), H("The endpoints of a pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite endpoint set consists of the two coordinates."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-coloring"),
                DeclarationHandle.Create(Prefix + "Coloring"), H("The coloring carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The edge set consists of increasing endpoint pairs. On those pairs the color function has values from 1 through span and takes every such value. Equal-colored edges sharing a vertex coincide. At each vertex and every natural color the incident spectrum is exactly the half-open interval between the supplied endpoints. Equal endpoints allow an empty spectrum. This representation includes disconnected graphs and isolated vertices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-truncate"),
                DeclarationHandle.Create(Prefix + "truncate"), H("Initial palette truncation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For k ≤ span retain exactly the edges with colors at most k. Keep the vertex set and the start of each interval. Clip each stop at k + 1."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-matching"),
                DeclarationHandle.Create(Prefix + "matching"), H("A color matching"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filter the edge set by the given color."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-active"),
                DeclarationHandle.Create(Prefix + "active"), H("Active vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take the union of the endpoint sets of the edges of the color matching."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-mem-active"),
                DeclarationHandle.Create(Prefix + "mem_active"), H("The active set and the spectrum"),
                StatementSource.FromAuthor(Disp(MemActiveStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A vertex is active at a color exactly when the color lies in its half-open interval."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-active-card"),
                DeclarationHandle.Create(Prefix + "active_card"), H("Counting the matching endpoints"),
                StatementSource.FromAuthor(Disp(ActiveCardStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The endpoint sets in a color matching are pairwise disjoint and every edge has two endpoints. The active set has twice as many vertices as the matching has edges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-inside"),
                DeclarationHandle.Create(Prefix + "inside"), H("Internal edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge is internal to S when both endpoints belong to S."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-weight-le-internal"),
                DeclarationHandle.Create(Prefix + "weight_le_internal"), H("A single triangular contribution"),
                StatementSource.FromAuthor(Disp(WeightLeInternalStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a set S of 2b vertices and a color t, assume the symmetric difference of S and the active vertices of t has size at most 2|x − y|. Each non-internal matching edge uses a distinct active vertex outside S. The weight at x with step b and coordinate y is then at most the number of internal edges of color t."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-coloring-sum-weight-le-cap"),
                DeclarationHandle.Create(Prefix + "sum_weight_le_cap"), H("The sum of the triangular contributions"),
                StatementSource.FromAuthor(Disp(SumWeightLeCapStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Apply the symmetric-difference estimate at each color t + 1 indexed by Fin span, with coordinate coord(t). For a set S of size 2b, disjoint color classes partition its internal edges. Simplicity bounds their number by b(2b − 1), which also bounds the sum of the weights."))), DescribeRole.Theorem))));

    private static Formula MemActiveStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            All("v", Call("Vertex", V("n")), All("t", V("Nat"), Iff(In(V("v"),
            Call("active", V("G"), V("t"))), And(Le(Call("first", V("G"), V("v")),
            V("t")), Lt(V("t"), Call("stop", V("G"), V("v"))))))))));

    private static Formula ActiveCardStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            All("t", V("Nat"), Eq(Call("card", Call("active", V("G"), V("t"))),
            Mul(Num(2), Call("card", Call("matching", V("G"), V("t")))))))));

    private static Formula WeightLeInternalStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            All("t", V("Nat"), All("x", V("Nat"), All("y", V("Nat"), All("b", V("Nat"),
            All("S", Call("Finset", Call("Vertex", V("n"))), Imp(And(Eq(Call("card",
            V("S")), Mul(Num(2), V("b"))), Le(Add(Call("card", Call("sdiff", V("S"),
            Call("active", V("G"), V("t")))), Call("card", Call("sdiff", Call("active",
            V("G"), V("t")), V("S")))), Mul(Num(2), Call("max", Sub(V("x"), V("y")),
            Sub(V("y"), V("x")))))), Le(Call("weight", V("x"), V("b"), V("y")),
            Call("Int", Call("card", Call("inside", V("S"), Call("matching", V("G"),
            V("t")))))))))))))));

    private static Formula SumWeightLeCapStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            All("coord", Arrow(Call("Fin", V("s")), V("Nat")), All("x", V("Nat"),
            All("b", V("Nat"), All("S", Call("Finset", Call("Vertex", V("n"))),
            Imp(And(Eq(Call("card", V("S")), Mul(Num(2), V("b"))), All("t", Call("Fin",
            V("s")), Le(Add(Call("card", Call("sdiff", V("S"), Call("active", V("G"),
            Add(Call("val", V("t")), Num(1))))), Call("card", Call("sdiff", Call("active",
            V("G"), Add(Call("val", V("t")), Num(1))), V("S")))), Mul(Num(2),
            Call("max", Sub(V("x"), App(V("coord"), V("t"))), Sub(App(V("coord"),
            V("t")), V("x"))))))), Le(SumOver("t", Call("Fin", V("s")), Call("weight",
            V("x"), V("b"), App(V("coord"), V("t")))), Mul(Call("Int", V("b")),
            Sub(Mul(Num(2), Call("Int", V("b"))), Num(1))))))))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula SumOver(string name, Formula type, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(V(name), Colon, type)), Sp, Seq(Open, body, Close));
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula In(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.And, Seq(Open, b, Close));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Iff, Seq(Open, b, Close));
}

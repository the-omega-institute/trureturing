using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class WellHuedTutteExposureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tight odd-component count gives a common matching barrier under simultaneous exposure.",
        H("Tutte deletion and simultaneous exposure"),
        Blocks(
            Entry("matching_verts_ncard", "Counting matched vertices", MatchingCount(),
                "Every vertex of the matching has degree one. Summing degrees on its finite vertex set " +
                "gives twice the number of edges.", DescribeRole.Theorem),
            Entry("exists_tight_odd_components", "A deletion set attaining the odd-component bound",
                TightCount(),
                "When a maximum matching leaves d < 2 exposed vertices, take A empty. The matching " +
                "bounds the number of odd components by d, and parity forces equality. For d ≥ 2, " +
                "adjoin d − 2 universal vertices. " +
                "A perfect matching would leave more than k original edges, so Mathlib's Tutte theorem " +
                "gives a violating deletion. The violation forces all added vertices into the deletion. " +
                "Parity raises the strict count to |A| + d, and accounting with the original matching " +
                "gives the opposite inequality.", DescribeRole.Theorem),
            Entry("SimultaneousExposure", "Exposure in every eligible small set", Exposure(),
                "For each set T of size r + 1, the condition applies if a matching supported outside T " +
                "has an edge count e with k ≤ e + 1. It requires a size-k matching leaving at least r vertices " +
                "of T unmatched.", DescribeRole.Definition),
            Entry("exists_barrier_of_exposure", "A common barrier with an independent complement",
                Barrier(),
                "At equality each odd component has exactly one vertex exposed or matched to the " +
                "deletion set. Even components are matched internally. Triple exposure implies pair exposure " +
                "when the order is at least 2k + 1. A matching of size k outside the pair already witnesses " +
                "pair exposure. A matching of size k − 1 leaves a vertex outside both its support and the pair. " +
                "Adjoining that vertex allows the triple test, which exposes at least one vertex of the pair. " +
                "The two tests exclude " +
                "an internal matched edge in an even component and an internal matched edge paired " +
                "with an exceptional vertex in an odd component. The remaining components are singletons. " +
                "The same tight count applies to each size-k matching, giving coverage and crossing.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string name, string title, Formula statement, string proof, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name == "SimultaneousExposure" ? "simultaneous-exposure" : name.Replace('_', '-')), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), role);

    private static Formula MatchingCount()
    {
        var m = Ident("M");
        return Scope(null, All("M", Call("Subgraph", Ident("H")),
            Seq(OpenBracket, Call("Finite", Call("verts", m)), CloseBracket, Sp,
                Imp(Call("IsMatching", m), Eq(Call("ncard", Call("verts", m)), Mul(D(2), EdgeCount(m)))))));
    }

    private static Formula TightCount()
    {
        var h = Ident("H");
        var a = Ident("A");
        var deleted = Call("deleteVerts", Call("topSubgraph", h), a);
        return MatchingScope(Some("A", Call("Set", Ident("V")),
            Eq(Call("ncard", Call("oddComponents", Call("coe", deleted))),
                Add(Call("ncard", a), P(Deficiency())))));
    }

    private static Formula Exposure()
    {
        var h = Ident("H");
        var k = Ident("k");
        var r = Ident("r");
        var t = Ident("T");
        var m = Ident("M");
        var n = Ident("N");
        var eligible = Some("M", Call("Subgraph", h), And(Call("IsMatching", m),
            And(Call("subset", Call("verts", m), Call("compl", t)), Le(k, Add(EdgeCount(m), D(1))))));
        var exposed = Some("N", Call("Subgraph", h), And(Call("IsMatching", n),
            And(Eq(EdgeCount(n), k), Le(r, Call("ncard", Call("diff", t, Call("verts", n)))))));
        return Scope(null, All("k", Ident("Nat"), All("r", Ident("Nat"),
            Iff(Call("SimultaneousExposure", h, k, r), All("T", Call("Set", Ident("V")),
                Imp(Eq(Call("ncard", t), Add(r, D(1))), Imp(eligible, exposed)))))));
    }

    private static Formula Barrier()
    {
        var v = Ident("V");
        var h = Ident("H");
        var k = Ident("k");
        var a = Ident("A");
        var n = Ident("N");
        var x = Ident("x");
        var y = Ident("y");
        var b = Call("compl", a);
        var cross = All("x", v, All("y", v, Imp(Call("Adj", n, x, y),
            Iff(Call("mem", x, a), Call("mem", y, b)))));
        var allMaximum = All("N", Call("Subgraph", h), Imp(Call("IsMatching", n),
            Imp(Eq(EdgeCount(n), k), And(Call("subset", a, Call("verts", n)), cross))));
        return MatchingScope(Imp(Le(D(2), Deficiency()),
            Imp(Call("SimultaneousExposure", h, k, D(2)),
                Some("A", Call("Set", v), And(Eq(Call("ncard", a), k),
                    And(Call("IsIndepSet", h, b), allMaximum))))));
    }

    private static Formula MatchingScope(Formula body)
    {
        var m = Ident("M");
        var n = Ident("N");
        var k = Ident("k");
        var subgraph = Call("Subgraph", Ident("H"));
        var maximum = All("N", subgraph, Imp(Call("IsMatching", n), Le(EdgeCount(n), k)));
        return Scope("Fintype", All("k", Ident("Nat"), All("M", subgraph,
            Imp(Call("IsMatching", m), Imp(Eq(EdgeCount(m), k),
                Imp(maximum, body))))));
    }

    private static Formula Scope(string? instance, Formula body)
    {
        var v = Ident("V");
        var graph = All("H", Call("SimpleGraph", v), body);
        return All("V", Ident("Type"), instance is null ? graph :
            Seq(OpenBracket, Call(instance, v), CloseBracket, Sp, graph));
    }

    private static Formula EdgeCount(Formula m) => Call("ncard", Call("edgeSet", m));
    private static Formula Deficiency() => Sub(Call("card", Ident("V")), Mul(D(2), Ident("k")));
    private static Formula Ident(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula P(Formula body) => Seq(Open, body, Close);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Iff, P(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
}

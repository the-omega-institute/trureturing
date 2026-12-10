using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class FortParametersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/FortParameters.";
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var f = F.Id("F");
        var t = F.Id("T");
        var s = F.Id("S");
        var p = F.Id("P");
        var u = F.Id("v");
        var x = F.Id("x");
        var y = F.Id("y");
        var n = F.Id("n");
        var r = F.Id("r");
        var w = F.Id("w");
        var sets = Call("Finset", v);
        var families = Call("Finset", sets);
        var weights = Seq(v, Sp, To, Sp, Real);
        Formula Context(Formula body) => Graph(v, Finite(v, g, body));
        Formula Adj(Formula left, Formula right) => Call("Adj", g, left, right);
        Formula Fort(Formula set) => Call("IsFort", g, set);
        Formula Hits(Formula set) => Call("IsFortTransversal", g, set);
        Formula Packing(Formula family) => Call("IsFortPacking", g, family);
        Formula Cover(Formula weight) => Call("FeasibleWeight", g, weight);
        Formula Card(Formula set) => Call("card", set);
        Formula Cost(Formula weight) => Call("cost", weight);
        Formula Meets(Formula left, Formula right) => Call("Nonempty", Call("inter", left, right));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Minimal forts, transversals, packings and real covers describe three zero-forcing parameters.",
            H("Fort parameters on finite graphs"),
            Blocks(
                Node("minimal-fort", "IsMinimalFort", "Inclusion-minimal forts",
                    Context(All("F", sets, Iff(Call("IsMinimalFort", g, f), And(Fort(f),
                    All("T", sets, Imp(Sub(t, f), Imp(Fort(t), Eq(t, f)))))))),
                    "No proper subset is a fort.", DescribeRole.Definition),
                Node("fort-transversal", "IsFortTransversal", "Fort transversals",
                    Context(All("S", sets, Iff(Hits(s), All("F", sets, Imp(Fort(f), Meets(s, f)))))),
                    "A transversal is a set that meets every fort.", DescribeRole.Definition),
                Node("fort-packing", "IsFortPacking", "Fort packings",
                    Context(All("P", families, Iff(Packing(p), And(All("F", sets, Imp(Mem(f, p), Fort(f))),
                    All("F", sets, All("T", sets, Imp(And(Mem(f, p), And(Mem(t, p), Ne(f, t))), Call("Disjoint", f, t)))))))),
                    "A packing consists of forts whose distinct members are pairwise disjoint.", DescribeRole.Definition),
                Node("packing-number", "fortPackingNumber", "Fort packing number",
                    Context(Eq(Call("ft", g), Call("sup", Call("packingSizes", g)))),
                    "The natural supremum ranges over cardinalities of all fort packings. The empty packing has size zero.", DescribeRole.Definition),
                Paragraph(Text("The fractional estimates use the all-fort feasibility predicate and objective in MojallalQuestion61Apex.")),
                Node("neighbor-membership", "mem_finiteNeighbors", "Finite neighborhood membership",
                    Context(All("v", v, All("x", v, Iff(Mem(x, Call("finiteNeighbors", g, u)), Adj(u, x))))),
                    "Membership in the finite neighborhood is adjacency.", DescribeRole.Theorem),
                Node("whole-vertex-fort", "univ_isFort", "The whole nonempty vertex set is a fort",
                    Context(WithInstance(Call("Nonempty", v), Fort(F.Id("univ")))),
                    "The set is nonempty and there is no outside vertex.", DescribeRole.Theorem),
                Node("fort-second-neighbor", "isFort_iff", "The second-neighbor criterion",
                    Context(All("F", sets, Iff(Fort(f), And(Call("Nonempty", f),
                    All("v", v, Imp(new Formula.Not(Mem(u, f)), All("x", v, Imp(Mem(x, f),
                        Imp(Adj(u, x), Exists("y", v, And(Mem(y, f), And(Adj(u, y), Ne(y, x))))))))))))),
                    "Any outside vertex with one fort neighbor must have a distinct second fort neighbor.", DescribeRole.Theorem),
                Node("minimal-fort-exists", "exists_minimalFort_subset", "A fort contains a minimal fort",
                    Context(All("F", sets, Imp(Fort(f), Exists("T", sets, And(Sub(t, f), Call("IsMinimalFort", g, t)))))),
                    "Choose a fort of least cardinality among the subsets of the given fort.", DescribeRole.Theorem),
                Node("forcing-iff-transversal", "isZeroForcing_iff_isFortTransversal", "Zero forcing is fort transversality",
                    Context(All("S", sets, Iff(Call("IsZeroForcing", g, Call("toSet", s)), Hits(s)))),
                    "Section 2 gives the equivalence. The Lean proof shows that a disjoint fort stays white and that the nonempty set left white after closure is a fort.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)),
                Node("forcing-upper-bound", "zeroForcingNumber_le_transversal_card", "A transversal bounds ordinary zero forcing",
                    Context(All("S", sets, Imp(Hits(s), Le(Call("Z", g), Card(s))))),
                    "Each transversal is an admissible initial black set.", DescribeRole.Theorem),
                Node("minimum-transversal", "exists_minimum_transversal", "A minimum transversal realizes the forcing number",
                    Context(Exists("S", sets, And(Hits(s), Eq(Card(s), Call("Z", g))))),
                    "The full vertex set forces and the attainable cardinalities have a minimum.", DescribeRole.Theorem),
                Node("packing-lower-bound", "packing_card_le_fortPackingNumber", "A packing gives a lower bound",
                    Context(All("P", families, Imp(Packing(p), Le(Card(p), Call("ft", g))))),
                    "Each packing contributes its cardinality to the bounded set of packing sizes.", DescribeRole.Theorem),
                Node("maximum-packing", "exists_maximum_packing", "A maximum packing exists",
                    Context(Exists("P", families, And(Packing(p), Eq(Card(p), Call("ft", g))))),
                    "Packing sizes form a nonempty bounded set of naturals.", DescribeRole.Theorem),
                Node("packing-upper-bound", "fortPackingNumber_le", "A uniform upper bound controls the packing number",
                    Context(All("n", Nat, Imp(All("P", families, Imp(Packing(p), Le(Card(p), n))), Le(Call("ft", g), n)))),
                    "Apply the bound to a maximum packing.", DescribeRole.Theorem),
                Node("indicator-is-cover", "isFractionalFortCover_indicator", "A transversal indicator is a fractional cover",
                    Context(All("S", sets, Imp(Hits(s), Cover(Call("indicator", s))))),
                    "Each fort contains at least one vertex of weight one. The other weights are zero or one.", DescribeRole.Theorem),
                Node("fractional-upper-bound", "fractionalZeroForcingNumber_le_cover_cost", "A cover gives a fractional upper bound",
                    Context(All("w", weights, Imp(Cover(w), Le(Call("Zstar", g), Cost(w))))),
                    "The cover contributes its total weight to the set of feasible costs.", DescribeRole.Theorem),
                Node("fractional-lower-bound", "le_fractionalZeroForcingNumber", "A uniform bound gives a fractional lower bound",
                    Context(All("r", Real, Imp(All("w", weights, Imp(Cover(w), Le(r, Cost(w)))), Le(r, Call("Zstar", g))))),
                    "All feasible costs are at least the given bound. The all-ones cover ensures feasibility.", DescribeRole.Theorem),
                Node("indicator-cost", "indicator_cost", "Cost of an indicator",
                    All("V", F.Id("Type"), WithInstance(Call("Fintype", v), WithInstance(Call("DecidableEq", v),
                    All("S", sets, Eq(Cost(Call("indicator", s)), Cast(Card(s))))))),
                    "Every member contributes one and every nonmember contributes zero.", DescribeRole.Theorem),
                Node("fractional-le-ordinary", "fractionalZeroForcingNumber_le_zeroForcingNumber", "Fractional zero forcing is bounded by ordinary zero forcing",
                    Context(Le(Call("Zstar", g), Cast(Call("Z", g)))),
                    "Section 2 gives this inequality. The Lean proof takes the indicator of a minimum transversal and casts its cardinality to the reals.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source))),
            []));
    }

    private static DocumentBlock Node(string id, string name, string title, Formula statement, string prose,
        DescribeRole role, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Ne(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Mem(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Sub(Formula left, Formula right) => Seq(left, Sp, Subseteq, Sp, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Iff(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Cast(Formula term) => Seq(Open, term, Sp, Colon, Sp, Real, Close);
    private static Formula WithInstance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Graph(Formula v, Formula body) => All("V", F.Id("Type"), All("G", Call("SimpleGraph", v), body));
    private static Formula Finite(Formula v, Formula g, Formula body) =>
        WithInstance(Call("Fintype", v), WithInstance(Call("DecidableEq", v),
            WithInstance(Call("DecidableRel", Call("Adj", g)), body)));
}

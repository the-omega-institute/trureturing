using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class CompatibleCollectionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/abiadghaseminezhad2026fortabundance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A universal exponential lower bound for the number of forts characterizes uniform polynomial growth of compatible collections.",
        H("Abiad and Ghasemi Nezhad’s Question 1"),
        Blocks(
            Node("forts", "forts", "Finite fort family", Forts(),
                "The filter uses the existing fort predicate on finite subsets. It requires nonemptiness and excludes exactly one neighbor inside the set at each outside vertex.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("empty-or-forts", "emptyOrForts", "Forts with the empty set adjoined", EmptyOrForts(),
                "Its cardinality is one plus the number of forts.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("compatibility", "IsCompatible", "Compatibility condition", Compatible(),
                "For a subcollection of the forts, nonemptiness and the displayed elimination condition give the paper’s definition.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("compatible-count", "compatibleCount", "Number of compatible collections", CompatibleCount(),
                "Taking the powerset of the fort family restricts each member to a fort. The filter then retains exactly the source-compatible collections.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("component-product", "card_emptyOrForts_eq_prod", "Connected component product", ComponentProduct(),
                "Each neighbor of a vertex lies in its own component, so restriction preserves its selected-neighbor count. Restriction and union give inverse maps on the empty-or-fort families. For the empty graph the product is one.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("exponential-bound", "two_pow_card_le", "Universal seventh-power bound", ExponentialBound(),
                "On a connected graph of order at least three, take a largest independent set in the degree-at-least-two vertices, then a largest independent set in the remainder. The first allows arbitrary omissions. Outside the leaves and both independent sets, each vertex has two distinct neighbors inside, so any subset of those outside vertices can be added. Reserve one leaf per support vertex and extend subsets of the other leaves by choosing the reserved leaf exactly when its support sees an odd number of selected leaves. The three injections with multiplicities four, two and one give the bound. Connected cases of order at most two use the empty and full sets. The component product extends the inequality to every finite simple graph.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("question-one", "result", "Uniform polynomial growth", Result(),
                "Every singleton fort collection is compatible. For any polynomial of degree at most d, choose a natural C above the sum of the absolute coefficients. Its values at natural orders n are at most C times (n + 1) to the power d, which is itself a polynomial. The seventh power of this bound after adding one is eventually smaller than two to the power n. For orders bounded by N, counting all nonempty subcollections supplies the uniform constant 2^(2^N − 1) − 1. The classification concerns arbitrary forts. The Hicks et al. question concerns minimal forts.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("abiad-ghasemi-nezhad-2026-compatible-fort-collections"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string name, string title, Formula formula, string text,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(text))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Bound(Formula name, Formula type) => Paren(Seq(name, Sp, Colon, Sp, type));
    private static Formula Pi(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Bound(F.Id(name), type), Comma, Sp, body);
    private static Formula Eqf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Paren(a), op, Paren(b));
    private static Formula Mem(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Card(Formula value) => Call("card", value);
    private static Formula Pow(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));
    private static Formula Apply(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula WithGraph(Formula body) =>
        All("V", F.Id("Type"), Instance(Call("Fintype", F.Id("V")),
            All("G", Call("SimpleGraph", F.Id("V")), body)));

    private static Formula Forts()
    {
        Formula g = F.Id("G");
        return WithGraph(Eqf(Call("forts", g), Call("filter", Call("IsFort", g), F.Id("univ"))));
    }

    private static Formula EmptyOrForts()
    {
        Formula g = F.Id("G");
        return WithGraph(Eqf(Call("emptyOrForts", g), Call("insert", Emptyset, Call("forts", g))));
    }

    private static Formula Compatible()
    {
        Formula v = F.Id("V"), c = F.Id("C"), a = F.Id("A"), b = F.Id("B"), x = F.Id("x"), f = F.Id("F");
        Formula vertexSet = Call("Finset", v);
        Formula Implies(Formula lhs, Formula rhs) => Logic(lhs, FormulaLogicOperator.Implies, rhs);
        Formula And(Formula lhs, Formula rhs) => Logic(lhs, FormulaLogicOperator.And, rhs);
        Formula Diff() => Seq(a, Sp, Neq, Sp, b);
        Formula intersection = Call("inter", a, b);
        Formula union = Seq(a, Sp, Cup, Sp, b);
        Formula member = Some("F", vertexSet, And(Mem(f, c), Seq(f, Sp, Subseteq, Sp, Call("erase", union, x))));
        Formula elimination = All("A", vertexSet, Implies(Mem(a, c),
            All("B", vertexSet, Implies(Mem(b, c), Implies(Diff(),
                All("x", v, Implies(Mem(x, intersection), member)))))));
        return All("V", F.Id("Type"), All("C", Call("Finset", vertexSet),
            Logic(Call("IsCompatible", c), FormulaLogicOperator.Iff, And(Call("Nonempty", c), elimination))));
    }

    private static Formula CompatibleCount()
    {
        Formula g = F.Id("G");
        return WithGraph(Eqf(Call("compatibleCount", g),
            Card(Call("filter", F.Id("IsCompatible"), Call("powerset", Call("forts", g))))));
    }

    private static Formula ComponentProduct()
    {
        Formula g = F.Id("G"), c = F.Id("c"), component = Call("ConnectedComponent", g);
        Formula product = Seq(Prod, Underscore, Grp(Seq(c, Sp, Colon, Sp, component)), Sp,
            Card(Call("emptyOrForts", Call("toSimpleGraph", c))));
        return WithGraph(Instance(Call("Fintype", component), Instance(Pi("c", component, Call("Fintype", c)),
            Eqf(Card(Call("emptyOrForts", g)), product))));
    }

    private static Formula ExponentialBound() => WithGraph(Le(Pow(D(2), Card(F.Id("V"))),
        Pow(Card(Call("emptyOrForts", F.Id("G"))), D(7))));

    private static Formula Result()
    {
        Formula iota = F.Id("I"), i = F.Id("i"), w = F.Id("W"), g = F.Id("G"), c = F.Id("C"),
            d = F.Id("d"), n = F.Id("N"), nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula vertexType = Apply(w, i);
        Formula order = Card(vertexType);
        Formula polynomial = new Formula.Binary(c, FormulaBinaryOperator.Multiply,
            Pow(Paren(new Formula.Binary(order, FormulaBinaryOperator.Add, D(1))), d));
        Formula left = Some("C", nat, Some("d", nat,
            All("i", iota, Le(Call("compatibleCount", Apply(g, i)), polynomial))));
        Formula right = Some("N", nat, All("i", iota, Le(order, n)));
        return All("I", F.Id("Type"), All("W", Paren(Seq(iota, Sp, To, Sp, F.Id("Type"))),
            Instance(Pi("i", iota, Call("Fintype", vertexType)),
                All("G", Paren(Pi("i", iota, Call("SimpleGraph", vertexType))),
                    Logic(left, FormulaLogicOperator.Iff, right)))));
    }
}

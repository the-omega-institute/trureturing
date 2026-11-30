using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandProblem214cDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/HooshmandProblem214c.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");
    private static readonly Formula HType = F.Id("H");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula Diffs = F.Id("D");
    private static readonly Formula B = F.Id("b");
    private static readonly Formula Group = F.Id("group");
    private static readonly Formula FRun = F.Id("f");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Integers = Seq(Mathbb, Grp(F.Id("Z")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive finite stopping indices all occur on one subset, with either choice of infinite behavior.",
        H("Hooshmand's Problem 2.14(c)"),
        Blocks(
            Describe.Lean(DescribeId.Create("hooshmand-214c-difference-set"),
                DeclarationHandle.Create(Prefix + "exists_nonempty_sub_self_eq"),
                H("Prescribed differences with a spare integer coordinate"),
                StatementSource.FromAuthor(Disp(DifferenceSetFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Enumerate the prescribed set D. For a displacement of height t, place two points with that difference "
                    + "in an interval of integer heights of width |t|. Start the next interval one unit beyond the last endpoint. "
                    + "Differences within a block are zero or the enumerated displacement with either sign. "
                    + "Between blocks all differences have nonzero height and therefore already belong to D. "
                    + "Each displacement in D occurs within its own block. "
                    + "Hooshmand's Proposition 2.3 also places pairs, using a strict cardinal inequality for the forbidden set. "
                    + "Here the integer coordinate gives the separation even when the forbidden set is countably infinite."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hooshmand-214c-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Both exact RSFA number spectra"), StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the same countably infinite abelian carrier in both branches. In additive coordinates it is the direct "
                        + "sum of one cyclic factor of each order at least two, followed by two integer coordinates. "
                        + "The forbidden differences are the nonzero points on the cyclic axes, together with the nonzero points "
                        + "on the first integer axis when b is true. All forbidden differences have last coordinate zero. "
                        + "The prescribed-difference theorem realizes their complement as A − A. On the multiplicative form "
                        + "of the group, membership in the right translate by g is exactly the condition that x − g lies in A − A.")),
                    Paragraph(Text(
                        "A bijective enumeration of an allowed axis is greedy. A point outside the forbidden set is covered by "
                        + "the choice zero. A forbidden point on the chosen axis is covered by itself. For a point on a different "
                        + "axis, subtract a nonzero choice on the chosen axis to obtain a difference with two nonzero projections. "
                        + "Every full allowed axis therefore covers the group. A later point witnesses the gap after any proper prefix. "
                        + "The axis of order N + 1 attains every positive N. A nonzero point of the order-two axis added to a sole "
                        + "choice is uncovered, which excludes index zero.")),
                    Paragraph(Text(
                        "In the false branch, differences from the first choice lie on individual finite axes. The axis of the "
                        + "second choice is forced for all later differences because distinct axes give a mixed difference. "
                        + "The choices are distinct, so they cannot yield a sequence indexed by all natural numbers in that finite axis. "
                        + "In the true branch, enumerate the first integer axis bijectively. The enumeration is greedy, every finite "
                        + "prefix has a gap, and the full range covers. The same subset in each branch supplies every finite index "
                        + "and the stated infinite behavior.")),
                    Paragraph(Text(
                        "The RSFA predicates from Problem 2.14(b) use the least covering index N, so a finite run makes N + 1 choices. "
                        + "Greedy means that each choice avoids all earlier right translates. The maximal infinite predicate also "
                        + "requires injectivity, a gap after each finite prefix, and a cover by the entire range. "
                        + "Lemma 2.9 and Theorem 2.12(a–b) relate these run conditions to directness and right subfactors."))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hooshmand-2026-problem-2-14c"), ResolutionKind.Proved))),
        []));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula quantifier, Formula x, Formula type, Formula body) =>
        Seq(quantifier, Sp, Par(Seq(x, Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(Formula x, Formula type, Formula body) => Bind(Forall, x, type, body);
    private static Formula Some(Formula x, Formula type, Formula body) => Bind(Exists, x, type, body);
    private static Formula Instance(string name, Formula type) => Seq(OpenBracket, Call(name, type), CloseBracket);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.And, Par(y));
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Implies, Par(y));
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Iff, Par(y));
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula AtMost(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Member(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.MemberOf, y);
    private static Formula Negated(Formula x) => Seq(Neg, Sp, Par(x));
    private static Formula Binary(Formula x, FormulaBinaryOperator operation, Formula y) =>
        new Formula.Binary(x, operation, y);
    private static Formula RunOn(Formula domain) => new Formula.TypeArrow(domain, G);

    private static Formula DifferenceSetFormula()
    {
        var ambient = Seq(HType, Sp, Times, Sp, Integers);
        var sets = Call("Set", Par(ambient));
        var d = F.Id("d");
        var symmetric = All(d, ambient, Imp(Member(d, Diffs), Member(Seq(Minus, d), Diffs)));
        var height = Seq(d, Dot, D(2));
        var includesHeights = All(d, ambient, Imp(
            new Formula.Relation(height, FormulaRelationOperator.NotEqual, D(0)), Member(d, Diffs)));
        var realizes = Some(A, sets, And(Call("Nonempty", A),
            Eq(Binary(A, FormulaBinaryOperator.Subtract, A), Diffs)));
        var condition = All(Diffs, sets, Imp(Member(D(0), Diffs),
            Imp(symmetric, Imp(includesHeights, realizes))));
        return Seq(Forall, Sp, Par(Seq(HType, Colon, Sp, Named("Type"), Sp, F.Id("u"))), Sp,
            Instance("AddCommGroup", HType), Sp, Instance("Countable", HType), Comma, Sp, condition);
    }

    private static Formula ResultFormula()
    {
        var stop = F.Id("N");
        var n = F.Id("n");
        var i = F.Id("i");
        var x = F.Id("x");
        var fin = Call("Fin", Binary(stop, FormulaBinaryOperator.Add, D(1)));
        var finite = All(stop, Naturals,
            Iff(Some(FRun, RunOn(fin), Call("FiniteRSFA", G, Group, A, stop, FRun)), AtMost(D(1), stop)));
        var diffs = Binary(new Formula.Power(A, Seq(Minus, D(1))), FormulaBinaryOperator.Multiply, A);
        var translate = Binary(Par(diffs), FormulaBinaryOperator.Multiply,
            Seq(OpenBrace, Apply(FRun, i), CloseBrace));
        var gaps = All(n, Naturals, Some(x, G,
            All(i, Naturals, Imp(AtMost(i, n), Negated(Member(x, translate))))));
        var enabled = Eq(B, Named("true"));
        var infinite = Iff(Some(FRun, RunOn(Naturals), And(Call("Greedy", A, FRun), gaps)), enabled);
        var maximal = Imp(enabled, Some(FRun, RunOn(Naturals), Call("InfiniteMaximalRSFA", G, Group, A, FRun)));
        var subset = Some(A, Call("Set", G), And(Call("Nonempty", A), And(finite, And(infinite, maximal))));
        return All(B, Named("Bool"), Some(G, Named("Type"),
            Some(Group, Call("CommGroup", G), Some(F.Id("count"), Call("Countable", G),
                Some(F.Id("infinite"), Call("Infinite", G), subset)))));
    }
}

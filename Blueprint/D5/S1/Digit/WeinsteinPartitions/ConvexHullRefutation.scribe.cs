using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit.WeinsteinPartitions;

internal sealed class ConvexHullRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/weinstein2018notes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At i = 9 the full Fibonacci partition graph reaches height eight, whereas the "
            + "points specified in Conjecture 9.1 of arXiv v13 have height at most seven.",
        H("Convex hulls of Fibonacci partition counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weinstein-v13-convex-hull-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 9.1 with the arXiv v13 cutoff"),
                StatementSource.FromAuthor(HullFormula(refuted: false)),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Write f(i) = Nat.fib (i + 1), so f(0) = f(1) = 1. The count F(n) "
                        + "is the number of finite sets of indices j ≥ 1 whose Fibonacci "
                        + "weights sum to n. A set records each unordered partition once. "
                        + "The domain interval(i) is the closed integer interval with endpoints "
                        + "L = f(i) − 1 and R = f(i + 1) − 1. The image map point sends an "
                        + "integer n to (n, F(n.toNat)) in the real plane.")),
                    Paragraph(Text(
                        "For r = 1 or 2, B_r(i) consists of b_r(i,q) and its reflection "
                        + "ρ_i(b_r(i,q)) for every natural q from 1 through floor(i/2) − 2. "
                        + "Here b_1(i,q) = L + f(q)^2, "
                        + "b_2(i,q) = L + f(q)f(q+1) + 2(−1)^(q+1), and "
                        + "ρ_i(n) = f(i+2) − 2 − n. The set displayed(i) contains L, R, "
                        + "and B_1(i) for odd i. For even i it also contains B_2(i). "
                        + "All these abscissas lie in interval(i), which contains only "
                        + "positive integers when i > 7. On this range n.toNat preserves n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weinstein-v13-convex-hull-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A separating half-plane at i = 9"),
                StatementSource.FromAuthor(HullFormula(refuted: true)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At i = 9, the endpoints are 54 and 88, the cutoff gives q = 1, 2, "
                        + "and the odd branch adds B_1(9) to the endpoints. Its base abscissas "
                        + "are 54 + 1^2 = 55 and 54 + 2^2 = 58. Reflection n ↦ 142 − n "
                        + "gives 87 and 84, respectively. In increasing order the six "
                        + "displayed abscissas are 54, 55, 58, 84, 87, 88 and their heights "
                        + "are 1, 5, 7, 7, 5, 1. The full graph also contains (63, 8).")),
                    Paragraph(Text(
                        "For each n, any part of a partition has weight f(j) ≤ n, since all "
                        + "weights are nonnegative. The inequality j ≤ f(j) also bounds its "
                        + "index by n. Thus the partitions are exactly the subsets of the "
                        + "eligible indices 1 ≤ j ≤ n with f(j) ≤ n whose weights sum to n. "
                        + "For the seven inputs here the counts are the coefficients at "
                        + "their respective degrees in the product of (1 + x^a) over the "
                        + "parts a = 1, 2, 3, 5, 8, 13, 21, 34, 55. The next part is 89. "
                        + "The Lean proof uses the equivalent finite subset enumeration to "
                        + "bound each displayed height by seven and compute F(63) = 8.")),
                    Paragraph(Text(
                        "The convex half-plane y ≤ 7 contains every displayed point and "
                        + "therefore its convex hull. The full hull contains (63, 8) by "
                        + "inclusion of the generating graph in its hull. Since the displayed "
                        + "points lie in the full graph, the containment of hulls is strict "
                        + "at i = 9, contradicting the universal equality."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("weinstein-2018-v13-conjecture-9-1-convex-hull"),
                    ResolutionKind.Refuted)))));

    private static Formula HullFormula(bool refuted)
    {
        Formula i = F.Id("i"), n = F.Id("n"), q = F.Id("q"), r = F.Id("r");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var left = Seq(Fib(i), Minus, D(1));
        var right = Seq(Fib(Seq(i, Plus, D(1))), Minus, D(1));
        var coordinates = Seq(Open, n, Comma, App(F.Id("F"), Call("toNat", n)), Close);
        var fullPoints = SetWhere(coordinates,
            Seq(n, InMacro, new Formula.Integers(), Comma, Sp,
                ClosedBounds(left, n, right)));
        var designated = new Formula.Subscript(F.Id("D"), i);
        var designatedPoints = new Formula.SetBuilder(coordinates, n, designated);
        var equality = Equal(Hull(fullPoints), Hull(designatedPoints));
        var proposition = new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create("i"), naturals)],
            new Formula.Logic(
                new Formula.Relation(D(7), FormulaRelationOperator.LessThan, i),
                FormulaLogicOperator.Implies, equality));

        var range = new Formula.Subscript(F.Id("Q"), i);
        var reflected = new Formula.Subscript(Rho, i);
        var baseIndex = App(new Formula.Subscript(F.Id("b"), r), i, q);
        var cutoff = new Formula.Floor(new Formula.Fraction(i, D(2)));
        var bases = new Formula.SetBuilder(baseIndex, q, range);
        var reflections = new Formula.SetBuilder(App(reflected, baseIndex), q, range);
        var oddIndices = Seq(new Formula.SetLiteral([left, right]), Cup, ReflectedIndices(D(1), i));
        var evenIndices = Seq(oddIndices, Cup, ReflectedIndices(D(2), i));
        var parity = new Formula.Modulo(i, D(2));

        return Disp(new Formula.Aligned([
            Seq(Amp, refuted ? new Formula.Not(proposition) : proposition),
            Seq(Amp, F.Text, Grp(F.Id("where"))),
            Seq(Amp, Equal(Fib(i),
                App(Seq(Operatorname, Grp(F.Id("Nat"), Dot, F.Id("fib"))), Seq(i, Plus, D(1))))),
            Seq(Amp, PartitionCount(n, naturals)),
            Seq(Amp, Equal(range, SetWhere(q,
                Seq(q, InMacro, naturals, Comma, Sp, ClosedBounds(D(1), q, Seq(cutoff, Minus, D(2))))))),
            Seq(Amp, Equal(App(reflected, n), Seq(Fib(Seq(i, Plus, D(2))), Minus, D(2), Minus, n))),
            Seq(Amp, Equal(App(new Formula.Subscript(F.Id("b"), D(1)), i, q),
                Seq(left, Plus, new Formula.Power(Fib(q), D(2))))),
            Seq(Amp, Equal(App(new Formula.Subscript(F.Id("b"), D(2)), i, q),
                Seq(left, Plus, Fib(q), Cdot, Sp, Fib(Seq(q, Plus, D(1))), Plus, D(2), Cdot,
                    new Formula.Power(new Formula.Negate(D(1)), Seq(q, Plus, D(1)))))),
            Seq(Amp, Equal(ReflectedIndices(r, i), Seq(bases, Cup, reflections)),
                Comma, Quad, Sp, r, InMacro, new Formula.SetLiteral([D(1), D(2)])),
            Seq(Amp, Equal(designated, oddIndices), Quad, F.Text, Grp(F.Id("if")), Quad, Sp, Equal(parity, D(1))),
            Seq(Amp, Equal(designated, evenIndices), Quad, F.Text, Grp(F.Id("if")), Quad, Sp, Equal(parity, D(0))),
        ]));
    }

    private static Formula PartitionCount(Formula n, Formula naturals)
    {
        Formula set = F.Id("S"), j = F.Id("j");
        var positiveNaturals = new Formula.Subscript(naturals, Seq(F.Ge, D(1)));
        var weight = Seq(new Formula.Subscript(Sum, Seq(j, InMacro, Sp, set)), Thin, Fib(j));
        var partitions = SetWhere(set,
            Seq(set, InMacro, Call("Finset", positiveNaturals), Comma, Sp, Equal(weight, n)));
        return Seq(Equal(App(F.Id("F"), n), new Formula.Absolute(partitions)),
            Comma, Quad, Sp, n, InMacro, naturals);
    }

    private static Formula SetWhere(Formula element, Formula condition) =>
        Seq(Left, OpenBrace, element, Sp, Mid, Sp, condition, Right, CloseBrace);

    private static Formula ClosedBounds(Formula lower, Formula value, Formula upper) =>
        new Formula.RelationChain(FormulaRelationOperator.LessThanOrEqual, [lower, value, upper]);

    private static Formula Fib(Formula index) => new Formula.Subscript(F.Id("f"), index);

    private static Formula ReflectedIndices(Formula family, Formula i) =>
        App(new Formula.Subscript(F.Id("B"), family), i);

    private static Formula Hull(Formula points) =>
        App(new Formula.Subscript(Seq(Operatorname, Grp(F.Id("conv"))), Seq(Mathbb, Grp(F.Id("R")))),
            points);

    private static Formula Call(string name, params Formula[] arguments) =>
        App(Seq(Operatorname, Grp(F.Id(name))), arguments);

    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}

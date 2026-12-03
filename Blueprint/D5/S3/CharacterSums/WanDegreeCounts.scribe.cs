using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.CharacterSums;

internal sealed class WanDegreeCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/CharacterSums/WanDegreeCounts.";
    private static readonly LibraryNoteRef Wan =
        LibraryNoteRef.Create("D5/L/CharacterSums/wan2026kloosterman");
    private static readonly LibraryNoteRef Delsarte =
        LibraryNoteRef.Create("D5/L/CharacterSums/delsarte1975subfield");
    private static readonly LibraryNoteRef MacWilliams =
        LibraryNoteRef.Create("D5/L/CharacterSums/macwilliams1977completeweights");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized balanced-composition coefficient determines every cumulative and exact-degree count.",
        H("Wan’s Vanishing Character-Sum Counts at Each Degree"),
        Blocks(
            Node("balancedComposition", "Balanced prime-field composition", BalancedComposition(),
                "The exponent at each prime-field symbol is the natural-number quotient of the word length by p.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Wan)),
            Node("ReflectedWord", "Reflected dual word", ReflectedWord(),
                "Below q−1, all coefficients of the embedded interpolant outside the reflected support vanish. "
                    + "At and above q−1 the only reflected word is zero.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Delsarte)),
            Node("cumulativeFormula", "Normalized balanced Fourier coefficient", CumulativeFormula(),
                "Let q be the cardinality of F, m its extension degree over the prime field and d the number of supported labels. "
                    + "Extract the balanced composition coefficient from the Fourier sum over reflected words. "
                    + "Divide by the dual size p^(q−d) and multiply by the lift count p^(m(r+1)−d).",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Delsarte, MacWilliams)),
            Node("problem_5_2", "Cumulative and exact-degree vanishing counts", Problem52(),
                "Use the absolute trace to the prime field and a nontrivial prime-field additive character. "
                    + "The counts refer to polynomial degree before evaluation, with cardinalities cast into the character field for the cumulative and positive-degree equalities. "
                    + "Balance of trace multiplicities is equivalent to vanishing. Each balanced trace word has the same number of polynomial lifts. "
                    + "Separating degrees at most r from degree r+1 gives the exact positive-degree counts. "
                    + "At the last cutoff the sole dual word gives the multinomial in (5.1). "
                    + "For the published range, use the zero clause at degree zero and the successor clause at the predecessor of each positive degree. "
                    + "The finite coefficient expression can have exponentially many dual summands.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Wan, Delsarte, MacWilliams),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wan-2026-vanishing-character-sum-degree-counts"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? claim = null) => Describe.Lean(
        DescribeId.Create("wandegreecounts-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), role, claim);

    private static Formula BalancedComposition()
    {
        var p = F.Id("p");
        var n = F.Id("n");
        var a = F.Id("a");
        return A("p", N, A("n", N, A("a", C("ZMod", p),
        Impl(NotEq(p, D(0)), E(C("balanced", p, n, a), C("div", n, p))))));
    }

    private static Formula ReflectedWord()
    {
        var p = F.Id("p");
        var field = F.Id("F");
        var r = F.Id("r");
        var u = F.Id("u");
        var j = F.Id("j");
        var last = C("last", field);
        var supported = A("j", N, Impl(Outside(j, C("dualLabels", C("ZMod", p), field, r)),
        E(C("coeff", C("interpolate", C("embed", C("ZMod", p), field, u)), j), D(0))));
        return A("p", N, A("F", T, A("r", N, A("u", Arrow(field, C("ZMod", p)),
        Impl(Both(C("prime", p), C("finiteFieldOfCharacteristic", field, p)),
        IfAndOnlyIf(C("reflectedWord", p, field, r, u),
        Both(Impl(L(r, last), supported), Impl(Q(last, r), E(u, D(0))))))))));
    }

    private static Formula CumulativeFormula()
    {
        var p = F.Id("p");
        var field = F.Id("F");
        var target = F.Id("E");
        var r = F.Id("r");
        var z = F.Id("z");
        var a = F.Id("a");
        var x = F.Id("x");
        var u = F.Id("u");
        var q = QCard(field);
        var m = C("finrank", C("ZMod", p), field);
        var d = QCard(C("orbitLabels", C("ZMod", p), field, r));
        var term = Mul(Pow(z, C("val", Mul(C("eval", u, x), a))), C("variable", a));
        var transform = SumAt(Cond(u, C("reflectedWord", p, field, r, u)),
        ProdAt(InSet(x, field), SumAt(InSet(a, C("ZMod", p)), term)));
        var coefficient = C("coeff", transform, C("balanced", p, q));
        var lifts = Pow(p, Sub(Mul(m, PlusOne(r)), d));
        return A("p", N, A("F", T, A("E", T, A("z", target, A("r", N,
        Impl(Both(C("prime", p), C("finiteFieldOfCharacteristic", field, p), C("field", target)),
        E(C("U", p, field, z, r), Mul(lifts, new Formula.Fraction(coefficient, Pow(p, Sub(q, d)))))))))));
    }

    private static Formula Problem52()
    {
        var p = F.Id("p");
        var field = F.Id("F");
        var target = F.Id("E");
        var character = F.Id("psi");
        var r = F.Id("r");
        var f = F.Id("f");
        var x = F.Id("x");
        var q = QCard(field);
        var degree = C("degree", f);
        var vanishes = E(SumAt(InSet(x, field),
        C("eval", character, C("trace", C("ZMod", p), field, C("eval", f, x)))), D(0));
        Formula Count(Formula condition) => QCard(Bag(Cond(f,
        Both(InSet(f, C("polynomials", field)), condition, vanishes))));
        Formula U(Formula cutoff) => C("U", p, field, C("eval", character, D(1)), cutoff);
        var cumulative = A("r", N, E(Count(Q(degree, r)), U(r)));
        var zero = Both(E(Count(E(degree, D(0))), D(0)), E(U(D(0)), D(0)));
        var exact = A("r", N, E(Count(E(degree, PlusOne(r))), Sub(U(PlusOne(r)), U(r))));
        var terminal = E(U(Sub(q, D(1))), Mul(Pow(C("div", q, p), q),
        C("multinomial", C("ZMod", p), C("div", q, p))));
        return A("p", N, A("F", T, A("E", T, A("psi", C("addChar", C("ZMod", p), target),
        Impl(Both(C("prime", p), C("finiteFieldOfCharacteristic", field, p),
        C("charZeroField", target), NotEq(character, D(1))),
        Both(cumulative, zero, exact, terminal))))));
    }

    private static Formula A(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula T => F.Id("Type");

    private static Formula E(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);

    private static Formula L(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThan, y);

    private static Formula Q(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);

    private static Formula NotEq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.NotEqual, y);

    private static Formula Impl(Formula x, Formula y) => Seq(x, Sp, Implies, Sp, y);

    private static Formula Both(params Formula[] formulas) =>
        Seq(formulas.SelectMany((formula, index) => index == 0
            ? new Formula[] { Open, formula, Close }
            : new Formula[] { Sp, Land, Sp, Open, formula, Close }).ToArray());

    private static Formula IfAndOnlyIf(Formula x, Formula y) => Seq(x, Sp, Iff, Sp, y);

    private static Formula PlusOne(Formula x) => Seq(Open, x, Sp, Plus, Sp, D(1), Close);

    private static Formula Sub(Formula x, Formula y) => Seq(x, Sp, Minus, Sp, y);

    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);

    private static Formula Pow(Formula x, Formula y) => new Formula.Power(x, y);

    private static Formula SumAt(Formula index, Formula body) =>
        Seq(Sum, Underscore, Grp(index), Sp, Open, body, Close);

    private static Formula ProdAt(Formula index, Formula body) =>
        Seq(Prod, Underscore, Grp(index), Sp, Open, body, Close);

    private static Formula InSet(Formula x, Formula set) => Seq(x, Sp, InMacro, Sp, set);

    private static Formula Outside(Formula x, Formula set) =>
        Seq(Neg, Sp, Open, InSet(x, set), Close);

    private static Formula Arrow(Formula x, Formula y) => Seq(x, Sp, To, Sp, y);

    private static Formula QCard(Formula x) => C("card", x);

    private static Formula Bag(Formula condition) => Seq(OpenBrace, condition, CloseBrace);

    private static Formula Cond(Formula x, Formula condition) => Seq(x, Sp, Mid, Sp, condition);
}

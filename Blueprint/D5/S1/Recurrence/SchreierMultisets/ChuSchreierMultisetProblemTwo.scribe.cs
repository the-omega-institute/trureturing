using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.SchreierMultisets;

internal sealed class ChuSchreierMultisetProblemTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Recurrence/chu2026schreiermultisets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A determinant recurrence for fixed-multiplicity Schreier counts and the four printed lag equations.",
        H("Linear recurrences for fixed-multiplicity Schreier multisets"),
        Blocks(
            Definition("ground", "Ground multiset",
                "Each natural number from 1 through n−1 has multiplicity s. The sum adds multisets, and the entry n is added once.",
                fromLiterature: true),
            Definition("family", "Admissible submultisets",
                "Choose a submultiset F of the ground multiset containing n and satisfying p times its multiset cardinality at most q times the minimum of its support. The occurrence of n supplies nonemptiness. Taking the finite set of powerset entries makes equal submultisets count once.",
                fromLiterature: true),
            Definition("a", "Counting sequence",
                "At positive n the term is the cardinality of the admissible family at n. Its extension at n = 0 is zero."),
            Definition("weight", "Composition parts",
                "The digit j has natural value val(j) from 0 through s. Its weight is q + p times that value."),
            Definition("c", "Ordered composition counts",
                "For q > 0 the set of digit lists at each nonnegative total is finite. Mapping the weights over a list preserves the order and each occurrence. When p > 0 the weights distinguish the digits, so the count then also counts ordered lists of weights with that total."),
            Definition("order", "Companion dimension",
                "The dimension d = q + ps is the largest part and bounds the recurrence order."),
            Definition("companion", "Integer companion matrix",
                "With zero-based row and column indices, the first row is one at column j exactly when j + 1 is a part. The subdiagonal is one. The other entries are zero."),
            Definition("D", "Determinant polynomial",
                "The determinant is a polynomial in X over the integers. Here I is the identity matrix of the companion dimension and C embeds integers as constant polynomials. The map applies C entrywise to the powered matrix."),
            Claim("problem2_positive", "Problem 2. The determinant recurrence", ProblemTwo(),
                "For every positive s, p and q, the polynomial has constant coefficient one and degree at most d. At every n > d, each lag uses a positive source index. The zero extension gives the equation at n = d. The function int embeds natural counts and values into the integers. Subtraction on natural lag indices is natural subtraction. "
                + "For an admissible F, set t = ceil(p times the cardinality of F divided by q) and r = qt − p times that cardinality. Reading each multiplicity j at t through n−1 as q + pj gives a list of total qn − p − r. In reverse, a list of length L places its digits starting at n−L and restores the single n. The total and 0 ≤ r < q recover t and ensure admissibility. "
                + "The initial-value formula sums composition counts at qn − p − r over the tags. The empty list gives c(0) = 1. Deleting the first part gives the recurrence at positive m. The companion-vector identity, geometric matrix sum and adjugate give the polynomial divisibility. A degree bound then gives the recurrence by coefficient extraction.",
                "chu-2026-schreier-multiset-problem-two"),
            Claim("item2_positive", "Item 2. The (2, 1, 3) recurrence",
                Item(1, 3, 6, 3, -3, 4, -2, 1),
                "Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 4, −2, 1. The quotient in the polynomial certificate has degree at most 12.",
                "chu-2026-schreier-multiset-item-2"),
            Claim("item3_positive", "Item 3. The (2, 1, 4) recurrence",
                Item(1, 4, 6, 3, -3, 3, 2, 1),
                "Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 3, 2, 1. The quotient in the polynomial certificate has degree at most 17.",
                "chu-2026-schreier-multiset-item-3"),
            Claim("item4_positive", "Item 4. The (2, 1, 5) recurrence",
                Item(1, 5, 8, 5, -10, 10, 0, -4, 1, 1),
                "Printed page 20. For n ≥ 8, the lag coefficients in order are 5, −10, 10, 0, −4, 1, 1. The quotient in the polynomial certificate has degree at most 32.",
                "chu-2026-schreier-multiset-item-4"),
            Claim("item5_positive", "Item 5. The (2, 3, 2) recurrence",
                Item(3, 2, 8, 1, 0, 0, 2, 1, 1, 1),
                "Printed page 20. For n ≥ 8, the lag coefficients in order are 1, 0, 0, 2, 1, 1, 1. The quotient in the polynomial certificate has degree at most 7.",
                "chu-2026-schreier-multiset-item-5"),
            Paragraph(Text("Each printed equation starts where all displayed lags are in the positive-index sequence. In each certificate the lag polynomial evaluated at X^q times the tag polynomial is divisible over the integers by the composition denominator."))),
        []));

    private static DocumentBlock Definition(string declaration, string title, string prose,
        bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("schreier-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(DefinitionFormula(declaration))),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Claim(string declaration, string title, Formula formula, string prose,
        string problemSlug) =>
        Describe.Lean(DescribeId.Create("schreier-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(problemSlug), ResolutionKind.Proved));

    private static Formula DefinitionFormula(string declaration)
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), n = F.Id("n");
        return declaration switch
        {
            "ground" => Ground(),
            "family" => Family(),
            "a" => All([Nat("s"), Nat("p"), Nat("q"), Nat("n")],
                Eqn(At("a", s, p, q, n), Cases(
                    (D(0), Eqn(n, D(0))),
                    (Cardinality(Call("family", s, p, q, n)), Positive(n))))),
            "weight" => All([Nat("p"), Nat("q"), Nat("s"), Bound("j", Digits(s))],
                Eqn(At("w", s, p, q, F.Id("j")),
                    Add(q, Multiply(p, Call("val", F.Id("j")))))),
            "c" => CompositionCount(),
            "order" => All(Parameters, Eqn(Call("order", s, p, q), Add(q, Multiply(p, s)))),
            "companion" => Companion(),
            "D" => All(Parameters, Eqn(Call("D", s, p, q), Determinant(s, p, q))),
            _ => throw new ArgumentOutOfRangeException(nameof(declaration)),
        };
    }

    private static Formula Ground()
    {
        Formula s = F.Id("s"), n = F.Id("n"), i = F.Id("i");
        Formula interval = Call("Icc", D(1), Subtract(n, D(1)));
        Formula occurrences = SumOver(Member(i, interval), Call("replicate", s, i));
        return All([Nat("s"), Nat("n")],
            Eqn(Call("ground", s, n), Add(occurrences, Seq(OpenBrace, n, CloseBrace))));
    }

    private static Formula Family()
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), n = F.Id("n"), f = F.Id("F");
        Formula x = F.Id("x");
        Formula multiplicityContainment = new Formula.Bind(
            FormulaQuantifier.ForAll,
            FormulaIdentifier.Create("x"),
            Naturals,
            new Formula.Relation(
                Call("count", x, f),
                FormulaRelationOperator.LessThanOrEqual,
                Call("count", x, Call("ground", s, n))));
        Formula condition = Seq(Parenthesized(multiplicityContainment), Sp, Land, Sp,
            Member(n, f), Sp, Land, Sp, Multiply(p, Cardinality(f)), Sp, Le, Sp,
            Multiply(q, Seq(Min, Sp, Call("support", f))));
        return All([Nat("s"), Nat("p"), Nat("q"), Nat("n")],
            Eqn(Call("family", s, p, q, n),
                SetOf(f, Call("Multiset", Naturals), condition)));
    }

    private static Formula CompositionCount()
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), m = F.Id("m");
        Formula list = F.Id("L");
        Formula weightMap = Sub(F.Id("w"), Seq(s, Comma, p, Comma, q));
        Formula total = Call("sum", Call("map", weightMap, list));
        Formula lists = SetOf(list, Call("List", Digits(s)), Eqn(total, Call("toNat", m)));
        Formula count = Eqn(At("c", s, p, q, m), Cases(
            (Cardinality(lists), Seq(D(0), Sp, Le, Sp, m)),
            (D(0), Seq(m, Sp, Lt, Sp, D(0)))));
        return All(Parameters, Implies(Positive(q), All([Bound("m", Integers)], count)));
    }

    private static Formula Companion()
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q");
        Formula i = F.Id("i"), j = F.Id("j"), k = F.Id("k");
        Formula indices = Call("Fin", Call("order", s, p, q));
        Formula row = Call("val", i);
        Formula nextColumn = Add(Call("val", j), D(1));
        Formula hasWeight = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("k"), Digits(s), Eqn(nextColumn, At("w", s, p, q, k)));
        Formula firstRow = Parenthesized(Seq(Eqn(row, D(0)), Sp, Land, Sp, Parenthesized(hasWeight)));
        Formula subdiagonal = Eqn(row, nextColumn);
        Formula entry = Sub(Call("M", s, p, q), Seq(i, Comma, j));
        return All(Parameters, All([Bound("i", indices), Bound("j", indices)],
            Eqn(entry, Cases(
                (D(1), Seq(firstRow, Sp, Lor, Sp, subdiagonal)),
                (D(0), Word("otherwise"))))));
    }

    private static Formula ProblemTwo()
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), d = F.Id("d");
        Formula polynomial = F.Id("P"), n = F.Id("n"), m = F.Id("m"), i = F.Id("i");
        Formula j = F.Id("j"), r = F.Id("r"), zero = D(0), one = D(1);
        Formula coefficient = Call("coeff", polynomial, i);
        Formula lags = Member(i, Call("Icc", one, d));
        Formula Count(Formula index) => At("a", s, p, q, index);
        Formula Composition(Formula index) => At("c", s, p, q, index);
        Formula SourceCount(Formula index) => IntCast(Cardinality(Call("family", s, p, q, index)));
        Formula Recurrence(Formula current, Formula lagged) =>
            Eqn(current, Seq(Minus, SumOver(lags, Multiply(coefficient, lagged))));

        Formula positive = Seq(Positive(s), Sp, Land, Sp, Positive(p), Sp, Land, Sp, Positive(q));
        Formula sourceRecurrence = All([Nat("n")], Implies(Seq(d, Sp, Lt, Sp, n),
            Recurrence(SourceCount(n), SourceCount(Subtract(n, i)))));
        Formula boundaryRecurrence = Recurrence(IntCast(Count(d)), IntCast(Count(Subtract(d, i))));
        Formula sampleIndex = Subtract(Subtract(Multiply(IntCast(q), IntCast(n)), IntCast(p)),
            IntCast(Call("val", r)));
        Formula sampling = All([Nat("n")], Eqn(Count(n),
            SumOver(Member(r, Call("Fin", q)), Composition(sampleIndex))));
        Formula negative = All([Bound("m", Integers)], Implies(Seq(m, Sp, Lt, Sp, zero),
            Eqn(Composition(m), zero)));
        Formula compositionRecurrence = All([Nat("m")], Implies(Positive(m),
            Eqn(Composition(IntCast(m)), SumOver(Member(j, Digits(s)),
                Composition(Subtract(IntCast(m), IntCast(At("w", s, p, q, j))))))));
        return new Formula.Aligned([
            Seq(Amp, All(Parameters, Seq(Parenthesized(positive), Sp, F.Implies, Sp))),
            Seq(Amp, Quad, Word("let"), Sp, Eqn(d, Call("order", s, p, q)), Comma, Sp,
                Eqn(polynomial, Call("D", s, p, q)), Sp, Word("in")),
            Seq(Amp, Quad, Left, Open, new Formula.Aligned([
                Seq(Amp, Eqn(polynomial, Determinant(s, p, q))),
                Conjunct(Eqn(Call("coeff", polynomial, zero), one)),
                Conjunct(Seq(Call("natDegree", polynomial), Sp, Le, Sp, d)),
                Conjunct(sourceRecurrence),
                Conjunct(Eqn(Count(zero), zero)),
                Conjunct(boundaryRecurrence),
                Conjunct(sampling),
                Conjunct(Eqn(Composition(zero), one)),
                Conjunct(negative),
                Conjunct(compositionRecurrence),
            ]), Right, Close),
        ]);
    }

    private static Formula Item(byte p, byte q, byte start, params int[] lags)
    {
        Formula n = F.Id("n"), m = F.Id("m");
        var right = new List<Formula>();
        for (int i = 0; i < lags.Length; i++)
        {
            int coefficient = lags[i];
            if (coefficient == 0) continue;
            if (right.Count != 0 || coefficient < 0)
                right.AddRange([Sp, coefficient < 0 ? Minus : Plus, Sp]);
            int magnitude = coefficient < 0 ? -coefficient : coefficient;
            if (magnitude > 1)
            {
                right.Add(magnitude == 10 ? D(1, 0) : D((byte)magnitude));
                right.Add(Cdot);
            }
            right.Add(Call("A", Subtract(n, D((byte)(i + 1)))));
        }
        Formula count = IntCast(Cardinality(Call("family", D(2), D(p), D(q), m)));
        Formula recurrence = Eqn(Call("A", n), Seq([.. right]));
        return new Formula.Aligned([
            Seq(Amp, All([Nat("n")], Seq(D(start), Sp, Le, Sp, n, Sp, F.Implies, Sp))),
            Seq(Amp, Quad, Word("let"), Sp, Eqn(F.Id("A"),
                Parenthesized(Seq(Member(m, Naturals), Sp, Mapsto, Sp, count))), Sp, Word("in")),
            Seq(Amp, Quad, recurrence),
        ]);
    }

    private static Formula Determinant(Formula s, Formula p, Formula q) =>
        Call("det", Subtract(F.Id("I"), Multiply(F.Id("X"),
            Call("map", F.Id("C"), new Formula.Power(Call("M", s, p, q), q)))));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula.BoundVariable[] Parameters => [Nat("s"), Nat("p"), Nat("q")];
    private static Formula.BoundVariable Nat(string name) => Bound(name, Naturals);
    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);

    private static Formula Digits(Formula s) => Call("Fin", Add(s, D(1)));
    private static Formula Positive(Formula value) => Seq(D(0), Sp, Lt, Sp, value);
    private static Formula IntCast(Formula value) => Call("int", value);
    private static Formula Cardinality(Formula value) => new Formula.Absolute(value);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Conjunct(Formula value) => Seq(Amp, Land, Sp, Parenthesized(value));
    private static Formula Word(string word) => Seq(F.Text, Grp(F.Id(word)));
    private static Formula Implies(Formula premise, Formula body) =>
        Seq(Parenthesized(premise), Sp, F.Implies, Sp, Parenthesized(body));
    private static Formula SetOf(Formula value, Formula domain, Formula condition) =>
        Seq(Left, OpenBrace, Member(value, domain), Sp, Mid, Sp, condition, Right, CloseBrace);
    private static Formula Cases(params (Formula value, Formula condition)[] cases) =>
        Seq(Left, OpenBrace, new Formula.Aligned([.. cases.Select(branch =>
            Seq(branch.value, Comma, Quad, Amp, branch.condition))]), Right, Dot);
    private static Formula At(string name, Formula s, Formula p, Formula q, Formula index) =>
        new Formula.Apply(Sub(F.Id(name), Seq(s, Comma, p, Comma, q)), [index]);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eqn(Formula l, Formula r) => new Formula.Relation(l, FormulaRelationOperator.Equal, r);
    private static Formula Member(Formula value, Formula set) =>
        new Formula.Relation(value, FormulaRelationOperator.MemberOf, set);
    private static Formula Add(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Add, r);
    private static Formula Subtract(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Subtract, r);
    private static Formula Multiply(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Multiply, r);
    private static Formula SumOver(Formula range, Formula body) => Seq(Sub(Sum, range), Sp, body);
}

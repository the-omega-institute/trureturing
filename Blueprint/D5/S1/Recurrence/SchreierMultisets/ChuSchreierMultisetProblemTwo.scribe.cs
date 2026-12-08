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
                "Each integer from 1 through n−1 has multiplicity s. The entry n has multiplicity one.",
                fromLiterature: true),
            Definition("family", "Admissible submultisets",
                "Choose a submultiset F of the ground multiset containing n and satisfying p times its multiset cardinality at most q times its minimum. The occurrence of n supplies nonemptiness. Taking the finite set of powerset entries makes equal submultisets count once.",
                fromLiterature: true),
            Definition("a", "Counting sequence",
                "At positive n the term is the cardinality of the admissible family at n. Its extension at n = 0 is zero."),
            Definition("weight", "Composition parts",
                "The part associated to digit j is q + pj, where j ranges from 0 through s."),
            Definition("c", "Ordered composition counts",
                "At a nonnegative integer m, count lists of digits whose associated parts sum to m. Positive p makes the parts distinct. The count at a negative integer is zero."),
            Definition("order", "Companion dimension",
                "The dimension d = q + ps is the largest part and bounds the recurrence order."),
            Definition("companion", "Integer companion matrix",
                "With zero-based row and column indices, the first row is one at column i exactly when i + 1 is a part. The subdiagonal is one. The other entries are zero."),
            Definition("D", "Determinant polynomial",
                "For the companion matrix M, the polynomial is det(I − X M^q) over the integers."),
            Claim("problem2_positive", "Problem 2. The determinant recurrence", ProblemTwo(),
                "For every positive s, p and q, the polynomial has constant coefficient one and degree at most d. At every n > d, each lag uses a positive source index. The zero extension gives the equation at n = d. "
                + "For an admissible F, set t = ceil(p times the cardinality of F divided by q) and r = qt − p times that cardinality. Reading each multiplicity j at t through n−1 as q + pj gives a list of total qn − p − r. In reverse, a list of length L places its digits starting at n−L and restores the single n. The total and 0 ≤ r < q recover t and ensure admissibility. "
                + "The initial-value formula sums composition counts at qn − p − r over the tags. The empty list gives c(0) = 1. Deleting the first part gives the recurrence at positive m. The companion-vector identity, geometric matrix sum and adjugate give the polynomial divisibility. A degree bound then gives the recurrence by coefficient extraction."),
            Claim("item2_positive", "Item 2. The (2, 1, 3) recurrence",
                Item(6, 3, -3, 4, -2, 1),
                "Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 4, −2, 1. The quotient in the polynomial certificate has degree at most 12."),
            Claim("item3_positive", "Item 3. The (2, 1, 4) recurrence",
                Item(6, 3, -3, 3, 2, 1),
                "Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 3, 2, 1. The quotient in the polynomial certificate has degree at most 17."),
            Claim("item4_positive", "Item 4. The (2, 1, 5) recurrence",
                Item(8, 5, -10, 10, 0, -4, 1, 1),
                "Printed page 20. For n ≥ 8, the lag coefficients in order are 5, −10, 10, 0, −4, 1, 1. The quotient in the polynomial certificate has degree at most 32."),
            Claim("item5_positive", "Item 5. The (2, 3, 2) recurrence",
                Item(8, 1, 0, 0, 2, 1, 1, 1),
                "Printed page 20. For n ≥ 8, the lag coefficients in order are 1, 0, 0, 2, 1, 1, 1. The quotient in the polynomial certificate has degree at most 7."),
            Paragraph(Text("Each printed equation starts where all displayed lags are in the positive-index sequence. In each certificate the lag polynomial evaluated at X^q times the tag polynomial is divisible over the integers by the composition denominator."))),
        []));

    private static DocumentBlock Definition(string declaration, string title, string prose,
        bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("schreier-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(DefinitionFormula(declaration))),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Claim(string declaration, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("schreier-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula DefinitionFormula(string declaration)
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), n = F.Id("n"), m = F.Id("m");
        Formula i = F.Id("i"), j = F.Id("j"), f = F.Id("F"), w = F.Id("w"), l = F.Id("L");
        Formula lo = Seq(D(1), Sp, Le, Sp, i, Sp, Lt, Sp, n);
        Formula occurrences = Seq(Sub(Sigma, lo), Sp, Call("replicate", s, i));
        Formula family = Call("A", s, p, q, n);
        Formula condition = Seq(f, Sp, Subseteq, Sp, Call("ground", s, n), Sp, Land, Sp,
            n, Sp, InMacro, Sp, f, Sp, Land, Sp,
            Seq(p, new Formula.Absolute(f)), Sp, Le, Sp, q, Thin, Min, Sp, f);
        return declaration switch
        {
            "ground" => Eqn(Call("ground", s, n), Seq(occurrences, Sp, Plus, Sp, OpenBrace, n, CloseBrace)),
            "family" => Eqn(family, Seq(OpenBrace, f, Sp, Mid, Sp, condition, CloseBrace)),
            "a" => new Formula.Aligned([
                Seq(Eqn(Sub(F.Id("a"), n), new Formula.Absolute(family)), Quad, Sp, n, Sp, Gt, Sp, D(0)),
                Eqn(Sub(F.Id("a"), D(0)), D(0))]),
            "weight" => Seq(Eqn(Sub(w, j), Seq(q, Sp, Plus, Sp, p, j)), Quad,
                D(0), Sp, Le, Sp, j, Sp, Le, Sp, s),
            "c" => new Formula.Aligned([
                Seq(Eqn(Sub(F.Id("c"), m), new Formula.Absolute(Seq(OpenBrace, l, Sp, Mid, Sp,
                    Call("sum", l), Sp, Eq, Sp, m, Comma, Sp, Forall, Sp, w, Sp, InMacro, Sp, l,
                    Comma, Sp, w, Sp, InMacro, Sp, Set(Sub(w, D(0)), Sub(w, s)), CloseBrace))),
                    Quad, Sp, m, Sp, Ge, Sp, D(0)),
                Seq(Eqn(Sub(F.Id("c"), m), D(0)), Quad, Sp, m, Sp, Lt, Sp, D(0))]),
            "order" => Eqn(F.Id("d"), Seq(q, Sp, Plus, Sp, p, s)),
            "companion" => new Formula.Aligned([
                Seq(Sub(F.Id("M"), Seq(i, Comma, j)), Sp, InMacro, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace),
                Seq(Eqn(Sub(F.Id("M"), Seq(i, Comma, j)), D(1)), Quad, Sp, Iff, Quad,
                    Open, i, Sp, Eq, Sp, D(0), Sp, Land, Sp, j, Sp, Plus, Sp, D(1),
                    Sp, InMacro, Sp, Set(Sub(w, D(0)), Sub(w, s)), Close, Sp, Lor, Sp, i, Sp, Eq, Sp, j, Sp, Plus, Sp, D(1))]),
            "D" => Determinant(),
            _ => throw new ArgumentOutOfRangeException(nameof(declaration)),
        };
    }

    private static Formula ProblemTwo()
    {
        Formula s = F.Id("s"), p = F.Id("p"), q = F.Id("q"), d = F.Id("d");
        Formula a = F.Id("a"), c = F.Id("c"), n = F.Id("n"), m = F.Id("m"), i = F.Id("i");
        Formula j = F.Id("j"), r = F.Id("r");
        Formula Recurrence(Formula k) => Eqn(Sub(a, k), Seq(Minus, SumFromTo(i, d, D(1)),
            Sp, Sub(F.Id("D"), i), Sp, Sub(a, Subtract(k, i))));
        return new Formula.Aligned([
            Seq(Forall, Sp, s, Comma, p, Comma, q, Sp, Ge, Sp, D(1), Comma, Quad, Sp, Determinant()),
            Seq(Eqn(Sub(F.Id("D"), D(0)), D(1)), Quad, Sp, Call("deg", F.Id("D")), Sp, Le, Sp, d),
            Seq(Recurrence(n), Quad, Sp, Forall, Sp, n, Sp, Gt, Sp, d),
            Seq(Eqn(Sub(a, D(0)), D(0)), Quad, Sp, Recurrence(d)),
            Seq(Eqn(Sub(a, n), Seq(SumFromTo(r, Subtract(q, D(1))), Sp,
                Sub(c, Subtract(Subtract(Multiply(q, n), p), r)))), Quad, Sp, Forall, Sp, n, Sp, Ge, Sp, D(0)),
            Seq(Eqn(Sub(c, D(0)), D(1)), Quad, Sp, Eqn(Sub(c, m), D(0)), Quad, Sp, Forall, Sp, m, Sp, Lt, Sp, D(0)),
            Seq(Eqn(Sub(c, m), Seq(SumFromTo(j, s), Sp,
                Sub(c, Subtract(m, Sub(F.Id("w"), j))))), Quad, Sp, Forall, Sp, m, Sp, Gt, Sp, D(0)),
        ]);
    }

    private static Formula Item(byte start, params int[] lags)
    {
        Formula n = F.Id("n"), a = F.Id("a");
        var right = new List<Formula>();
        for (int i = 0; i < lags.Length; i++)
        {
            int coefficient = lags[i];
            if (coefficient == 0) continue;
            if (right.Count != 0 || coefficient < 0)
                right.AddRange([Sp, coefficient < 0 ? Minus : Plus, Sp]);
            int magnitude = coefficient < 0 ? -coefficient : coefficient;
            if (magnitude > 1)
                right.Add(magnitude == 10 ? D(1, 0) : D((byte)magnitude));
            right.Add(Sub(a, Subtract(n, D((byte)(i + 1)))));
        }
        return Seq(Eqn(Sub(a, n), Seq([.. right])), Quad, Sp, Forall, Sp, n, Sp, Ge, Sp, D(start));
    }

    private static Formula Determinant() =>
        Eqn(Call("D", F.Id("X")), Call("det", Subtract(F.Id("I"),
            Multiply(F.Id("X"), new Formula.Power(F.Id("M"), F.Id("q"))))));

    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eqn(Formula l, Formula r) => new Formula.Relation(l, FormulaRelationOperator.Equal, r);
    private static Formula Subtract(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Subtract, r);
    private static Formula Multiply(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Multiply, r);
    private static Formula Set(Formula first, Formula last) =>
        Seq(OpenBrace, first, Comma, Sp, Dot, Dot, Dot, Comma, Sp, last, CloseBrace);
    private static Formula SumFromTo(Formula index, Formula end, Formula? start = null) =>
        Seq(Sub(Sum, Eqn(index, start ?? D(0))), Caret, Grp(end));
}

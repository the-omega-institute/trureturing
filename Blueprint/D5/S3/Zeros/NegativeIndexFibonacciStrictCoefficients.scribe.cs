using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class NegativeIndexFibonacciStrictCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.";
    private const string ManeNote = "D5/L/Zeros/mane2026vanishing";
    private static readonly LibraryNoteRef Mane = LibraryNoteRef.Create(ManeNote);
    private static readonly Formula K = Id("k"), Q = Id("q"), R = Id("r"), I = Id("i"), S = Id("s");
    private static readonly Formula Naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static readonly Formula Reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
    private static readonly Formula FinsetNaturals = Call("Finset", Naturals);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A shrinking factorial majorant bounds the active reciprocal coefficients, "
        + "with total at most 77/95 over any finite set of positive indices.",
        H("Coefficient bounds for the strict reciprocal disk"),
        Blocks(
            Paragraph(Text(
                "These real coefficient estimates support the strict amplitude bound in Mane v5, "
                + "§8.5, Conjecture 8.8. The parameter q is the quotient h in the reciprocal root "
                + "equation, so 1−n = qk+r. The repository’s Library note records the paper’s "
                + "earlier version. "), Ref(ManeNote),
                Text(". https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8")),
            Describe.Lean(
                DescribeId.Create("a"), DeclarationHandle.Create(Prefix + "A"),
                H("Rescaled binomial weight"), StatementSource.FromAuthor(F.Disp(AFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The binomial coefficients are computed in ℕ and cast to ℝ before division. "
                    + "The radius R = r/q is real, while q−i is natural truncated subtraction "
                    + "and the exponents ki and ki+i are natural."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("b"), DeclarationHandle.Create(Prefix + "b"),
                H("Rescaled linear factor at active indices"), StatementSource.FromAuthor(F.Disp(BRootFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < r and active indices 1 ≤ i with r+(k+1)i ≤ q, the rescaled linear "
                    + "factor is u−b(k,q,r,i) and has root b(k,q,r,i). The formula divides the natural "
                    + "index r+ki, cast to ℝ, by the product of the cast of q−i and the real radius."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("b-weight"), DeclarationHandle.Create(Prefix + "B"),
                H("Weight of the constant correction"), StatementSource.FromAuthor(F.Disp(BFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Writing the weighted linear factor as A(u−1)−B centers it at u = 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("m"), DeclarationHandle.Create(Prefix + "m"),
                H("Divided-difference norm bound"), StatementSource.FromAuthor(F.Disp(MFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "When 0 < r < q, on the closed unit disk in the rescaled variable, m bounds the norm of "
                    + "the divided difference of the normalized factor at 1. Its radius quotient "
                    + "casts the natural difference q−r before division. When 0 < r < q it "
                    + "equals R/(1−R)."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("l"), DeclarationHandle.Create(Prefix + "L"),
                H("Factorial majorant"), StatementSource.FromAuthor(F.Disp(LFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "With p = ki, the factorial weight α is r!·r^p/(r+p)! and the multiplier is "
                    + "1+p²/r. The factorials are natural, and both quotients are real. "
                    + "The weight is nonnegative and independent of q."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pointwise-bound"),
                DeclarationHandle.Create(Prefix + "A_add_B_mul_m_le"),
                H("Pointwise bound for active coefficients"),
                StatementSource.FromAuthor(F.Disp(PointwiseFormula())),
                AssessedProvenance.FromRepo(Mane),
                Blocks(
                    Paragraph(Text(
                        "Under the displayed guards, set p = ki, s = q−r and D = A/α. The "
                        + "binomial ratio expresses D as the product of 1−t/s for 0 ≤ t < p+i "
                        + "divided by the product of 1−t/q for 0 ≤ t < i. Pairing the factors "
                        + "through t = i bounds D/(1−i/q) by (1−k/s)(1−(k−1)/s). "
                        + "In particular D ≤ 1, so A ≤ α.")),
                    Paragraph(Text(
                        "The identity (b−1)m = (p²/r)·C uses the real factor "
                        + "C = (q+r/k)²/((q−i)(q−r)). Multiplying C by 1−i/q gives "
                        + "(1+r/s)(1+r/(kq))². The two retained factors bound this amplification "
                        + "because (1−k/s)(1+r/s) ≤ 1 and "
                        + "(1−(k−1)/s)(1+r/(kq))² ≤ 1. Thus DC ≤ 1 and Bm ≤ α·p²/r. "
                        + "Adding the two bounds gives L."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sum-bound"), DeclarationHandle.Create(Prefix + "sum_L_le"),
                H("Geometric bound for the total majorant"),
                StatementSource.FromAuthor(F.Disp(SumFormula())),
                AssessedProvenance.FromRepo(Mane),
                Blocks(
                    Paragraph(Text(
                        "Increasing i by one appends k factors r/(r+ki+j+1) to the factorial "
                        + "weight, for 0 ≤ j < k. For i ≥ 1 the multiplier 1+(ki)²/r grows by a "
                        + "factor at most four. The first term is bounded at r = k−1, where it "
                        + "equals 11/15 at k = 3 and is at most 171/280 for k ≥ 4.")),
                    Paragraph(Text(
                        "For k = 3 each term after the first is at most 2/21 times its predecessor. "
                        + "Bounding the appended factors at r = k−1 and i = 1 gives this rate "
                        + "and gives 9/220 at k = 4. For k ≥ 5 every appended factor is at most "
                        + "one half, so the step bound is 4·(1/2)^k ≤ 1/8. Thus 1/8 works "
                        + "uniformly for k ≥ 4.")),
                    Paragraph(Text(
                        "Nonnegativity bounds the sum over any finite set of positive indices by "
                        + "the corresponding geometric total. These totals are "
                        + "(11/15)/(1−2/21) = 77/95 and (171/280)/(1−1/8) = 171/245 ≤ 77/95. "
                        + "The same bound applies to the sum of A+Bm over the positive active "
                        + "indices and is strictly below one."))),
                DescribeRole.Theorem))));

    private static Formula NatCall(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(F.Id("Nat")), F.Dot,
            F.Operatorname, F.Grp(F.Id(name))), [.. arguments]);

    private static Formula TypedReal(Formula value) =>
        F.Seq(F.Open, value, F.Sp, F.Colon, F.Sp, Reals, F.Close);

    private static Formula CastReal(Formula value) => TypedReal(NatCall("cast", value));

    private static Formula All(Formula body, params (string Name, Formula Type)[] binders) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. binders.Select(b => new Formula.BoundVariable(FormulaIdentifier.Create(b.Name), b.Type))],
            body);

    private static Formula ForCoefficient(Formula body) =>
        All(body, ("k", Naturals), ("q", Naturals), ("r", Naturals), ("i", Naturals));

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula Divide(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);

    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);

    private static Formula A() => Call("A", K, Q, R, I);
    private static Formula BRoot() => Call("b", K, Q, R, I);
    private static Formula B() => Call("B", K, Q, R, I);
    private static Formula M() => Call("m", K, Q, R, I);
    private static Formula L() => Call("L", K, R, I);
    private static Formula Radius() => Divide(CastReal(R), CastReal(Q));

    private static Formula AFormula()
    {
        var p = Multiply(K, I);
        var binomialRatio = Divide(CastReal(NatCall("choose", Subtract(Q, I), Add(R, p))),
            CastReal(NatCall("choose", Q, R)));
        var radius = Radius();
        var numerator = Multiply(binomialRatio, Power(radius, p));
        var denominator = Power(Subtract(Num(1), radius), Add(p, I));
        return ForCoefficient(Equal(TypedReal(A()), Divide(numerator, denominator)));
    }

    private static Formula BRootFormula()
    {
        var numerator = CastReal(Add(R, Multiply(K, I)));
        var denominator = Multiply(CastReal(Subtract(Q, I)), Radius());
        return ForCoefficient(Equal(TypedReal(BRoot()), Divide(numerator, denominator)));
    }

    private static Formula BFormula() =>
        ForCoefficient(Equal(TypedReal(B()), Multiply(A(), Subtract(BRoot(), Num(1)))));

    private static Formula MFormula()
    {
        var p = Multiply(K, I);
        var radiusQuotient = Divide(CastReal(R), CastReal(Subtract(Q, R)));
        return ForCoefficient(Equal(TypedReal(M()),
            Add(CastReal(p), Multiply(CastReal(Add(p, I)), radiusQuotient))));
    }

    private static Formula LFormula()
    {
        var p = Multiply(K, I);
        var weight = Divide(Multiply(CastReal(NatCall("factorial", R)), Power(CastReal(R), p)),
            CastReal(NatCall("factorial", Add(R, p))));
        var correction = Add(Num(1), Divide(Power(CastReal(p), Num(2)), CastReal(R)));
        return All(Equal(TypedReal(L()), Multiply(weight, correction)),
            ("k", Naturals), ("r", Naturals), ("i", Naturals));
    }

    private static Formula RemainderGuards() =>
        And(Le(Num(3), K), And(Le(Num(1), R), Lt(R, K)));

    private static Formula PointwiseFormula()
    {
        var active = Le(Add(R, Multiply(Add(K, Num(1)), I)), Q);
        var hypotheses = And(RemainderGuards(), And(Le(Num(1), I), active));
        return ForCoefficient(Implies(hypotheses, Le(Add(A(), Multiply(B(), M())), L())));
    }

    private static Formula SumFormula()
    {
        var membership = new Formula.Relation(I, FormulaRelationOperator.MemberOf, S);
        var positiveIndices = All(Implies(membership, Le(Num(1), I)), ("i", Naturals));
        var sum = F.Seq(new Formula.Subscript(F.Sum, membership), F.Thin, L());
        var bound = Le(sum, Divide(TypedReal(Num(77)), Num(95)));
        return All(Implies(And(RemainderGuards(), F.Seq(F.Open, positiveIndices, F.Close)), bound),
            ("k", Naturals), ("r", Naturals), ("s", FinsetNaturals));
    }
}

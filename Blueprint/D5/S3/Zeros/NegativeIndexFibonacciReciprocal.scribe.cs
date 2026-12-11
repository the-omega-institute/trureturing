using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class NegativeIndexFibonacciReciprocalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/NegativeIndexFibonacciReciprocal.";
    private static readonly LibraryNoteRef Mane = LibraryNoteRef.Create("D5/L/Zeros/mane2026vanishing");
    private static readonly Formula K = Id("k"), HIndex = Id("h"), R = Id("r"), I = Id("i");
    private static readonly Formula X = Id("x"), Z = Id("z");
    private static readonly Formula Naturals = new Formula.Naturals();
    private static readonly Formula Complex = F.Seq(F.Mathbb, F.Grp(F.Id("C")));
    private static readonly Formula IntegerPolynomial = Call("Polynomial", new Formula.Integers());

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite reciprocal sums give exact root equations for the negative-index generalized Fibonacci polynomials.",
        H("Negative-index Fibonacci reciprocal root equations"),
        Blocks(
            Paragraph(Text(
                "For the backward recurrence, a k m is the integer polynomial at source index "
                + "1−m. Writing m = hk+r with r < k groups the binomial expansion by the "
                + "quotient h and remainder r. The active indices retain the binomial terms "
                + "that can contribute. These equations supply the reciprocal change of "
                + "variable for the upper-bound clause of Mane v5, §6, Conjecture 6.6. "
                + "https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6")),
            Describe.Lean(DescribeId.Create("active-indices"),
                DeclarationHandle.Create(Prefix + "activeIndices"),
                H("Active binomial indices"), StatementSource.FromAuthor(F.Disp(ActiveIndicesFormula())),
                AssessedProvenance.FromRepo(Mane), Blocks(Paragraph(Text(
                    "The filter bounds the lower binomial index by the upper index. "
                    + "Subtraction in the natural-number indices and exponents is truncated."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reciprocal-term"),
                DeclarationHandle.Create(Prefix + "reciprocalTerm"),
                H("Reciprocal summand"), StatementSource.FromAuthor(F.Disp(ReciprocalTermFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The binomial coefficients are computed in the naturals and then cast to "
                    + "the complex numbers before forming the ratio."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reciprocal-sum"),
                DeclarationHandle.Create(Prefix + "reciprocalSum"),
                H("Sum over all active indices"), StatementSource.FromAuthor(F.Disp(ReciprocalSumFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The index-zero term belongs to this sum whenever h is positive and r ≤ h."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reciprocal-root-equation"),
                DeclarationHandle.Create(Prefix + "eval_map_eq_zero_iff_reciprocalSum_eq_zero"),
                H("Root equation in the reciprocal variable"),
                StatementSource.FromAuthor(F.Disp(ReciprocalRootFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The guards on x make the change of variable and the cancellation of "
                    + "the normalization factors valid."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-term-and-tail"),
                DeclarationHandle.Create(Prefix + "reciprocalSum_eq_affine_add_tail"),
                H("The index-zero term and the remaining sum"),
                StatementSource.FromAuthor(F.Disp(AffineSplitFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "At index zero the two binomial coefficients coincide and the denominator "
                    + "power has exponent zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-remainder-term"),
                DeclarationHandle.Create(Prefix + "zeroRemainderTerm"),
                H("Zero-remainder summand after extracting a factor of z"),
                StatementSource.FromAuthor(F.Disp(ZeroRemainderTermFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "With remainder zero the normalizing binomial coefficient is one, "
                    + "and removing one factor of z decreases the numerator exponent by one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-remainder-root-equation"),
                DeclarationHandle.Create(Prefix + "eval_map_eq_zero_iff_zeroRemainder_eq_zero"),
                H("Root equation for remainder zero"),
                StatementSource.FromAuthor(F.Disp(ZeroRemainderRootFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The index-zero term is z and every other active term has a factor of z. "
                    + "The reciprocal point of a nonzero x is nonzero, so the remaining factor "
                    + "gives the root equation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("below-diagonal"),
                DeclarationHandle.Create(Prefix + "a_eq_zero_of_quotient_lt_remainder"),
                H("The polynomial below the diagonal"),
                StatementSource.FromAuthor(F.Disp(BelowDiagonalFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The lower binomial index exceeds the upper index in both coefficient sums."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("on-diagonal"),
                DeclarationHandle.Create(Prefix + "a_eq_neg_X_pow_on_diagonal"),
                H("The monomial on the diagonal"),
                StatementSource.FromAuthor(F.Disp(DiagonalFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Only the index-zero term of the first coefficient sum contributes."))),
                DescribeRole.Theorem),
            // The GID grammar excludes the subscript digit in this declaration's Lean name.
            Describe.Remark(DescribeId.Create("quotient-one-remainder-zero"),
                H("Evaluation at quotient one and remainder zero"),
                F.Disp(EvalSelfFormula()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the statement of eval₂_a_self in the reciprocal module.")))),
            Describe.Lean(DescribeId.Create("negative-unit-power"),
                DeclarationHandle.Create(Prefix + "norm_pow_eq_one_of_pow_eq_neg_one"),
                H("Amplitude when the power of x is minus one"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The norm is multiplicative on powers and the norm of minus one is one."))),
                DescribeRole.Theorem))));

    private static Formula Qualified(string owner, string name) =>
        F.Seq(F.Operatorname, F.Grp(F.Id(owner)), F.Dot, F.Operatorname, F.Grp(F.Id(name)));
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Typed(Formula value, Formula type) =>
        F.Seq(F.Open, value, F.Sp, F.Colon, F.Sp, type, F.Close);
    private static Formula CastComplex(Formula value) =>
        Typed(Apply(Qualified("Nat", "cast"), value), Complex);
    private static Formula All(Formula body, params (string Name, Formula Type)[] binders) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. binders.Select(b => new Formula.BoundVariable(FormulaIdentifier.Create(b.Name), b.Type))],
            body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Implies(Formula premise, Formula body) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, body);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Divide(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);
    private static Formula FinsetSum(Formula domain, Formula summand) =>
        F.Seq(new Formula.Subscript(F.Sum,
            new Formula.Relation(I, FormulaRelationOperator.MemberOf, domain)), F.Thin, summand);
    private static Formula ActiveIndices(Formula remainder) => Call("activeIndices", K, HIndex, remainder);
    private static Formula Tail(Formula remainder) =>
        Apply(Qualified("Finset", "erase"), ActiveIndices(remainder), Num(0));
    private static Formula ReciprocalTerm() => Call("reciprocalTerm", K, HIndex, R, I, Z);
    private static Formula ReciprocalSum(Formula point) => Call("reciprocalSum", K, HIndex, R, point);
    private static Formula ZeroRemainderTerm(Formula point) => Call("zeroRemainderTerm", K, HIndex, I, point);
    private static Formula CastRingHom() => Apply(Qualified("Int", "castRingHom"), Complex);
    private static Formula PolynomialAtIndex(Formula index) => Call("a", K, index);
    private static Formula MappedEval(Formula index) =>
        Apply(Qualified("Polynomial", "eval"), X,
            Apply(Qualified("Polynomial", "map"), CastRingHom(), PolynomialAtIndex(index)));
    private static Formula ReciprocalPoint() => Divide(Typed(Num(-1), Complex), Power(X, K));

    private static Formula ActiveIndicesFormula()
    {
        var indexTest = Le(Add(R, Multiply(K, I)), Subtract(HIndex, I));
        var predicate = F.Seq(F.Open, Typed(I, Naturals), F.Sp, F.Mapsto, F.Sp, indexTest, F.Close);
        var range = Apply(Qualified("Finset", "range"), HIndex);
        var finset = Apply(Qualified("Finset", "filter"), predicate, range);
        return All(Equal(Typed(ActiveIndices(R), Call("Finset", Naturals)), finset),
            ("k", Naturals), ("h", Naturals), ("r", Naturals));
    }

    private static Formula ReciprocalTermFormula()
    {
        var upper = Subtract(HIndex, I);
        var power = Multiply(K, I);
        var lower = Add(R, power);
        var choose = Qualified("Nat", "choose");
        var coefficient = Divide(CastComplex(Apply(choose, upper, lower)),
            CastComplex(Apply(choose, HIndex, R)));
        var numerator = Multiply(Power(Z, power), Subtract(Z, Divide(CastComplex(lower), CastComplex(upper))));
        var denominator = Power(Subtract(Num(1), Z), Add(power, I));
        return All(Equal(Typed(ReciprocalTerm(), Complex), Multiply(coefficient, Divide(numerator, denominator))),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("i", Naturals), ("z", Complex));
    }

    private static Formula ReciprocalSumFormula() =>
        All(Equal(Typed(ReciprocalSum(Z), Complex), FinsetSum(ActiveIndices(R), ReciprocalTerm())),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("z", Complex));

    private static Formula ReciprocalRootFormula()
    {
        var equivalence = Iff(Equal(MappedEval(Add(Multiply(HIndex, K), R)), Num(0)),
            Equal(ReciprocalSum(ReciprocalPoint()), Num(0)));
        return All(Implies(Le(Num(2), K), Implies(Lt(R, K), Implies(Lt(R, HIndex),
            Implies(NotEqual(X, Num(0)), Implies(NotEqual(Power(X, K), Num(-1)), equivalence))))),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("x", Complex));
    }

    private static Formula AffineSplitFormula()
    {
        var affine = Subtract(Z, Divide(CastComplex(R), CastComplex(HIndex)));
        var statement = Equal(ReciprocalSum(Z), Add(affine, FinsetSum(Tail(R), ReciprocalTerm())));
        return All(Implies(Lt(Num(0), HIndex), Implies(Le(R, HIndex), statement)),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("z", Complex));
    }

    private static Formula ZeroRemainderTermFormula()
    {
        var upper = Subtract(HIndex, I);
        var power = Multiply(K, I);
        var coefficient = CastComplex(Apply(Qualified("Nat", "choose"), upper, power));
        var numerator = Multiply(Power(Z, Subtract(power, Num(1))),
            Subtract(Z, Divide(CastComplex(power), CastComplex(upper))));
        var denominator = Power(Subtract(Num(1), Z), Add(power, I));
        return All(Equal(Typed(ZeroRemainderTerm(Z), Complex), Multiply(coefficient, Divide(numerator, denominator))),
            ("k", Naturals), ("h", Naturals), ("i", Naturals), ("z", Complex));
    }

    private static Formula ZeroRemainderRootFormula()
    {
        var factor = Add(Num(1), FinsetSum(Tail(Num(0)), ZeroRemainderTerm(ReciprocalPoint())));
        var equivalence = Iff(Equal(MappedEval(Multiply(HIndex, K)), Num(0)), Equal(factor, Num(0)));
        return All(Implies(Le(Num(2), K), Implies(Lt(Num(0), HIndex),
            Implies(NotEqual(X, Num(0)), Implies(NotEqual(Power(X, K), Num(-1)), equivalence)))),
            ("k", Naturals), ("h", Naturals), ("x", Complex));
    }

    private static Formula BelowDiagonalFormula() =>
        All(Implies(Le(Num(2), K), Implies(Lt(R, K), Implies(Lt(HIndex, R),
            Equal(PolynomialAtIndex(Add(Multiply(HIndex, K), R)), Num(0))))),
            ("k", Naturals), ("h", Naturals), ("r", Naturals));

    private static Formula DiagonalFormula()
    {
        var indeterminate = Typed(Qualified("Polynomial", "X"), IntegerPolynomial);
        var monomial = Power(new Formula.Negate(indeterminate), R);
        return All(Implies(Le(Num(2), K), Implies(Lt(R, K),
            Equal(PolynomialAtIndex(Add(Multiply(R, K), R)), monomial))),
            ("k", Naturals), ("r", Naturals));
    }

    private static Formula EvalSelfFormula()
    {
        var eval2 = new Formula.Subscript(Qualified("Polynomial", "eval"), Num(2));
        var value = Apply(eval2, CastRingHom(), X, PolynomialAtIndex(K));
        return All(Implies(Le(Num(2), K), Equal(value, Num(1))), ("k", Naturals), ("x", Complex));
    }
}

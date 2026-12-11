using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class NegativeIndexFibonacciReciprocalDisksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.";
    private static readonly LibraryNoteRef Mane = LibraryNoteRef.Create("D5/L/Zeros/mane2026vanishing");
    private static readonly Formula K = Id("k"), HIndex = Id("h"), R = Id("r"), I = Id("i");
    private static readonly Formula Z = Id("z"), S = Id("s");
    private static readonly Formula Naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static readonly Formula Reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
    private static readonly Formula Complex = F.Seq(F.Mathbb, F.Grp(F.Id("C")));
    private static readonly Formula NaturalFinset = Call("Finset", Naturals);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized reciprocal sum and the zero-remainder factor are zero-free on their respective disks.",
        H("Zero-free disks for the negative-index Fibonacci reciprocal sums"),
        Blocks(
            Paragraph(Text(
                "Under the reciprocal change of variable z = −1/x^k, the two disk "
                + "exclusions supply the root estimates for Mane v5, §6, Conjecture 6.6. "
                + "The positive-remainder estimate uses the open disk of radius 1/h. "
                + "After removing the factor of z for remainder zero, the estimate uses "
                + "the closed disk of radius 1/(h−1), with h−1 computed in the naturals. "
                + "https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6")),
            Describe.Lean(DescribeId.Create("active-tail"),
                DeclarationHandle.Create(Prefix + "activeTail"),
                H("Active positive indices"),
                StatementSource.FromAuthor(F.Disp(ActiveTailFormula())),
                AssessedProvenance.FromRepo(Mane), Blocks(Paragraph(Text(
                    "The lower bound on i leaves the affine term at index zero outside the tail."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scaled-term"),
                DeclarationHandle.Create(Prefix + "scaledTerm"),
                H("Scaled tail summand"),
                StatementSource.FromAuthor(F.Disp(ScaledTermFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The binomial ratio and the ratio of indices are formed in the reals "
                    + "before applying the real-to-complex embedding."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("normalized"),
                DeclarationHandle.Create(Prefix + "normalized"),
                H("The affine term plus the active tail"),
                StatementSource.FromAuthor(F.Disp(NormalizedFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The constant shift in the affine term is also formed in the reals."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-remainder-disk"),
                DeclarationHandle.Create(Prefix + "normalized_ne_zero_of_norm_lt"),
                H("Positive remainder gives an open zero-free disk"),
                StatementSource.FromAuthor(F.Disp(PositiveRemainderDiskFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "On the closed disk of radius 1/h, the derivative of the normalized "
                    + "function minus the identity has norm at most 105/118. The resulting "
                    + "difference estimate, conjugation symmetry and the nonpositive value at "
                    + "the real endpoint exclude zeros in the open disk."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-remainder-disk"),
                DeclarationHandle.Create(Prefix + "one_add_zero_remainder_sum_ne_zero"),
                H("The zero-remainder factor is nonzero on the closed disk"),
                StatementSource.FromAuthor(F.Disp(ZeroRemainderDiskFormula())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The finite set can be any set of indices satisfying the displayed guard. "
                    + "On the closed disk the sum has norm at most 40/59, which excludes "
                    + "cancellation with the constant one."))), DescribeRole.Theorem))));

    private static Formula QualifiedCall(string owner, string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(F.Id(owner)), F.Dot, F.Operatorname, F.Grp(F.Id(name))),
            [.. arguments]);
    private static Formula Typed(Formula value, Formula type) =>
        F.Seq(F.Open, value, F.Sp, F.Colon, F.Sp, type, F.Close);
    private static Formula CastReal(Formula value) =>
        Typed(QualifiedCall("Nat", "cast", value), Reals);
    private static Formula OfReal(Formula value) => QualifiedCall("Complex", "ofReal", value);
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
    private static Formula MemberOf(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);
    private static Formula TailCondition(Formula lower) =>
        new Formula.Logic(Le(Num(1), I), FormulaLogicOperator.And, Le(lower, Subtract(HIndex, I)));
    private static Formula Divide(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula FinsetSum(Formula domain, Formula summand) =>
        F.Seq(new Formula.Subscript(F.Sum, MemberOf(I, domain)), F.Thin, summand);
    private static Formula ActiveTail() => Call("activeTail", K, HIndex, R);
    private static Formula ScaledTerm() => Call("scaledTerm", K, HIndex, R, I, Z);
    private static Formula Normalized() => Call("normalized", K, HIndex, R, Z);

    private static Formula ActiveTailFormula()
    {
        var condition = TailCondition(Add(R, Multiply(K, I)));
        var predicate = F.Seq(F.Open, Typed(I, Naturals), F.Sp, F.Mapsto, F.Sp, condition, F.Close);
        var range = QualifiedCall("Finset", "range", HIndex);
        var finset = QualifiedCall("Finset", "filter", predicate, range);
        return All(Equal(Typed(ActiveTail(), NaturalFinset), finset),
            ("k", Naturals), ("h", Naturals), ("r", Naturals));
    }

    private static Formula ScaledTermFormula()
    {
        var upper = Subtract(HIndex, I);
        var power = Multiply(K, I);
        var lower = Add(R, power);
        var coefficient = Divide(CastReal(QualifiedCall("Nat", "choose", upper, lower)),
            CastReal(QualifiedCall("Nat", "choose", HIndex, R)));
        var shift = OfReal(Divide(CastReal(lower), CastReal(upper)));
        var numerator = Multiply(Power(Z, power), Subtract(Z, shift));
        var denominator = Power(Subtract(Num(1), Z), Add(power, I));
        return All(Equal(Typed(ScaledTerm(), Complex), Multiply(OfReal(coefficient), Divide(numerator, denominator))),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("i", Naturals), ("z", Complex));
    }

    private static Formula NormalizedFormula()
    {
        var shift = OfReal(Divide(CastReal(R), CastReal(HIndex)));
        var value = Add(Subtract(Z, shift), FinsetSum(ActiveTail(), ScaledTerm()));
        return All(Equal(Typed(Normalized(), Complex), value),
            ("k", Naturals), ("h", Naturals), ("r", Naturals), ("z", Complex));
    }

    private static Formula PositiveRemainderDiskFormula()
    {
        var inside = Lt(new Formula.Norm(Z), Divide(Num(1), CastReal(HIndex)));
        var statement = Implies(Le(Num(3), K), Implies(Le(Num(1), R), Implies(Lt(R, HIndex),
            Implies(inside, NotEqual(Normalized(), Num(0))))));
        return All(statement, ("k", Naturals), ("h", Naturals), ("r", Naturals), ("z", Complex));
    }

    private static Formula ZeroRemainderDiskFormula()
    {
        var validIndices = All(Implies(MemberOf(I, S), TailCondition(Multiply(K, I))), ("i", Naturals));
        var naturalDenominator = Typed(Subtract(HIndex, Num(1)), Naturals);
        var inside = Le(new Formula.Norm(Z), Divide(Num(1), CastReal(naturalDenominator)));
        var sum = FinsetSum(S, Call("zeroRemainderTerm", K, HIndex, I, Z));
        var statement = Implies(Le(Num(3), K), Implies(F.Seq(F.Open, validIndices, F.Close),
            Implies(inside, NotEqual(Add(Typed(Num(1), Complex), sum), Num(0)))));
        return All(statement, ("k", Naturals), ("h", Naturals), ("z", Complex), ("s", NaturalFinset));
    }
}

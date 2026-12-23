using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinomialBases;

internal sealed class GibbsMiceliRascalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/gibbsmiceli2024rascal");
    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Z = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula Q = Seq(Mathbb, Grp(F.Id("Q")));
    private static readonly Formula n = F.Id("n"), k = F.Id("k"), j = F.Id("j");
    private static readonly Formula r = F.Id("r"), s = F.Id("s");
    private static readonly Formula Zero = D(0), One = D(1), Two = D(2);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sum of products of adjacent binomial minors gives the correction to the generalized Rascal recurrence. It is positive at interior entries for cutoffs j at least one, and zero at cutoff zero and at the edges.",
        H("Gibbs and Miceli's generalized Rascal recurrence"),
        Blocks(
            Describe.Lean(DescribeId.Create("gibbs-miceli-rascal-number"), DeclarationHandle.Create(Prefix + "rascal"),
                H("Generalized Rascal number"), StatementSource.FromAuthor(RascalFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Amelia Gibbs and Brian K. Miceli posted arXiv:2405.11045v1 on 17 May 2024. The Journal of Integer Sequences published Article 24.8.2 on 12 November 2024. The unnumbered conjecture in §4 of the preprint became Conjecture 25 in the journal.")),
                    Paragraph(Text("Theorem 19 in journal §5, p. 16, counts binary words of length n with k ones and at most j adjacent ascents 01. Its proof counts exact ascent classes by two independent choices of run lengths, so the lower indices in the displayed binomial coefficients are both the summation index r. Each binomial coefficient is computed in the naturals, then included in the integers. The signed-index definition gives zero outside the triangle and also at negative cutoffs."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gibbs-miceli-rascal-correction"), DeclarationHandle.Create(Prefix + "correction"),
                H("Correction from adjacent binomial minors"), StatementSource.FromAuthor(CorrectionFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For the interior correction use adjacent rows t−1 and t of Pascal's triangle. The minor M has columns r and s in increasing order. For positive t and r less than s, multiplying M by t gives the product of s−r and the two entries in row t. This identity holds even outside binomial support. The resulting minor is nonnegative and M(t,0,1) equals one. The sum of products of minors is therefore nonnegative in the interior, making conversion from the integers to the naturals exact there."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gibbs-miceli-rascal-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Amended product identity, interior quotient and weighted correction"), StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Apply the order-two Cauchy–Binet identity to adjacent binomial rows of sizes k−1, k and n−k−1, n−k, truncated at j. The paired determinant expansion gives the correction. At cutoff zero the sum over pairs is empty, so the correction vanishes. The pair (0,1) contributes one for every j at least one. The zero-index term of the denominator's binomial sum gives a lower bound of one. Multiplying each minor by its positive row size gives the weighted binomial formula.")),
                    Paragraph(Text("In journal §5, p. 20, Conjecture 25 prints the quotient for n at least two, both endpoints included, and j at least one. At k=0 the denominator uses column −1, and at k=n it uses column n−1 in row n−2. The zero extension makes both denominators zero for every such n and j. Thus the printed quotient is undefined at either endpoint for every correction. At each endpoint one factor of the parent product is also zero and the correction is zero. The amended identity gives the product equation throughout the triangle for every nonnegative cutoff. It gives the rational quotient and weighted correction for the same cutoffs on the interior. Positive interior correction requires j at least one. At cutoff zero the correction vanishes for every signed row and column.")),
                    Paragraph(Text("This is an identity between adjacent entries at a fixed cutoff. The generalized row-sum conjecture of Gregory, Kronholm and White is the separate result proved in Gibbs and Miceli's Corollary 21."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gibbs-miceli-2024-amended-rascal-recurrence"),
                    ResolutionKind.Proved))), []));

    private static Formula RascalFormula()
    {
        Formula inside = And(Le(Zero, j), Le(Zero, k), Le(k, n));
        Formula value = Sum(r, Add(ToNat(j), One), Mul(Choose(ToNat(k), r), Choose(ToNat(Sub(n, k)), r)));
        return Disp(Parameters(And(Implies(inside, Eq(R(n, k), value)),
            Implies(Seq(Neg, Sp, Par(inside)), Eq(R(n, k), Zero)))));
    }

    private static Formula CorrectionFormula()
    {
        Formula t = F.Id("t");
        Formula m = Call("M", t, r, s);
        Formula minor = Sub(Mul(Choose(Sub(t, One), r), Choose(t, s)),
            Mul(Choose(t, r), Choose(Sub(t, One), s)));
        Formula minorEquation = All("t", N, All("r", N, All("s", N, Eq(m, minor))));
        Formula inside = And(Le(Zero, j), Lt(Zero, k), Lt(k, n));
        Formula sum = Sum(s, Add(ToNat(j), One), Sum(r, s,
            Mul(Call("M", ToNat(k), r, s), Call("M", ToNat(Sub(n, k)), r, s))));
        return Disp(And(minorEquation, Parameters(And(
            Implies(inside, Eq(E(n, k), ToNat(sum))),
            Implies(Seq(Neg, Sp, Par(inside)), Eq(E(n, k), Zero))))));
    }

    private static Formula ResultFormula()
    {
        Formula denominator = R(Sub(n, Two), Sub(k, One));
        Formula parentA = R(Sub(n, One), k);
        Formula parentB = R(Sub(n, One), Sub(k, One));
        Formula cross = Parameters(Implies(And(Le(Two, n), Le(Zero, k), Le(k, n), Le(Zero, j)),
            Eq(Mul(R(n, k), denominator), Add(Mul(parentA, parentB), Cast(E(n, k), Z)))));
        Formula edge = All("n", Z, All("j", Z, Implies(And(Le(Two, n), Le(Zero, j)), And(
            Eq(R(Sub(n, Two), new Formula.Negate(One)), Zero),
            Eq(R(Sub(n, Two), Sub(n, One)), Zero), Eq(E(n, Zero), Zero), Eq(E(n, n), Zero)))));
        Formula quotient = Eq(Cast(R(n, k), Q), new Formula.Fraction(
            Add(Mul(Cast(parentA, Q), Cast(parentB, Q)), Cast(E(n, k), Q)), Cast(denominator, Q)));
        Formula weight = new Formula.Power(Par(Sub(Cast(s, Z), Cast(r, Z))), Two);
        Formula weighted = Sum(s, Add(ToNat(j), One), Sum(r, s,
            Mul(Mul(Mul(Mul(weight, Choose(ToNat(k), r)), Choose(ToNat(k), s)), Choose(ToNat(Sub(n, k)), r)),
                Choose(ToNat(Sub(n, k)), s))));
        Formula interior = Parameters(Implies(And(Le(One, k), Lt(k, n), Le(Zero, j)),
            And(Lt(Zero, denominator), quotient,
                Eq(Mul(Mul(k, Par(Sub(n, k))), Cast(E(n, k), Z)), weighted))));
        Formula positive = Parameters(Implies(And(Le(One, k), Lt(k, n), Le(One, j)), Lt(Zero, E(n, k))));
        Formula zeroCutoff = All("n", Z, All("k", Z, Eq(Call("E", n, k, Zero), Zero)));
        return Disp(And(cross, edge, interior, positive, zeroCutoff));
    }

    private static Formula R(Formula row, Formula col) => Call("R", row, col, j);
    private static Formula E(Formula row, Formula col) => Call("E", row, col, j);
    private static Formula Parameters(Formula body) => All("n", Z, All("k", Z, All("j", Z, body)));
    private static Formula ToNat(Formula value) => Call("toNat", value);
    private static Formula Choose(Formula top, Formula bottom) => Cast(Call("choose", top, bottom), Z);
    private static Formula Cast(Formula value, Formula type) => Par(Seq(value, Sp, Colon, Sp, type));
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Sum(Formula index, Formula bound, Formula body) => Seq(F.Sum, Underscore,
        Grp(index, Sp, InMacro, Sp, Call("range", bound)), Sp, Par(body));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula And(Formula a, Formula b, params Formula[] rest) =>
        rest.Aggregate((Formula)new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b)),
            (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, Par(right)));
}

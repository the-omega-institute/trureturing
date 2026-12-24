using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive.MoreiraVersteegen;

internal sealed class MoreiraVersteegenTwoColorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/moreira2026growth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two colors suffice for each prescribed divergent growth function, but every fixed coloring fails for some divergent growth function.",
        H("Moreira–Versteegen Question 9.5"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("question-nine-five"),
                DeclarationHandle.Create(Prefix + "question_9_5"),
                H("A two-coloring for each divergent growth function"),
                StatementSource.FromAuthor(Disp(PositiveFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 9.5 in arXiv:2612.30790v1, p. 17, asks whether a partition into two colors can replace the three-coloring deduced immediately before it from Theorem 1.3. "
                        + "That theorem first fixes a positive-natural function H tending to infinity. The displayed theorem retains this quantifier order and permits nonmonotone H. "
                        + "The coloring has domain ℕ and palette Fin 2, and each color occurs at a positive integer. Restrict its fibers to positive integers for the source partition. "
                        + "The formal statement strengthens the published question by allowing arbitrary subsets B and C of ℕ whenever B contains at least two distinct elements. Either summand may contain zero. "
                        + "Here B+C denotes the full sumset. The published question is the special case of positive sets with B of cardinality two.")),
                    Paragraph(Text("Use MoreiraVersteegen.sourceGrowthZero from InfiniteAssembly for Equation (2). Its numerator counts C in the closed prefix [1,N]. "
                        + "For each positive real delta and each positive integer K it requires a positive index N at least K where the real quotient is strictly below delta. "
                        + "This is equivalent to lower limit zero for the nonnegative quotient, including the case in which a lower limit could be infinite.")),
                    Paragraph(Text("For each stage k starting at zero, set its gap d(k) to one plus the first coordinate of Nat.unpair k. Every positive gap recurs cofinally, by the indices Nat.pair(d−1,j). "
                        + "Begin with T(0)=0. Use divergence to choose N(k)>T(k) with H(N(k))≥(k+1)(T(k)+1), and set T(k+1)=N(k)+k+1. "
                        + "The endpoints are strictly increasing and cofinal, and the half-open stages (T(k), T(k+1)] partition the positive integers. On the stage T(k)<x≤T(k+1), assign the parity of floor(x/d(k)). "
                        + "Stage zero has gap one and contains both 1 and 2, so the construction gives both colors on the positive integers.")),
                    Paragraph(Text("Fix a monochromatic sumset B+C and choose a,b in B with a<b. At a stage with d(k)=b−a and b≤k+1, every T(k)<c≤N(k) places both a+c and b+c in that stage, including its right endpoint. "
                        + "The two floor quotients differ by one, so the colors differ. A monochromatic B+C therefore has at most T(k) members of C in [1,N(k)]. "
                        + "The ratio is at most T(k)/((k+1)(T(k)+1)), which is strictly below 1/(k+1). "
                        + "Given a tolerance and an index threshold, choose a matching stage beyond both the threshold and b and large enough that 1/(k+1) is below the tolerance. "
                        + "The test index exceeds T(k)≥k, giving the required cofinal smallness for every eligible pair in either color."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("moreira-versteegen-2026-question-9-5"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("fixed-coloring-fails"),
                DeclarationHandle.Create(Prefix + "question_9_5_fixed_coloring_fails"),
                H("Every fixed two-coloring fails for some divergent growth function"),
                StatementSource.FromAuthor(Disp(FixedColoringFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any fixed coloring of ℕ into Fin 2, the theorem exhibits a divergent positive-natural H, a color i, and two sets B,C of positive integers. "
                        + "The first summand has cardinality two and is either {1,2} or {1,3}. The second summand C is infinite, and B+C is contained in the color-i fiber. "
                        + "The witnesses violate sourceGrowthZero C H, and the same closed-prefix quotient converges to one.")),
                    Paragraph(Text("If infinitely many positive shifts c give the same color to 1+c and 2+c, take gap one. Otherwise those equal adjacent pairs occur only finitely often and the coloring alternates on a tail. "
                        + "Then 1+c and 3+c have equal colors for all sufficiently large c, giving gap two. An infinite subset of the equal-color shifts belongs to one of the two colors. "
                        + "For the resulting gap d and color i take B={1,1+d} and let C consist of all positive c for which both sums have color i.")),
                    Paragraph(Text("The count q(N) of C in [1,N] tends to infinity, since every finite subset of the infinite C fits into a sufficiently long closed prefix. "
                        + "Take H(N)=q(N)+1. This function is positive and divergent, while q(N)/(q(N)+1) tends to one. "
                        + "The ratio is eventually greater than 1/2, which contradicts the cofinal smallness in Equation (2). Thus a coloring chosen before H cannot work for every divergent H."))),
                DescribeRole.Theorem))));

    private static Formula PositiveFormula()
    {
        var h = F.Id("H");
        var firstSummand = F.Id("B");
        var x = F.Id("x");
        var lower = F.Id("a");
        var upper = F.Id("b");
        var bothColors = All("i", Colors(), Some("x", Nat(),
            And(Lt(D(0), x), Eq(Apply(F.Id("chi"), x), F.Id("i")))));
        var orderedMembers = Some("a", Nat(), Some("b", Nat(),
            And(Member(lower, firstSummand), Member(upper, firstSummand), Lt(lower, upper))));
        var growthCondition = Imp(Par(orderedMembers), Imp(Monochromatic(), Par(GrowthZero(h))));
        var allSumsets = All("i", Colors(), All("B", NatSet(), All("C", NatSet(), growthCondition)));
        var witness = Some("chi", ColoringType(), And(Par(bothColors), Par(allSumsets)));
        return All("H", GrowthType(), Imp(Diverges(h), Par(witness)));
    }

    private static Formula FixedColoringFormula()
    {
        var h = F.Id("H");
        var b = F.Id("B");
        var c = F.Id("C");
        var positive = Call("Ici", D(1));
        var gapOne = Eq(b, Seq(OpenBrace, D(1), Comma, D(2), CloseBrace));
        var gapTwo = Eq(b, Seq(OpenBrace, D(1), Comma, D(3), CloseBrace));
        var witnessShape = Par(new Formula.Logic(gapOne, FormulaLogicOperator.Or, gapTwo));
        var limit = Eq(Under("lim", PositiveIndex(), Ratio(h)), D(1));
        var conditions = And(Diverges(h), Subset(b, positive), Subset(c, positive), Eq(Call("ncard", b), D(2)),
            witnessShape, Call("Infinite", c), Monochromatic(), new Formula.Not(Par(GrowthZero(h))), limit);
        return All("chi", ColoringType(), Some("H", GrowthType(),
            Some("i", Colors(), Some("B", NatSet(), Some("C", NatSet(), conditions)))));
    }

    private static Formula Monochromatic()
    {
        var b = F.Id("B");
        var c = F.Id("C");
        var x = F.Id("x");
        var fiber = Seq(OpenBrace, x, Sp, Colon, Sp, Nat(), Sp, Mid, Sp,
            Eq(Apply(F.Id("chi"), x), F.Id("i")), CloseBrace);
        return Subset(new Formula.Binary(b, FormulaBinaryOperator.Add, c), fiber);
    }

    private static Formula GrowthZero(Formula h)
    {
        var delta = F.Id("delta");
        var threshold = F.Id("K");
        var n = F.Id("N");
        var indices = All("K", PNat(), Some("N", PNat(), And(Le(threshold, n), Lt(Ratio(h), delta))));
        return All("delta", Real(), Imp(Lt(D(0), delta), Par(indices)));
    }

    private static Formula Ratio(Formula h)
    {
        var n = F.Id("N");
        var count = Call("card", Call("inter", F.Id("C"), Call("Icc", D(1), n)));
        return new Formula.Fraction(count, Apply(h, n));
    }

    private static Formula Diverges(Formula h) =>
        Eq(Under("lim", PositiveIndex(), Apply(h, F.Id("N"))), Infty);

    private static Formula PositiveIndex() =>
        Seq(F.Id("N"), Sp, InMacro, Sp, PNat(), Comma, Sp, F.Id("N"), To, Infty);
    private static Formula Under(string operation, Formula index, Formula value) =>
        Seq(new Formula.Subscript(Seq(Operatorname, Grp(F.Id(operation))), index), Sp, value);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula PNat() => new Formula.Power(Nat(), Plus);
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula NatSet() => Call("Set", Nat());
    private static Formula Colors() => Call("Fin", D(2));
    private static Formula ColoringType() => new Formula.TypeArrow(Nat(), Colors());
    private static Formula GrowthType() => new Formula.TypeArrow(PNat(), PNat());
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Subset(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(params Formula[] terms)
    {
        var result = terms[^1];
        for (var index = terms.Length - 2; index >= 0; --index)
            result = new Formula.Logic(terms[index], FormulaLogicOperator.And, result);
        return result;
    }
}

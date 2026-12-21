using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive.MoreiraVersteegen;

internal sealed class MoreiraVersteegenQuestion94Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/MoreiraVersteegen/Question94.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/moreira2026growth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every set of ordinary density one contains a full sumset with an infinite first summand and a density-one second summand.",
        H("Moreira–Versteegen Question 9.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordinary-density-one-sumset"),
                DeclarationHandle.Create(Prefix + "ordinary_density_one_sumset"),
                H("Full sumsets in sets of ordinary density one"),
                StatementSource.FromAuthor(Disp(OrdinaryDensityFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The ambient type is Set ℕ. The prefix proportion counts members in the closed interval "
                        + "from 1 through N and divides by N in the reals. A may contain zero. The theorem produces "
                        + "sets B and C of positive integers with B infinite and C of ordinary density one.")),
                    Paragraph(Text("The prefix miss count F(t) for A is o(t). For each i starting at zero, choose "
                        + "a positive shift b(i) beyond the previous shift by maximizing F(t)−2^(−i−1)t on that tail. "
                        + "Every prefix shifted by b(i) then misses A in at most a 2^(−i−1) proportion of positions. "
                        + "Put in C each positive c for which b(i)+c belongs to A for every i. "
                        + "A finite collection of shifts has vanishing combined miss proportion. The rest contribute "
                        + "at most the corresponding geometric tail, so C has ordinary density one. "
                        + "The increasing shifts form an infinite B and every sum in B+C belongs to A."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("question-nine-four"),
                DeclarationHandle.Create(Prefix + "question_9_4"),
                H("Refutation of the full and restricted variants"),
                StatementSource.FromAuthor(Disp(RefutationFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each source variant quantifies over every divergent function H from positive "
                        + "naturals to positive naturals. It asks for a single A of lower Banach density one that "
                        + "works for every eligible pair B, C with B infinite. The full sumset contains all sums. "
                        + "The restricted sumset retains sums with b<c. The nonnegative quotient in Equation (2) "
                        + "has lower limit zero exactly when it is arbitrarily small at arbitrarily large positive indices.")),
                    Paragraph(Text("The infima of the window proportions lie between zero and one, so the displayed "
                        + "lower-limit condition for A is equivalent to convergence of those infima to one. "
                        + "The window at offset one differs from the ordinary prefix by at most one in its count. "
                        + "It follows that A has ordinary density one.")),
                    Paragraph(Text("Fix H(N)=N. For every candidate A the ordinary-density theorem supplies an "
                        + "infinite B and a C whose quotient tends to one. The restricted sumset lies in the "
                        + "full sumset, so the same witnesses contradict Equation (2) in both variants."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("moreira-versteegen-2026-question-9-4"),
                    ResolutionKind.Refuted)))));

    private static Formula OrdinaryDensityFormula()
    {
        var a = F.Id("A");
        var b = F.Id("B");
        var c = F.Id("C");
        var positive = Call("Ici", D(1));
        var witnesses = Some("B", NatSet(), Some("C", NatSet(), And(
            Subset(b, positive), Subset(c, positive), Call("Infinite", b),
            Subset(Add(b, c), a), OrdinaryDensityOne(c))));
        return All("A", NatSet(), Imp(OrdinaryDensityOne(a), Par(witnesses)));
    }

    private static Formula RefutationFormula()
    {
        var full = SourceAssertion(Add(F.Id("B"), F.Id("C")));
        var restricted = SourceAssertion(RestrictedSumset());
        return new Formula.Not(Par(new Formula.Logic(Par(full), FormulaLogicOperator.Or, Par(restricted))));
    }

    private static Formula SourceAssertion(Formula sumset)
    {
        var h = F.Id("H");
        var n = F.Id("N");
        var a = F.Id("A");
        var b = F.Id("B");
        var c = F.Id("C");
        var positive = Call("Ici", D(1));
        var compatible = And(Subset(b, positive), Subset(c, positive),
            Call("Infinite", b), Subset(sumset, a));
        var shifts = All("B", NatSet(), All("C", NatSet(),
            Imp(Par(compatible), Par(GrowthZero(c, h)))));
        var witness = Some("A", NatSet(), And(Subset(a, positive), LowerBanachOne(a), Par(shifts)));
        var diverges = Eq(Under("lim", IndexToInfinity(PNat()), new Formula.Apply(h, [n])), Infty);
        return All("H", new Formula.TypeArrow(PNat(), PNat()), Imp(diverges, Par(witness)));
    }

    private static Formula GrowthZero(Formula c, Formula h)
    {
        var epsilon = F.Id("epsilon");
        var k = F.Id("K");
        var n = F.Id("N");
        var quotient = new Formula.Fraction(
            IntersectionCount(c, Call("Icc", D(1), n)), new Formula.Apply(h, [n]));
        var indices = All("K", PNat(), Some("N", PNat(), And(Le(k, n), Lt(quotient, epsilon))));
        return All("epsilon", Real(), Imp(Lt(D(0), epsilon), Par(indices)));
    }

    private static Formula RestrictedSumset()
    {
        var x = F.Id("x");
        var b = F.Id("b");
        var c = F.Id("c");
        var witnesses = Some("b", Nat(), Some("c", Nat(), And(
            Member(b, F.Id("B")), Member(c, F.Id("C")), Lt(b, c), Eq(Add(b, c), x))));
        return Seq(OpenBrace, x, Sp, InMacro, Sp, Nat(), Sp, Mid, Sp, witnesses, CloseBrace);
    }

    private static Formula OrdinaryDensityOne(Formula set)
    {
        var n = F.Id("N");
        var ratio = new Formula.Fraction(IntersectionCount(set, Call("Icc", D(1), n)), n);
        return Eq(Under("lim", IndexToInfinity(Nat()), ratio), D(1));
    }

    private static Formula LowerBanachOne(Formula a)
    {
        var m = F.Id("M");
        var n = F.Id("N");
        var window = Call("Icc", Add(m, D(1)), Add(m, n));
        var ratio = new Formula.Fraction(IntersectionCount(a, window), n);
        var windows = Under("inf", Member(m, PNat()), ratio);
        return Eq(Under("liminf", IndexToInfinity(PNat()), windows), D(1));
    }

    private static Formula IntersectionCount(Formula set, Formula window) =>
        Call("card", Call("inter", set, window));
    private static Formula IndexToInfinity(Formula domain) =>
        Seq(Member(F.Id("N"), domain), Comma, Sp, F.Id("N"), To, Infty);
    private static Formula Under(string operation, Formula index, Formula value) =>
        Seq(new Formula.Subscript(Seq(Operatorname, Grp(F.Id(operation))), index), Sp, value);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula PNat() => new Formula.Power(Nat(), Plus);
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula NatSet() => Call("Set", Nat());
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Member(Formula value, Formula set) => Seq(value, Sp, InMacro, Sp, set);
    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Subset(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(params Formula[] terms)
    {
        var result = terms[^1];
        for (var index = terms.Length - 2; index >= 0; --index)
            result = new Formula.Logic(terms[index], FormulaLogicOperator.And, result);
        return result;
    }
}

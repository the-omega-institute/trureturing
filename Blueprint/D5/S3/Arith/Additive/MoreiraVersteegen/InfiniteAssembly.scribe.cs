using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive.MoreiraVersteegen;

internal sealed class MoreiraVersteegenInfiniteAssemblyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/moreira2026growth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sumset obstruction in Moreira–Versteegen Question 9.3 exists exactly for positive epsilon at most one.",
        H("Moreira–Versteegen Question 9.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("source-interval-density"),
                DeclarationHandle.Create(Prefix + "sourceIntervalDensity"),
                H("Density in a positive window"),
                StatementSource.FromAuthor(Disp(WindowFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The offset M and length N are positive naturals. "
                    + "The closed window from M+1 through M+N contains exactly N integers. "
                    + "Filter the window by membership in A and divide its cardinality by N in the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("source-window-inf"),
                DeclarationHandle.Create(Prefix + "sourceWindowInf"),
                H("Infimum of the window densities"),
                StatementSource.FromAuthor(Disp(WindowInfFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each positive length N, take the infimum of the window densities "
                    + "over positive offsets M. The lower Banach density is the limit of these infima as N tends to infinity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("question-nine-three"),
                DeclarationHandle.Create(Prefix + "question_9_3"),
                H("Exact range of the density parameter"),
                StatementSource.FromAuthor(Disp(EndpointFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix a real epsilon greater than zero. There exists a positive integer k such that "
                        + "for every divergent H from positive naturals to positive naturals there is a set A of positive integers "
                        + "whose infima of length-N window densities converge to 1−epsilon, "
                        + "such that all sets B and C of positive integers with exactly k elements in B and B+C contained in A "
                        + "satisfy (2), if and only if epsilon is at most one. The same A works for every such pair. "
                        + "The limit of the infima equals their liminf, giving the source lower Banach density. "
                        + "The sumset consists of all sums, including sums with equal summands. The shift numerator counts C "
                        + "in the closed interval from 1 through N, and the denominator is H evaluated at N. "
                        + "Equation (2) asks for this real quotient to be arbitrarily small at arbitrarily late positive indices.")),
                    Paragraph(Text("The construction chooses a cell length L at least two with epsilon times L at least one. "
                        + "It then chooses k large enough for the finite translate-hitting criterion. Both choices depend only on epsilon. "
                        + "The deletion quota of cell j is floor(epsilon (j+1)L) minus floor(epsilon jL) and lies between one and L.")),
                    Paragraph(Text("Enumerate the k-point patterns so that each recurs at arbitrarily late stages. "
                        + "Choose increasing cell-aligned stage endpoints t(m), beginning at zero, with "
                        + "H(t(m+1)) at least (m+1)(t(m)+1), using the extension of H to zero in the assembly. "
                        + "In each stage the finite hitting theorem supplies a deletion set of the prescribed quotas. "
                        + "The complete-cell prefix deletion counts telescope. The surviving set before restriction to positive integers "
                        + "has count error at most 2L+1 from (1−epsilon)N in every length-N interval, uniformly over all nonnegative starts. "
                        + "Restriction preserves the counts in the positive source windows, so the infima of their densities converge to 1−epsilon.")),
                    Paragraph(Text("At a stage for B, take N = t(m+1) and b = max B. A compatible shift c between 1 and N "
                        + "satisfies c < t(m) or c ≥ N−b, since every translate contained in the stage meets a deletion. "
                        + "There are at most t(m)+b+1 such shifts, including the possible endpoint N. "
                        + "The ratio is at most (b+1)/(m+1). Given a positive tolerance and a positive index threshold, "
                        + "choose a recurring stage late enough that the bound is below the tolerance and its endpoint "
                        + "is at least the threshold. The quotient at this endpoint is the positive-natural quotient in (2).")),
                    Paragraph(Text("At epsilon equal to one the empty set suffices. When epsilon exceeds one, "
                        + "the printed question would require negative lower Banach density, which is impossible. "
                        + "The identity function is divergent, so the universal claim also fails in that range."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("moreira-versteegen-2026-question-9-3"),
                    ResolutionKind.Proved)))));

    private static Formula WindowFormula()
    {
        var a = F.Id("A");
        var m = F.Id("M");
        var n = F.Id("N");
        var window = Call("Icc", Add(m, D(1)), Add(m, n));
        return All("A", NatSet(), All("M", PNat(), All("N", PNat(),
            Eq(Call("sourceIntervalDensity", a, m, n),
                new Formula.Fraction(IntersectionCount(a, window), n)))));
    }

    private static Formula WindowInfFormula()
    {
        var a = F.Id("A");
        var n = F.Id("N");
        var windows = Under("inf", Seq(F.Id("M"), Sp, InMacro, Sp, PNat()),
            Call("sourceIntervalDensity", a, F.Id("M"), n));
        return All("A", NatSet(), All("N", PNat(), Eq(Call("sourceWindowInf", a, n), windows)));
    }

    private static Formula EndpointFormula()
    {
        var epsilon = F.Id("epsilon");
        var h = F.Id("H");
        var k = F.Id("k");
        var n = F.Id("N");
        var a = F.Id("A");
        var b = F.Id("B");
        var c = F.Id("C");
        var delta = F.Id("delta");
        var threshold = F.Id("K");
        var positive = Call("Ici", D(1));
        var ratio = new Formula.Fraction(IntersectionCount(c, Call("Icc", D(1), n)), Apply(h, n));
        var lateIndex = All("K", PNat(),
            Some("N", PNat(), And(Le(threshold, n), Lt(ratio, delta))));
        var smallRatios = All("delta", Real(), Imp(Lt(D(0), delta), Par(lateIndex)));
        var compatible = And(Subset(b, positive), Subset(c, positive),
            Eq(Call("ncard", b), k), Subset(Add(b, c), a));
        var shifts = All("B", NatSet(), All("C", NatSet(),
            Imp(Par(compatible), Par(smallRatios))));
        var densityLimit = Seq(new Formula.Subscript(Lim, PositiveIndex()), Sp,
            Call("sourceWindowInf", a, n));
        var setWitness = Some("A", NatSet(), And(Subset(a, positive),
            Eq(densityLimit, Sub(D(1), epsilon)), Par(shifts)));
        var diverges = Eq(Seq(new Formula.Subscript(Lim, PositiveIndex()), Sp, Apply(h, n)), Infty);
        var allGrowthFunctions = All("H", new Formula.TypeArrow(PNat(), PNat()),
            Imp(diverges, Par(setWitness)));
        var witness = Some("k", Nat(), And(Lt(D(0), k), Par(allGrowthFunctions)));
        var iff = new Formula.Logic(Par(witness), FormulaLogicOperator.Iff, Le(epsilon, D(1)));
        return All("epsilon", Real(), Imp(Lt(D(0), epsilon), Par(iff)));
    }

    private static Formula IntersectionCount(Formula set, Formula window) =>
        Call("card", Call("inter", set, window));
    private static Formula PositiveIndex() =>
        Seq(F.Id("N"), InMacro, Sp, PNat(), Comma, Sp, F.Id("N"), To, Infty);
    private static Formula Under(string operation, Formula index, Formula value) =>
        Seq(new Formula.Subscript(Seq(Operatorname, Grp(F.Id(operation))), index), Sp, value);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula PNat() => new Formula.Power(Nat(), Plus);
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula NatSet() => Call("Set", Nat());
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
    private static Formula Subset(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(params Formula[] terms)
    {
        var result = terms[^1];
        for (var index = terms.Length - 2; index >= 0; --index)
            result = new Formula.Logic(terms[index], FormulaLogicOperator.And, result);
        return result;
    }
}

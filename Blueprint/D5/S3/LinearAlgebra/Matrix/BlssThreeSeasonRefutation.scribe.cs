using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class BlssThreeSeasonRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/benaimlobrysaristrickler2025dispersal");

    private static readonly Formula A = F.Id("a"), B = F.Id("b"), M = F.Id("m"), T = F.Id("T");
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Complex = Seq(Mathbb, Grp(F.Id("C")));
    private static readonly Formula Zero = D(0);
    private static readonly Formula AtTop = Name("atTop");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact growth limits for the unidirectional three-season system.",
        H("Conjecture 2 for unidirectional migration"),
        Blocks(
            Entry("seasonOne", "First seasonal generator",
                Season("seasonOne", Row(Minus(A, M), Zero, Zero), Row(M, B, Zero), Row(Zero, Zero, B)),
                "Equation (40) gives this generator for the first third of the period."),
            Entry("seasonTwo", "Second seasonal generator",
                Season("seasonTwo", Row(B, Zero, M), Row(Zero, B, Zero), Row(Zero, Zero, Minus(A, M))),
                "Equation (40) gives this generator for the middle third of the period."),
            Entry("seasonThree", "Third seasonal generator",
                Season("seasonThree", Row(B, Zero, Zero), Row(Zero, Minus(A, M), Zero), Row(Zero, M, B)),
                "Equation (40) gives this generator for the last third of the period."),
            Entry("monodromy", "Monodromy of system (39)", Monodromy(),
                "Each season lasts T/3. The state is a column vector, so the first season acts through the rightmost factor."),
            Entry("growth", "Growth rate per unit time", Growth(),
                "The positive Perron root of the monodromy is the spectral radius after complexifying the matrix entrywise. "
                + "Taking its real value, logarithm and quotient by T gives the growth rate per unit of physical time."),
            Entry("claim", "Conjecture 2", Claim(),
                "For all real growth rates with b ≤ a, the large-migration limit at each positive period is claimed to be b. "
                + "The long-period limit at each positive migration rate is claimed to be (a + b − m)/2. "
                + "Both real atTop filters are eventually in the positive half-line."),
            Entry("correctedLimits", "Exact high-migration and long-period limits",
                LimitConjunction(Call("max", B, PeriodPrediction())),
                "Write h = T/3 and d = a − b − m. After removing exp(bT), the monodromy is the cube of "
                + "the nonnegative matrix with rows (0, 0, 1), (u, 0, 0), and (v, 1, 0). "
                + "Here u = exp(dh), with v = mh at d = 0 and v = (m/d)(u − 1) otherwise. "
                + "Its positive Perron root y satisfies y³ = vy + u and v ≤ y² ≤ v + u, with y ≥ 1. "
                + "The growth is b + log(y²)/(2h). For d > 0, both bounds on y² grow like exp(dh). "
                + "At d = 0 their logarithms grow sublinearly, and for d < 0 the upper bound stays bounded. "
                + "For fixed h > 0 at high migration, u tends to zero and v tends to one.",
                DescribeRole.Theorem),
            Entry("result", "Strict refutation", Seq(Neg, Sp, Parenthesized(ClaimBody())),
                "Take a = 1, b = −1 and m = 3. These rates satisfy a > 0 > b and a + 2b < 0. "
                + "The exact long-period limit is −1 at these parameters, whereas Conjecture 2 predicts −3/2. "
                + "Theorem 15 of the source already gives a lower bound of −1 for all positive periods, "
                + "which is sufficient to exclude the conjectured limit.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benaim-lobry-sari-strickler-2025-conjecture-2"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(string declaration, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Definition, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("blss-three-season-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            role == DescribeRole.Theorem ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) => new Formula.Apply(Name(name), [.. arguments]);
    private static Formula Row(Formula x, Formula y, Formula z) => Seq(OpenBracket, x, Comma, y, Comma, z, CloseBracket);
    private static Formula Minus(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Times(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Real, body);

    private static Formula Rates(Formula body) => All("a", All("b", All("m", body)));

    private static Formula Season(string name, Formula first, Formula second, Formula third) =>
        Rates(Equal(Call(name, A, B, M), Row(first, second, third)));

    private static Formula SeasonalExponential(string season) =>
        Call("exp", Times(new Formula.Fraction(T, D(3)), Call(season, A, B, M)));

    private static Formula Monodromy() =>
        Rates(All("T", Equal(Call("monodromy", A, B, M, T),
            Times(Times(SeasonalExponential("seasonThree"), SeasonalExponential("seasonTwo")),
                SeasonalExponential("seasonOne")))));

    private static Formula Growth()
    {
        Formula matrix = Call("monodromy", A, B, M, T);
        Formula radius = Call("spectralRadius", Complex, Call("map", matrix, Call("algebraMap", Real, Complex)));
        return Rates(All("T", Equal(Call("growth", A, B, M, T),
            new Formula.Fraction(Call("log", Call("toReal", radius)), T))));
    }

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Claim() => new Formula.Logic(Name("claim"), FormulaLogicOperator.Iff, ClaimBody());

    private static Formula PeriodPrediction() => new Formula.Fraction(Minus(Add(A, B), M), D(2));

    private static Formula ClaimBody() => LimitConjunction(PeriodPrediction());

    private static Formula LimitConjunction(Formula periodLimit)
    {
        Formula growth = Call("growth", A, B, M, T);
        Formula migration = All("T", Imp(new Formula.Relation(Zero, FormulaRelationOperator.LessThan, T),
            Call("Tendsto", Seq(M, Sp, Mapsto, Sp, growth), AtTop, Call("nhds", B))));
        Formula period = All("m", Imp(new Formula.Relation(Zero, FormulaRelationOperator.LessThan, M),
            Call("Tendsto", Seq(T, Sp, Mapsto, Sp, growth), AtTop,
                Call("nhds", periodLimit))));
        return All("a", All("b", Imp(new Formula.Relation(B, FormulaRelationOperator.LessThanOrEqual, A),
            new Formula.Logic(migration, FormulaLogicOperator.And, period))));
    }
}

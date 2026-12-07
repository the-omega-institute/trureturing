using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupActions;

internal sealed class BouthatTripathiOrbitLogConcavityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/bouthattripathi2025subsetorbits");
    private static readonly OpenProblemResolutionClaim Resolution = new(
        ProblemSlugRef.Create("bouthat-tripathi-2025-orbit-log-concavity-problem-2"),
        ResolutionKind.Refuted);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-sided subset orbits and failure of eventual global log-concavity.",
        H("Bouthat–Tripathi Problem 2"),
        Blocks(
            Node("T", "Two-sided subset orbit count", OrbitCount(), DescribeRole.Definition,
                "The finite subsets of permutations of Fin n have cardinality k. The direct product acts by left multiplication and inverse right multiplication. Inversion ranges over all right multipliers, so the quotient identifies exactly the two-sided translates in Section 1.1.",
                literature: true),
            Node("floorIndex", "Floor index", FloorIndex(), DescribeRole.Definition,
                "Both divisions inside the floor are real divisions. The floor returns an integer.",
                literature: true),
            Node("normalization", "Normalization", Normalization(), DescribeRole.Definition,
                "Here the binomial index uses natural division. The first display in Corollary 1.2 uses this central binomial normalization.",
                literature: true),
            Node("B", "Normalized orbit profile", Profile(), DescribeRole.Definition,
                "Corollary 1.2 uses the one-based interval [n!] for its zero extension. The underlying orbit count includes k = 0 as in Section 1.1.",
                literature: true),
            Node("claim", "Eventual global log-concavity", Equal(F.Id("claim"), Parens(Claim())), DescribeRole.Definition,
                "Problem 2 asks whether an integer N exists such that Bₙ is log-concave for every natural n at least N, and asks for the least such N if one exists.",
                literature: true),
            Node("result", "No integer threshold", Seq(Neg, Sp, Parens(Claim())), DescribeRole.Theorem,
                "For every n ≥ 3 write m = n!. The full set gives one orbit, and complements of singletons give one orbit by left transitivity. Complementation commutes with translation. The order of the relative permutation of an unordered pair is unchanged by translation or swapping the pair. A transposition and a 3-cycle paired with the identity therefore give distinct orbits of complements of size m−2. Consequently the middle count squared is one and the product of the adjacent counts is at least two. Tripathi (2025), cited in Section 1.1, already gives the exact two-subset count and complement symmetry.",
                "At each of the three consecutive size indices m−2, m−1, m, subtract m/2 and divide by the positive scale √(m/4). The resulting equally spaced real arguments have exactly those floor indices. The same positive normalization occurs twice on either side of the midpoint inequality, so the strict discrete inequality refutes log-concavity. For each integer threshold choose n = max(3, N.toNat). The midpoint is √m − 2/√m and leaves the fixed-argument regime of Corollary 1.3.",
                resolution: Resolution))));

    private static DocumentBlock Node(
        string name, string heading, Formula formula, DescribeRole role, string prose,
        string? continuation = null, bool literature = false, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create("bouthat-tripathi-orbit-log-concavity-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(heading),
        StatementSource.FromAuthor(Disp(formula)),
        literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
        continuation is null ? Blocks(Paragraph(Text(prose))) : Blocks(Paragraph(Text(prose)), Paragraph(Text(continuation))),
        role, resolution);

    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula M() => Seq(F.Id("n"), Bang);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula IntType() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula B(Formula x) => new Formula.Apply(new Formula.Subscript(F.Id("B"), F.Id("n")), [x]);
    private static Formula K(Formula x) => new Formula.Apply(new Formula.Subscript(F.Id("k"), F.Id("n")), [x]);
    private static Formula L() => new Formula.Subscript(Lambda, F.Id("n"));
    private static Formula Count(Formula k) => Call("T", F.Id("n"), k);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula OrbitCount()
    {
        var sn = new Formula.Subscript(F.Id("S"), F.Id("n"));
        var set = Seq(OpenBrace, F.Id("A"), Sp, Subseteq, Sp, sn, Sp, Mid, Sp, Lvert, Sp, F.Id("A"), Rvert, Eq, F.Id("k"), CloseBrace);
        return Equal(Count(F.Id("k")), Seq(Lvert, set, Slash, Sim, Rvert));
    }

    private static Formula FloorIndex() =>
        Equal(K(F.Id("x")), new Formula.Floor(
            Add(Div(M(), D(2)), Multiply(F.Id("x"), Seq(Sqrt, Grp(Div(M(), D(4))))))));

    private static Formula Normalization()
    {
        var choose = Seq(Operatorname, Grp(F.Id("choose")), Parens(Seq(M(), Comma, Sp, new Formula.Floor(Div(M(), D(2))))));
        return Equal(L(), Div(choose, new Formula.Power(Parens(M()), D(2))));
    }

    private static Formula Profile()
    {
        var x = F.Id("x");
        var index = K(x);
        var guard = Seq(D(1), Sp, Le, Sp, index, Sp, Le, Sp, M());
        return new Formula.Aligned([
            Seq(guard, Sp, Implies, Sp, B(x), Amp, Eq, Div(Count(index), L())),
            Seq(Neg, Parens(guard), Sp, Implies, Sp, B(x), Amp, Eq, D(0))]);
    }

    private static Formula Claim()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var t = F.Id("t");
        var weight = Subtract(D(1), t);
        var lhs = Multiply(new Formula.Power(B(x), weight), new Formula.Power(B(y), t));
        var rhs = B(Add(Multiply(Parens(weight), x), Multiply(t, y)));
        return Bind(FormulaQuantifier.Exists, "N", IntType(),
            Bind(FormulaQuantifier.ForAll, "n", Nat(),
                Seq(F.Id("N"), Sp, Le, Sp, Parens(Seq(F.Id("n"), Colon, Sp, IntType())), Sp, Implies, Sp,
                    Bind(FormulaQuantifier.ForAll, "x", Real(), Bind(FormulaQuantifier.ForAll, "y", Real(),
                        Bind(FormulaQuantifier.ForAll, "t", Real(),
                            Seq(D(0), Lt, t, Lt, D(1), Sp, Implies, Sp, lhs, Sp, Le, Sp, rhs)))))));
    }
}

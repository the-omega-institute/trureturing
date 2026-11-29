using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permanental;

internal sealed class SunTrigonometricPermanentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Fourier/sun2022arithmeticpermanents");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sun’s odd composite sine and tangent permanent congruences.",
        H("Sun’s sine and tangent permanent congruences"),
        Blocks(
            Node("s", Definition("s", "sin", true), DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Equation (1.19) defines the sine permanent with the factor 2^((n−1)/2) divided by the positive square root of n."),
            Node("t", Definition("t", "tan", false), DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Equation (1.22) defines the tangent permanent with the factor one divided by the positive square root of n."),
            Node("claim", Eq(F.Id("claim"), Par(Claim())), DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Conjecture 4.6(i), p. 27: “If n > 1 is odd and composite, then sₙ ≡ 0 (mod n).” Conjecture 4.7(i), p. 27: “For any odd composite number n > 1, we have tₙ ≡ 0 (mod n).” The existential integers identify the real expressions with the integer quantities in these congruences."),
            Node("factorialSquare", Stronger(), DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "PermanentCycles groups columns into all permutation cycles, including singletons. The signed sum cancels noninjective row assignments in pairs. OddCyclicPermanent pairs opposite coefficients and characters at order 2m + 1. For inversion-invariant integral columns, character orthogonality gives integral cycle sums, each congruent to m times the corresponding augmentation product modulo 2m + 1. OddCyclicTrigColumns proves inversion invariance and augmentation k for the sine and tangent columns at positive index k. Character evaluation times the first-column entry recovers the trigonometric matrix entry. OddCyclicTrigProducts uses primitive roots and the double-angle identity to compute the first-column products as √n/2^m and √n, respectively. The constant-row augmentation permanent is m! times the product of the positive indices, hence (m!)². For odd composite n, the factorial square is divisible by n as shown in result. The congruence for T then gives Conjecture 4.7(i).",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-2108-conjecture-4-7-i"), ResolutionKind.Proved)),
            Node("result", Claim(), DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "Every odd composite order is a product of two factors at least three. Both factors are at most the number of columns, so their product divides the square of its factorial. Inversion of the permutation identifies the column-indexed permanent with the source’s row-indexed permanent. The first conjunct gives Conjecture 4.6(i) and the second gives Conjecture 4.7(i).",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-2108-conjecture-4-6-i"), ResolutionKind.Proved))), []));

    private static Formula Definition(string name, string function, bool sine)
    {
        var n = F.Id("n");
        var j = F.Id("j");
        var k = F.Id("k");
        var length = Half(n);
        var pi = Qualified("Real", "pi");
        var jIndex = Add(Cast(Apply(Qualified("Fin", "val"), j), Reals()), D(1));
        var kIndex = Add(Cast(Apply(Qualified("Fin", "val"), k), Reals()), D(1));
        var indexType = Apply(F.Id("Fin"), length);
        var numerator = Mul(Mul(sine ? Mul(D(2), pi) : pi, Par(jIndex)), Par(kIndex));
        var entry = Apply(Qualified("Real", function), new Formula.Fraction(numerator, Cast(n, Reals())));
        var matrix = Apply(Qualified("Matrix", "of"),
            Par(Seq(LambdaLower, Sp, j, Sp, k, Colon, Sp, indexType, Sp, Mapsto, Sp, entry)));
        var factor = new Formula.Fraction(sine ? new Formula.Power(D(2), length) : D(1),
            Apply(Qualified("Real", "sqrt"), Cast(n, Reals())));
        return Bind(FormulaQuantifier.ForAll, "n", Naturals(),
            Eq(Apply(F.Id(name), n), Mul(factor, Apply(Qualified("Matrix", "permanent"), matrix))));
    }

    private static Formula Claim()
    {
        var n = F.Id("n");
        Formula Branch(string name, string witness)
        {
            var z = F.Id(witness);
            return Par(Bind(FormulaQuantifier.Exists, witness, Integers(),
                And(Eq(Apply(F.Id(name), n), Cast(z, Reals())), Divides(Cast(n, Integers()), z))));
        }
        return Bind(FormulaQuantifier.ForAll, "n", Naturals(),
            Implies(Less(D(1), n), Implies(Apply(F.Id("Odd"), n),
                Implies(new Formula.Not(Apply(Qualified("Nat", "Prime"), n)),
                    And(Branch("s", "S"), Branch("t", "T"))))));
    }

    private static Formula Stronger()
    {
        var n = F.Id("n");
        var s = F.Id("S");
        var t = F.Id("T");
        var rhs = new Formula.Power(Cast(Apply(Qualified("Nat", "factorial"), Half(n)), Integers()), D(2));
        return Bind(FormulaQuantifier.ForAll, "n", Naturals(),
            Implies(Less(D(1), n), Implies(Apply(F.Id("Odd"), n),
                Bind(FormulaQuantifier.Exists, "S", Integers(),
                    Bind(FormulaQuantifier.Exists, "T", Integers(),
                        And(Eq(Apply(F.Id("s"), n), Cast(s, Reals())),
                            And(Eq(Apply(F.Id("t"), n), Cast(t, Reals())),
                                And(Divides(Cast(n, Integers()), Sub(s, rhs)),
                                    Divides(Cast(n, Integers()), Sub(t, rhs))))))))));
    }

    private static DocumentBlock Node(string declaration, Formula formula, DescribeRole role,
        AssessedProvenance provenance, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration == "factorialSquare" ? "factorial-square" : declaration),
            DeclarationHandle.Create(Prefix + declaration), H(declaration), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Apply(Formula f, params Formula[] arguments) => new Formula.Apply(f, [.. arguments]);
    private static Formula Qualified(string domain, string name) => Seq(Operatorname, Grp(F.Id(domain), Dot, F.Id(name)));
    private static Formula Bind(FormulaQuantifier q, string n, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(n), type, body);
    private static Formula Half(Formula n) => new Formula.Fraction(Sub(n, D(1)), D(2));
    private static Formula Cast(Formula a, Formula type) => Par(Seq(a, Colon, Sp, type));
    private static Formula Par(Formula a) => Seq(Open, a, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Divides(Formula a, Formula b) => Seq(a, Sp, Mid, Sp, Par(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}

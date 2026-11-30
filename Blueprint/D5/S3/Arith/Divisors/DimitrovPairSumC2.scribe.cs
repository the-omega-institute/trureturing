using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class DimitrovPairSumC2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Divisors/DimitrovPairSumC2.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/dimitrov2026c2");
    private static readonly LibraryNoteRef ReciprocalBoundSource =
        LibraryNoteRef.Create("D5/L/ArithUnits/mazur2026reciprocal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The powered pair-sum reciprocal-product bound for all n ≥ 2 and k ≥ 1.",
        H("Dimitrov's second pair-sum inequality"),
        Blocks(
            Node("claim", "The complete second conjecture", ClaimBody(),
                "Conjecture 2 of arXiv:2606.12484v1 quantifies integers n at least two and k at least one. "
                + "Nat.totient is Euler's function, psi is Dedekind's prime-power product, and ArithmeticFunction.sigma 1 "
                + "is the sum of positive divisors. Each entire pair sum is raised to k, and every quotient is real.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The full second inequality", ClaimBody(),
                "Let x=φ(n)+ψ(n), y=φ(n)+σ(n), z=ψ(n)+σ(n) and q=(n+1)/n. "
                + "Totient positivity and the arithmetic bounds give 0<x≤y and z>0. The first projection of "
                + "DimitrovPsiSigmaSeparation.separation gives q≤z/y. Raising to k gives "
                + "0<X≤Y≤Z and q^k≤Z/Y, where X=x^k, Y=y^k and Z=z^k. "
                + "Apply DimitrovLowerBoundsC4C5.ordered_reciprocal_bound to Z⁻¹, Y⁻¹, X⁻¹ "
                + "with threshold q^k, since Y⁻¹/Z⁻¹=Z/Y. The reciprocal product is invariant under inversion "
                + "and permutation. Apply the port of FrontierMathLean.paper_bound_eq_normalized at u=n, v=n+1 "
                + "and the same k to obtain the displayed bound. Michael Mazur directed the upstream Lean development. "
                + "This project adapted the upstream reciprocal-product inequality into the ordered supplier and "
                + "ported the normalization lemma under Apache-2.0.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source, ReciprocalBoundSource),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("dimitrov-2606-12484-conjecture-2"), ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("dimitrov-c2-" + name),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula ClaimBody()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula phi = Cast(Call(Q("Nat", "totient"), n));
        Formula psi = Cast(Call(Named("psi"), n));
        Formula sigma = Cast(Call(Q("ArithmeticFunction", "sigma"), D(1), n));
        Formula x = Pow(Add(phi, psi), k);
        Formula y = Pow(Add(phi, sigma), k);
        Formula z = Pow(Add(psi, sigma), k);
        Formula lhs = Mul(Parenthesized(Add(Add(x, y), z)),
            Parenthesized(Add(Add(Div(D(1), x), Div(D(1), y)), Div(D(1), z))));
        Formula u = Pow(Cast(n), Mul(D(2), k));
        Formula v = Pow(Add(Cast(n), D(1)), Mul(D(2), k));
        Formula w = Mul(Pow(Cast(n), k), Pow(Add(Cast(n), D(1)), k));
        Formula rhs = Div(Add(Add(Mul(D(5), w), Mul(D(2), v)), Mul(D(2), u)), w);
        return All("n", Naturals(), Imp(Le(D(2), n),
            All("k", Naturals(), Imp(Le(D(1), k), Ge(lhs, rhs)))));
    }

    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Reals()));
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(Parenthesized(value), exponent);
    private static Formula Div(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Mul(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Le(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Ge(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.GreaterThanOrEqual, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Q(string owner, string name) => Seq(Named(owner), Dot, Named(name));
    private static Formula Call(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}

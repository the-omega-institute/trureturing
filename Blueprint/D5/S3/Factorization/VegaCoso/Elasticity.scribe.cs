using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class ElasticityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Elasticity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every real bound one element has an atomic factorization of length two and another of length greater than twice the bound.",
        H("Unbounded elasticity in the one-fixed-point monoid"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-elasticity"),
            DeclarationHandle.Create(Module + ".two_atomic_factorizations_real"),
            H("Unbounded elasticity in the one-fixed-point monoid"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/vegacoso2026spectraldualityskeletons")),
            Blocks(Paragraph(Text(
                    "M denotes FixedOne, the monoid of symmetric finite formal real-exponent sums with natural "
                    + "coefficients and odd augmentation. For even n ≥ 2, set B = n(X + X⁻¹) + n² + 1, V = X + X⁻¹ − "
                    + "1, T = 1 + X + X⁻¹ and U = 1 + X² + X⁻². Use the least k for which BᵏV is coefficientwise "
                    + "nonnegative. Then (BᵏV)T = BᵏU, with all listed factors irreducible in M. Both factorizations "
                    + "have the same product. Proposition 4.21 transports these factorizations to the reduced "
                    + "skeleton monoid, answering Section 7 item 3."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create("vega-coso-2026-fixed-one-elasticity"), ResolutionKind.Proved)))));

    private static Formula Statement() =>
        new Formula.Aligned([
            Seq(
                Forall,
                Sp,
                F.Id("R"),
                Colon,
                Sp,
                MathbbType("R"),
                Comma,
                Sp,
                Exists,
                Sp,
                F.Id("p"),
                Colon,
                Sp,
                F.Id("M"),
                Comma,
                Sp,
                Exists,
                Sp,
                F.Id("s"),
                Comma,
                Sp,
                F.Id("l"),
                Colon,
                Sp,
                Call("List", F.Id("M")),
                Comma),
            Seq(
                Seq(
                    Open,
                    Seq(
                        Forall,
                        Sp,
                        F.Id("a"),
                        Sp,
                        InMacro,
                        Sp,
                        F.Id("s"),
                        Comma,
                        Sp,
                        Call("Irreducible", F.Id("a"))),
                    Close),
                Sp,
                Land,
                Sp,
                Seq(
                    Open,
                    Seq(
                        Forall,
                        Sp,
                        F.Id("a"),
                        Sp,
                        InMacro,
                        Sp,
                        F.Id("l"),
                        Comma,
                        Sp,
                        Call("Irreducible", F.Id("a"))),
                    Close),
                Sp,
                Land),
            Seq(
                Seq(Call("prod", F.Id("s")), Sp, Eq, Sp, F.Id("p")),
                Sp,
                Land,
                Sp,
                Seq(Call("prod", F.Id("l")), Sp, Eq, Sp, F.Id("p")),
                Sp,
                Land),
            Conjunction(
                Seq(Call("length", F.Id("s")), Sp, Eq, Sp, D(2)),
                Seq(
                    Seq(D(2), Sp, Cdot, Sp, F.Id("R")),
                    Sp,
                    Lt,
                    Sp,
                    Seq(Open, Seq(Call("length", F.Id("l")), Colon, Sp, MathbbType("R")), Close)))]);

    private static Formula MathbbType(string symbol) => Seq(Mathbb, Grp(F.Id(symbol)));

    private static Formula Conjunction(params Formula[] clauses)
    {
        var terms = new List<Formula> { clauses[0] };
        foreach (var clause in clauses.Skip(1))
        {
            terms.AddRange([Sp, Land, Sp, clause]);
        }
        return Seq([.. terms]);
    }

    private static Formula Call(string name, params Formula[] arguments)
    {
        var terms = new List<Formula> { Operatorname, Grp(F.Id(name)), Open, arguments[0] };
        foreach (var argument in arguments.Skip(1))
        {
            terms.AddRange([Comma, Sp, argument]);
        }
        terms.Add(Close);
        return Seq([.. terms]);
    }
}

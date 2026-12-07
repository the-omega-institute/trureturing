using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class ThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Threshold";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least feasible exponent lies strictly above half the parameter and at most at the parameter.",
        H("Bounds for the first feasible correction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vega-coso-threshold"),
                DeclarationHandle.Create(Module + ".leastExponent_bounds"),
                H("Bounds for the first feasible correction"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For positive n, leastExponent(n) is the least natural k for which base(n)ᵏ times quadratic has "
                        + "nonnegative coefficients. The central coefficients satisfy a derivative recurrence. Together "
                        + "with nonnegativity at the center, it forces n² + 1 ≤ 2nk."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vega-coso-laurent"),
                DeclarationHandle.Create(Module + ".laurent_feasible_iff"),
                H("Feasibility in Laurent coordinates"),
                StatementSource.FromAuthor(Disp(LaurentStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "The symmetric base is Y⁻¹ base(n) and the signed factor is Y⁻¹ quadratic, both in the Laurent "
                        + "variable Y. LaurentNonneg tests every integer exponent and Nonneg tests every natural degree "
                        + "in an ordinary polynomial."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Bind(
            Forall,
            "n",
            MathbbType("N"),
            Seq(
                Seq(D(2), Sp, Le, Sp, F.Id("n")),
                Sp,
                Rightarrow,
                Sp,
                Seq(
                    Open,
                    Conjunction(
                        Seq(
                            Seq(Call("floor", Seq(F.Id("n"), Sp, Slash, Sp, D(2))), Sp, Plus, Sp, D(1)),
                            Sp,
                            Le,
                            Sp,
                            Call("leastExponent", F.Id("n"))),
                        Seq(Call("leastExponent", F.Id("n")), Sp, Le, Sp, F.Id("n"))),
                    Close)));

    private static Formula LaurentStatement() =>
        Bind(
            Forall,
            "n",
            MathbbType("N"),
            Bind(
                Forall,
                "k",
                MathbbType("N"),
                Seq(
                    Call(
                        "LaurentNonneg",
                        Seq(
                            Seq(Call("symmetricBase", F.Id("n")), Caret, Grp(F.Id("k"))),
                            Sp,
                            Cdot,
                            Sp,
                            F.Id("signedFactor"))),
                    Sp,
                    Leftrightarrow,
                    Sp,
                    Call(
                        "Nonneg",
                        Seq(
                            Seq(Call("base", F.Id("n")), Caret, Grp(F.Id("k"))),
                            Sp,
                            Cdot,
                            Sp,
                            F.Id("quadratic"))))));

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

    private static Formula Bind(Formula quantifier, string variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, F.Id(variable), Colon, Sp, type, Comma, Sp, body);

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

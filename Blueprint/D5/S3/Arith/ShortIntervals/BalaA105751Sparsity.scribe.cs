using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ShortIntervals;

internal sealed class BalaA105751SparsityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear valuation excess occurs at a logarithmic-square number of indices.",
        H("Sparse split-prime valuation excess in A105751"),
        Blocks(Describe.Lean(
            DescribeId.Create("bala-a105751-sparse-excess"),
            DeclarationHandle.Create(
                "D5/S3/Arith/ShortIntervals/BalaA105751Sparsity.sparseExcess"),
            H("Cardinality of the exceptional set"),
            StatementSource.FromAuthor(TheoremFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Use the imaginary part of P(0,n) for the nth term. For an odd prime p, "
                    + "any pair of roots of k squared plus one modulo a positive power of p "
                    + "agree up to sign. Each residue class contributes at most the interval "
                    + "length divided by the modulus plus one. The square of the common "
                    + "content divides the product of the norms, so the content valuation "
                    + "is at most n divided by p − 1 plus the base-p logarithm of n squared plus one.")),
                Paragraph(Text(
                    "Let L be one plus the base-two logarithm of N + 1 and choose a positive "
                    + "integer K with epsilon times K at least four. Below KL there are fewer "
                    + "than KL indices. Above that threshold the common prime power bound "
                    + "separates two exceptions within a dyadic block by at least the block's "
                    + "lower endpoint divided by KL. Quotient bins then bound the count in "
                    + "each block, and summing across the blocks gives the square of the logarithm.")),
                Paragraph(Text(
                    "The valuation uses Mathlib's value at zero. The upper-tail bound is valid "
                    + "with that convention. Bala's pointwise split-prime asymptotic remains open."))),
            DescribeRole.Theorem))));

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Bind(FormulaQuantifier q, string name, Formula domain, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        Seq(Operatorname, Grp(F.Id(name)), Open,
            arguments.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Close);

    private static Formula TheoremFormula()
    {
        Formula p = F.Id("p"), e = F.Id("e"), c = F.Id("C"), n = F.Id("n"), N = F.Id("N");
        Formula positiveExcess = Seq(D(0), Sp, Lt, Sp, e);
        Formula numerator = new Formula.Fraction(n, Seq(p, Sp, Minus, Sp, D(1)));
        Formula yn = Call("Im", Call("P", D(0), n));
        Formula exceptional = Seq(OpenBrace, n, Sp, Mid, Sp, D(4), Sp, Le, Sp, n, Sp, Le, Sp, N,
            Sp, Land, Sp, numerator, Sp, Plus, Sp, e, Sp, Cdot, Sp, n, Sp, Le, Sp,
            Call("padicValInt", p, yn), CloseBrace);
        Formula logSquared = new Formula.Power(Call("log", Seq(N, Sp, Plus, Sp, D(1))), D(2));
        Formula bound = Seq(new Formula.Absolute(exceptional), Sp, Le, Sp, c, Sp, Cdot, Sp,
            logSquared);
        Formula uniform = Bind(FormulaQuantifier.ForAll, "N", Nat,
            Seq(D(4), Sp, Le, Sp, N, Sp, Rightarrow, Sp, bound));
        Formula exists = Bind(FormulaQuantifier.Exists, "C", Real,
            Seq(D(0), Sp, Lt, Sp, c, Sp, Land, Sp, Open, uniform, Close));
        Formula allExcesses = Bind(FormulaQuantifier.ForAll, "e", Real,
            Seq(positiveExcess, Sp, Rightarrow, Sp, exists));
        return Disp(Bind(FormulaQuantifier.ForAll, "p", Nat,
            Seq(Call("Prime", p), Sp, Rightarrow, Sp,
                Call("mod", p, D(4)), Sp, Eq, Sp, D(1), Sp, Rightarrow, Sp, allExcesses)));
    }
}

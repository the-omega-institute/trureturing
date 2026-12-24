using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class InteriorEndpointTiltDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt";
    private static readonly Formula L = F.Id("L");
    private static readonly Formula U = F.Id("U");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula M = F.Id("m");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula R = F.Id("R");
    private static readonly Formula C = F.Id("C");
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real endpoint evaluation and tilt for the leading signed Cauchy hooks.",
        H("Endpoint and tilt factorization of the leading Cauchy hooks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-interior-endpoint-tilt-factorization"),
                DeclarationHandle.Create(Module + ".endpoint_tilt_factorization"),
                H("Factorization of the normal-equation response"),
                StatementSource.FromAuthor(Disp(Factorization())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "NormalEquations supplies the real Gram and first tilt moments of the monic "
                    + "shifted Legendre modes and the normal-equation response at zero tilt. "
                    + "Evaluating the modes at the endpoints gives two outer products. The tilt "
                    + "moment contributes only in the top row and column. The finite solve "
                    + "divides each column by its positive monic squared norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-interior-signed-third-minor"),
                DeclarationHandle.Create(Module + ".signed_third_minor"),
                H("Exact initial third minor"),
                StatementSource.FromAuthor(Disp(ThirdMinor())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The unit lower triangular residual change and the unit upper triangular "
                        + "coefficient change have determinant one. The products of the row "
                        + "and column signs cancel. The two endpoint factors and the tilt "
                        + "factor give the negative of thirdMinorMagnitude, with the full "
                        + "leading-coefficient ratios from the orthonormal output modes.")),
                    Paragraph(Text(
                        "This is the finite formula in equation (16) under the source "
                        + "normal-equation and hook-coordinate premises. The Gram and tilt "
                        + "integral identities in those equations are supplied as premises. "
                        + "[Reviewed proof](https://github.com/the-omega-institute/trureturing-books/issues/10425#issuecomment-7693098620) "
                        + "and [formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/2078)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-interior-signed-hooks-rank"),
                DeclarationHandle.Create(Module + ".signed_hooks_rank"),
                H("Rank of a finite signed hook block"),
                StatementSource.FromAuthor(Disp(HookRank())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The product through three columns bounds the response rank above. "
                    + "The initial three rows and columns have a nonzero determinant, giving "
                    + "the lower bound. Invertible basis changes and the two nonzero diagonal "
                    + "sign and scale matrices preserve that rank."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula MatrixOf(Formula rows, Formula columns) => Call("Matrix", rows, columns, Reals);

    private static Formula Bind(Formula variable, Formula type) => Seq(variable, Colon, type);

    private static Formula BindAll(params Formula[] binders)
    {
        var parts = new List<Formula> { Forall, Sp };
        foreach (var binder in binders)
        {
            parts.Add(Seq(Open, binder, Close));
            parts.Add(Sp);
        }
        parts.Add(Comma);
        parts.Add(Sp);
        return Seq([.. parts]);
    }

    private static Formula Imply(Formula premise) => Seq(premise, Sp, Implies, Sp);

    private static Formula System() => Call("NormalEquations", L, U, K, A);

    private static Formula Physical() => Seq(D(0), Lt, L, Sp, Land, Sp, L, Lt, U);

    private static Formula Factorization() => Seq(
        BindAll(Bind(L, Reals), Bind(U, Reals), Bind(K, Naturals), Bind(M, Naturals),
            Bind(N, Naturals), Bind(A, MatrixOf(M, N))),
        Imply(Seq(L, Lt, U, Sp, Land, Sp, N, Le, Sp, K, Sp, Land, Sp, System())),
        A, Eq, Multiply(Call("outputMoments", L, U, K, M), Call("inputMoments", L, U, K, N)));

    private static Formula ThirdMinor()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var c = F.Id("c");
        var d = F.Id("d");
        var e = F.Id("e");
        var f = F.Id("f");
        var g = F.Id("G");
        var det = Call("det", g);
        var signed = Call("signedHooks", K, Call("residualChange", a, b, c), A,
            Call("coefficientChange", d, e, f));
        return Seq(
            Begin, Grp(F.Id("gathered")),
            BindAll(Bind(L, Reals), Bind(U, Reals), Bind(K, Naturals), Bind(A, MatrixOf(D(3), D(3)))),
            RowBreak, Grp(),
            Imply(Seq(Physical(), Sp, Land, Sp, D(3), Le, Sp, K, Sp, Land, Sp, System())),
            BindAll(Bind(a, Reals), Bind(b, Reals), Bind(c, Reals),
                Bind(d, Reals), Bind(e, Reals), Bind(f, Reals)),
            RowBreak, Grp(),
            Operatorname, Grp(F.Id("let")), Sp, g, Eq, signed, Comma, Sp,
            det, Eq, Minus, Call("thirdMinorMagnitude", L, U, K), Sp, Land, Sp, det, Lt, D(0),
            End, Grp(F.Id("gathered")));
    }

    private static Formula HookRank() => Seq(
        Begin, Grp(F.Id("gathered")),
        BindAll(Bind(L, Reals), Bind(U, Reals), Bind(K, Naturals), Bind(M, Naturals),
            Bind(N, Naturals), Bind(A, MatrixOf(M, N)), Bind(R, MatrixOf(M, M)), Bind(C, MatrixOf(N, N))),
        RowBreak, Grp(),
        Imply(Seq(Physical(), Sp, Land, Sp, D(3), Le, Sp, M, Sp, Land, Sp, D(3), Le, Sp, N,
            Sp, Land, Sp, N, Le, Sp, K, Sp, Land, Sp, System())),
        RowBreak, Grp(),
        Imply(Seq(Call("det", R), Neq, D(0), Sp, Land, Sp, Call("det", C), Neq, D(0))),
        Call("rank", Call("signedHooks", K, R, A, C)), Eq, D(3),
        End, Grp(F.Id("gathered")));
}

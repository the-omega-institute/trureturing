using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadeExactSizeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var q = F.Id("q");
        var weightSum = Apply(F.Id("S"), k);
        var padding = F.Id("K");
        var paddingThreshold = Apply(Sub(F.Id("K"), D(0)), k);
        var scaleBound = Apply(F.Id("L"), k);
        var floorLog = new Formula.Floor(Fraction(new Formula.Log(D(2), n), D(6, 4, 0)));
        var coefficient = Fraction(D(1), D(1, 2, 8, 0));
        var sizeThreshold = Pow(D(2), D(1, 9, 2, 0));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact-size CTLN witnesses at the cascade ratio with a logarithmic lower bound.",
            H("A logarithmic lower bound for non-clique CTLN stability"),
            Blocks(
                Paragraph(Text("For a loopless directed graph on n vertices, the non-edge matrix N has zero diagonal and a one at row i and column j exactly when the arc from j to i is missing. Let I be the identity and J the all-ones matrix. The CTLN matrix is "),
                    Math(Equal(CtlnMatrix(F.Id("N")), Add(Add(Multiply(Varepsilon, F.Id("I")),
                        Multiply(Subtract(D(1), Varepsilon), F.Id("J"))),
                        Multiply(Add(DeltaLower, Varepsilon), F.Id("N"))))), Text(".")),
                Describe.Lean(DescribeId.Create("ctln-exact-size-witness"),
                    DeclarationHandle.Create(Owner + "HasWitness"), H("Exact-size non-clique networks"),
                    StatementSource.FromAuthor(Disp(WitnessFormula())),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The missing off-diagonal arc makes the full support a non-clique. At uniform input one, a strictly positive solution of the matrix equation is a fixed point. Its threshold inputs are strictly positive, so the linearization there is minus the CTLN matrix. Positive stability means that every eigenvalue of the CTLN matrix over the complex numbers has strictly positive real part.")),
                        Paragraph(Text("Nondegeneracy means that every nonempty principal block has nonzero determinant, and that replacing any one column of any such block by the all-ones vector also gives nonzero determinant. These are the conditions of Section 2 of Liu's preprint (arXiv:2612.00072v2)."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ctln-logarithmic-lower-bound"),
                    DeclarationHandle.Create(Owner + "exists_logarithmic_witnesses"),
                    H("A logarithmic lower bound at every sufficiently large size"),
                    StatementSource.FromAuthor(Disp(LogarithmicFormula())),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("Fix a natural number k at least three and use the weighted cascade core with geometric scale ratio 1024. Let "), Math(weightSum),
                            Text(" be the sum of its class weights and "), Math(Equal(scaleBound,
                                Multiply(Multiply(D(1, 6), Pow(k, D(2))), Apply(F.Id("U"), k, Subtract(k, D(1)))))),
                            Text(" with U the cascade level weight. The padding bound is "),
                            Math(Equal(paddingThreshold, Multiply(Multiply(D(1, 0), Pow(D(3, 2), k)), Pow(scaleBound, D(1, 4))))),
                            Text(" and the sum of the core weight and this padding bound is at most "),
                            Math(Pow(D(2), Multiply(D(6, 4, 0), k))), Text(".")),
                        Paragraph(Text("For every n at or above that threshold, add a clone class of weight "),
                            Math(Equal(padding, Subtract(n, weightSum))),
                            Text(". Its non-edge column is zero and its non-edge row is supported only at the hub. Replacing each class by a bidirected clique of its assigned size gives exactly n vertices. The missing arc from the hub to core vertex 2 survives the replacement.")),
                        Paragraph(Text("The cascade characteristic polynomial and forced-coordinate equation bound the scalar correction in the rank-one determinant formula for the padding compression. Its modulus is strictly less than one on the shifted half-plane "),
                            Math(Seq(Re, Sp, F.Id("t"), Sp, Leq, Sp, new Formula.Negate(Fraction(D(1), k)))),
                            Text(". This gives positive stability of the compression and then of the quotient for sufficiently small positive epsilon. The strictly positive limiting solve yields a positive quotient solution throughout a small positive interval. The clique blow-up lifts that solution and acts by epsilon on vectors with sum zero in every class.")),
                        Paragraph(Text("Along "), Math(Equal(DeltaLower, Fraction(Multiply(q, Varepsilon), Subtract(D(1), Varepsilon)))),
                            Text(" with "), Math(Equal(q, Subtract(k, D(1)))),
                            Text(", the parameters are legal for epsilon in the common small positive interval. The nondegeneracy determinants exclude only finitely many epsilon in that interval, so the ratio stays exact.")),
                        Paragraph(Text("Take "), Math(Equal(k, floorLog)), Text(" for every "),
                            Math(Seq(n, Sp, Geq, Sp, sizeThreshold)), Text(". Then k is at least three, the size condition holds, and the choice "),
                            Math(Equal(q, Subtract(k, D(1)))), Text(" satisfies "),
                            Math(Seq(q, Sp, Geq, Sp, Multiply(coefficient, Apply(Log, n)))),
                            Text(", with the natural logarithm. Each constructed ratio belongs to the set defining Liu's supremum "),
                            Math(Apply(Pow(q, Star), n)),
                            Text(". This proves the logarithmic lower bound asked for in Section 5 of arXiv:2612.00072v2."))),
                    DescribeRole.Theorem,
                    openProblemResolutionClaim: new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("liu-2026-ctln-logarithmic-lower-bound"),
                        ResolutionKind.Proved)))));
    }

    private static Formula WitnessFormula()
    {
        var n = F.Id("n");
        var q = F.Id("q");
        var matrix = F.Id("N");
        var i = F.Id("i");
        var j = F.Id("j");
        var x = F.Id("x");
        var indices = Seq(OpenBracket, n, CloseBracket);
        var entry = Sub(matrix, Seq(i, j));
        var a = CtlnMatrix(matrix);
        var ones = Seq(Mathbf, Grp(D(1)));

        return new Formula.Aligned([
            Seq(Bind(Forall, n, Naturals), Bind(Forall, q, Reals), Amp, HasWitness(n, q), Sp, Iff, Sp, D(1), Sp, Lt, Sp, q, Sp, Land),
            Seq(Amp, Bind(Exists, matrix, Pow(Reals, Seq(n, Sp, Times, Sp, n))),
                Open, Bind(Forall, Seq(i, Comma, Sp, j), indices), entry, Sp, InMacro, Sp,
                OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Sp, Land),
            Seq(Amp, Open, Bind(Forall, i, indices), Equal(Sub(matrix, Seq(i, i)), D(0)), Close, Sp, Land,
                Sp, Open, Bind(Exists, Seq(i, Comma, Sp, j), indices), NotEqual(i, j), Sp, Land, Sp,
                Equal(entry, D(1)), Close, Sp, Land),
            Seq(Amp, Bind(Exists, Seq(Varepsilon, Comma, Sp, DeltaLower), Reals),
                D(0), Sp, Lt, Sp, Varepsilon, Sp, Lt, Sp, D(1), Sp, Land, Sp, D(0), Sp, Lt, Sp, DeltaLower, Sp, Land, Sp,
                Varepsilon, Sp, Lt, Sp, Fraction(DeltaLower, Add(D(1), DeltaLower)), Sp, Land, Sp,
                Equal(Fraction(Multiply(DeltaLower, Subtract(D(1), Varepsilon)), Varepsilon), q), Sp, Land),
            Seq(Amp, Open, Bind(Exists, x, Pow(Reals, n)),
                Open, Bind(Forall, i, indices), D(0), Sp, Lt, Sp, Sub(x, i), Close, Sp, Land, Sp,
                Equal(Multiply(a, x), ones), Close, Sp, Land),
            Seq(Amp, Apply(Named("PositiveStable"), a), Sp, Land, Sp, Apply(Named("Nondegenerate"), a))
        ]);
    }

    private static Formula LogarithmicFormula()
    {
        var a = F.Id("a");
        var n0 = Sub(F.Id("n"), D(0));
        var n = F.Id("n");
        var q = F.Id("q");
        return Seq(Bind(Exists, a, Reals), D(0), Sp, Lt, Sp, a, Sp, Land, Sp,
            Bind(Exists, n0, Naturals), Bind(Forall, n, Naturals), n, Sp, Geq, Sp, n0,
            Sp, Longrightarrow, Sp, Bind(Exists, q, Reals),
            Multiply(a, Apply(Log, n)), Sp, Leq, Sp, q, Sp, Land, Sp, HasWitness(n, q));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula HasWitness(Formula n, Formula q) => Apply(Named("HasWitness"), n, q);
    private static Formula CtlnMatrix(Formula nonedge) => Apply(F.Id("A"), nonedge, Varepsilon, DeltaLower);
    private static Formula Apply(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Fraction(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Bind(Formula quantifier, Formula variable, Formula type) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp);
}

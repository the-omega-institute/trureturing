using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.SeriesInequalities;

internal sealed class OccilBernsteinDegreeElevationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AnalyticClosure/occil2026bernreq");

    private static readonly Formula n = F.Id("n"), d = F.Id("d"), k = F.Id("k"),
        i = F.Id("i"), j = F.Id("j"), a = F.Id("a"), f = F.Id("f");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Degree = Seq(n, Plus, d);
    private static readonly Formula One = D(1);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hypergeometric degree elevation and exact falling-factorial moments for Bernstein coefficients.",
        H("Bernstein degree elevation"),
        Blocks(
            Entry("elevate", "Hypergeometric coefficient average", Definition(),
                "The sum runs over nonnegative integer pairs with i+j=k. The binomial coefficients vanish "
                + "outside i≤n and j≤d. For k≤n+d the denominator is positive.", DescribeRole.Definition),
            Entry("degree_elevation", "Exact elevated coefficients", Elevation(),
                "Write B(n,f) for the degree-n Bernstein polynomial and realization for the normalized "
                + "Bernstein expansion of the given degree. Multiplying by the degree-d partition of unity "
                + "makes each pair of basis factors contribute to index i+j. Collecting those terms gives "
                + "the coefficient average."),
            Entry("factorial_moments", "Mass and factorial moments", Moments(),
                "Vandermonde's identity gives the mass. In the moment with weight indexed by r, "
                + "multiply the summand by choose(i,r), use choose(n,i) choose(i,r) = "
                + "choose(n,r) choose(n−r,i−r), and shift the first index by r. "
                + "The first and second falling-factorial moments here correspond to r=1 and r=2. "
                + "Taking d=n gives the moments for a doubling."))));

    private static DocumentBlock Entry(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("occil-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula Mapping(Formula variable, Formula value) =>
        Seq(variable, Sp, Mapsto, Sp, value);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Round(Formula value) => Seq(Open, value, Close);

    private static Formula Falling(Formula x) => Seq(x, Round(Seq(x, Minus, One)));

    private static Formula Average(Formula data) => Call("elevate", n, d, data, k);

    private static Formula Definition() => Seq(
        Forall, Sp, n, Comma, d, Comma, k, InMacro, Sp, Nat, Comma,
        a, Colon, Nat, To, Real, Comma, Average(a), Eq,
        Fraction(Seq(Sum, Underscore, Grp(i, Plus, j, Eq, k), Sp,
            Call("choose", n, i), Call("choose", d, j), Call("a", i)), Call("choose", Degree, k)));

    private static Formula Elevation() => Seq(
        Forall, Sp, n, Comma, d, InMacro, Sp, Nat, Comma, f, Colon, Real, To, Real, Comma,
        Call("B", n, f), Eq, Call("realization", Degree,
            Mapping(k, Average(Mapping(i, Call("f", Fraction(i, n)))))));

    private static Formula Moments() => Seq(
        Forall, Sp, n, Comma, d, Comma, k, InMacro, Sp, Nat, Comma,
        k, Le, Sp, Degree, Sp, Land, Sp, D(2), Le, Sp, Degree, Sp, Implies, Sp, Nl,
        Average(Mapping(i, One)), Eq, One, Sp, Land, Sp,
        Average(Mapping(i, i)), Eq, Fraction(Seq(n, k), Degree), Sp, Land, Sp, Nl,
        Average(Mapping(i, Falling(i))), Eq, Fraction(Seq(Falling(n), Falling(k)),
            Seq(Round(Degree), Round(Seq(Degree, Minus, One)))));
}

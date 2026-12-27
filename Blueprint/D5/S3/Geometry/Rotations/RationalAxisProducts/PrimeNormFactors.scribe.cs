using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class PrimeNormFactorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.";
    private static readonly LibraryNoteRef IntegralVectors =
        LibraryNoteRef.Create("D5/L/Algebra/goswick2012sums");
    private static readonly LibraryNoteRef LipschitzIntegers =
        LibraryNoteRef.Create("D5/L/LieTheory/machiavelorocadas2026lipschitz");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prime divides the norm of an integer quaternion exactly when the quaternion has a right factor "
        + "of that norm with integer coordinates.",
        H("Right factors of prime norm"),
        Blocks(
            Paragraph(
                Text("A quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(", where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its norm "),
                M(
                    Op("N"), Open, F.Id("q"), Close, Eq, F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret,
                    Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"), Caret, Grp(D(2))),
                Text(" is multiplicative. The set "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(" consists of the quaternions with rational coordinates and "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close),
                Text(" of those with integer coordinates.")),
            Paragraph(
                Text("For ordinary integers a prime factor of the norm of a Gaussian integer need not be the "
                    + "norm of a factor. The norm of "),
                M(D(3)),
                Text(" is "),
                M(D(9)),
                Text(", but no Gaussian integer has norm "),
                M(D(3)),
                Text(". Quaternions have enough elements to avoid this. By the theorem of Lagrange every "
                    + "natural number is a sum of four squares, so every prime is the norm of an integer "
                    + "quaternion.")),
            Theorem("prime_dvd_normSq_iff", "Prime factors of the norm are norms of right factors", PrimeDvdNormSqIffFormula(), AssessedProvenance.FromRepo(LipschitzIntegers, IntegralVectors),
                Paragraph(
                    Text("For an odd prime that does not divide "),
                    M(F.Id("z")),
                    Text(" this is a theorem of Pall, On the arithmetic of quaternions, Theorem 1. The "
                        + "statement here includes the prime "),
                    M(D(2)),
                    Text(" and the primes that divide "),
                    M(F.Id("z")),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("z"), Eq, D(1), Plus, D(2), F.Id("i"), Plus, D(2), F.Id("j"), Plus, D(2), F.Id("k")),
                    Text(" and "),
                    M(F.Id("l"), Eq, D(1, 3)),
                    Text(" one can take "),
                    M(F.Id("w"), Eq, F.Id("z")),
                    Text(" and "),
                    M(F.Id("y"), Eq, D(1)),
                    Text(". For "),
                    M(F.Id("z"), Eq, D(3)),
                    Text(" and "),
                    M(F.Id("l"), Eq, D(3)),
                    Text(" the factorisation "),
                    M(
                        D(3), Eq, Open, D(1), Minus, F.Id("i"), Minus, F.Id("j"), Close, Open, D(1), Plus, F.Id("i"),
                        Plus, F.Id("j"), Close),
                    Text(" has the right factor "),
                    M(D(1), Plus, F.Id("i"), Plus, F.Id("j")),
                    Text(" of norm "),
                    M(D(3)),
                    Text(".")),
                Paragraph(
                    Text("Both factors have integer coordinates. In the larger ring of quaternions whose "
                        + "coordinates are all integers or all halves of odd integers the statement is a "
                        + "classical consequence of division with remainder. It is Lemma 2.5 of Goswick, "
                        + "Kiss, Moussong and Simányi, Sums of squares and orthogonal integral vectors, for a "
                        + "prime that does not divide "),
                    M(F.Id("z")),
                    Text(".")),
                Paragraph(
                    Text("Modulo "),
                    M(F.Id("l")),
                    Text(" the quaternion "),
                    M(F.Id("z")),
                    Text(" acts as a singular matrix. Counting the integer quaternions with small "
                        + "coordinates gives two different ones with the same product with "),
                    M(F.Id("z")),
                    Text(" modulo "),
                    M(F.Id("l")),
                    Text(". Their difference "),
                    M(F.Id("x")),
                    Text(" satisfies "),
                    M(F.Id("zx"), Eq, F.Id("ly")),
                    Text(" with an integer quaternion "),
                    M(F.Id("y")),
                    Text(", and its norm is "),
                    M(F.Id("l")),
                    Text(", "),
                    M(D(2), F.Id("l")),
                    Text(" or "),
                    M(D(3), F.Id("l")),
                    Text(". Factors of norm "),
                    M(D(2)),
                    Text(" and "),
                    M(D(3)),
                    Text(" are then split off by congruences, and a quaternion of norm "),
                    M(F.Id("l")),
                    Text(" remains."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "prime-norm-factors-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula PrimeDvdNormSqIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("z"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close, Close, Comma, SemiSpace, Op("prime"), Open,
            F.Id("l"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, F.Id("l"), Sp, Mid, Sp, Op("N"), Open, F.Id("z"), Close, Sp, Leftrightarrow, Sp, Open,
            Exists, Sp, Open, F.Id("y"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Z")), Close, Close, Comma, SemiSpace, Op("N"), Open, F.Id("w"), Close, Eq, F.Id("l"), Sp, Land,
            Sp, F.Id("z"), Eq, F.Id("yw"), Close, Close));
}

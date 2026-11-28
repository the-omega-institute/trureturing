using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlphaGeometry;

internal sealed class FourthRootSpectralMonotonicityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.";
    private const string Source = "D5/L/Geometry/gibiliscoisola2005scalarcurvature";

    private static DocumentBlock Node(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem, Formula? formula = null) => Describe.Lean(
        DescribeId.Create("fourth-root-spectral-monotonicity-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title),
        formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
        AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
        Blocks(Paragraph(Text(text))), role);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Parens(Formula formula) => Seq(Open, formula, Close);

    private static Formula ChainStatement()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var q = F.Id("q");
        var k = F.Id("k");
        var fin = Seq(Op("Fin"), Sp, n);
        var initial = Seq(Op("spectralRatio"), Sp, p);
        var final = Seq(Op("spectralRatio"), Sp, q);
        var positive = Parens(Seq(Forall, Sp, k, Sp, Colon, Sp, fin, Comma, Sp,
            D(0), Sp, Lt, Sp, p, Sp, k));
        var chain = Parens(Seq(Op("ReflTransGen"), Sp, Op("IsTTransform"), Sp, p, Sp, q));
        var permutation = Seq(Exists, Sp, Pi, Sp, Colon, Sp, Op("Perm"), Sp, Parens(fin),
            Comma, Sp, q, Sp, F.Eq, Sp, p, Sp, Circ, Sp, Pi);
        return Seq(Forall, Sp, Parens(Seq(n, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")))), Sp,
            Parens(Seq(p, Sp, q, Sp, Colon, Sp, fin, Sp, To, Sp, Mathbb, Grp(F.Id("R")))),
            Comma, Sp, positive, Sp, To, Sp, chain, Sp, To, Sp, initial, Sp, Leq, Sp, final,
            Sp, Land, Sp, Parens(Seq(initial, Sp, F.Eq, Sp, final, Sp, Iff, Sp, permutation)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth-root spectral comparison under pair mixing and positive T-transform chains.",
        H("Fourth-root spectral monotonicity"), Blocks(
            Node("pairRatio_strictMonoOn", "Increase through pair equalization",
                "Fix any finite vector of nonnegative remaining roots and let a > b > 0. Along (a-t,b+t) the ratio is strictly increasing on the closed interval from zero through (a-b)/2. In its interior the root difference and the sixth moment are positive. The polynomial factor is positive by the qubit factorization with no remaining coordinates and by the pure powers and sum of squares bound otherwise."),
            Node("pairRatio_strict_mix", "Interior pair mixing",
                "For the same fixed roots and a > b > 0, replace the masses by ((1-w)a+wb,(1-w)b+wa) with 0 < w < 1. The ratio strictly increases. Up to weight one half this is an equalizing transfer. Beyond one half it interchanges the entries of the pair at weight 1-w."),
            Node("spectralRatio", "Full spectral ratio",
                "For a vector of n masses, let s_j be the sum of the jth powers of their fourth roots. With T = 2 n s_2 + s_1^2 and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2, the ratio is ((T^2 - Q) s_6 - 6 T s_8 + 18 s_10) / (16 s_6^2).",
                DescribeRole.Definition),
            Node("spectralRatio_strict_mix", "Interior mixing of two spectrum entries",
                "All vector entries are positive. Select two distinct values and mix them by averaging the vector with its transposition at weight 0 < w < 1. Splitting both selected indices off the moment sum identifies the full expression with the pair ratio and leaves the other fourth roots fixed. The full ratio strictly increases."),
            Node("spectralRatio_chain", "Comparison and equality along a positive chain",
                "ReflTransGen is finite reachability, including the empty chain. Each T-transform is a convex combination of its input and a transposition of it, so positivity propagates from p. Perm denotes permutations of the index set.",
                formula: ChainStatement())),
        []));
}

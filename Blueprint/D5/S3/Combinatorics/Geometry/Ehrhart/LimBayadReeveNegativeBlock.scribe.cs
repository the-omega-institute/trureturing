using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class LimBayadReeveNegativeBlockDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.";
    private static readonly LibraryNoteRef LimBayad =
        LibraryNoteRef.Create("D5/L/Convexity/limbayad2026reeve");
    private static readonly LibraryNoteRef LiuTaoXin =
        LibraryNoteRef.Create("D5/L/Convexity/liutaoxin2025signpattern");
    private static readonly LibraryNoteRef StirlingMode =
        LibraryNoteRef.Create("D5/L/Asymptotics/kabluchkomarynychsulzbach2016stirlingmode");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The negative coefficients of the Reeve slope grow in number as half the logarithm of the dimension.",
        H("The negative block of the Reeve slope polynomial"),
        Blocks(
            Node("author-slope", "Lim and Bayad's slope polynomial", "slope",
                "Equation (1.5) defines the common slope of the height dependence of the Ehrhart polynomial. "
                    + "For dimension d at least three, divide the difference of the polynomial binomial "
                    + "coefficients with upper arguments X+d−1 and X+1 and lower index d+1 by d−2. "
                    + "Each binomial uses the falling factorial divided by (d+1)!. The upper shifts "
                    + "and divisor are real, and the Lean definition uses total division.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(LimBayad), AuthorSlope()),
            Node("slope-coefficients", "Parity and the exact positive-degree coefficients", "slope_coeff_succ",
                "Write d=n+2. After extracting the factor X³−X, the two products differ by reflection "
                    + "with factor (−1)ⁿ. In a positive degree s of parity d, the coefficient is a positive "
                    + "multiple of e(s−3)−e(s−1) for d at least three. Here e(j) is the coefficient of "
                    + "degree j in the product of 1+X/i for i from 2 to d−1, with zero extension. "
                    + "For d=n+2 the scale is the product of i from 2 through n+1, divided by n(n+3)!. "
                    + "The lowerCoeff term is e(n,k−2) for k at least two and zero otherwise. "
                    + "The constant coefficient and the coefficients of the opposite parity vanish.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(LimBayad), SlopeCoefficients()),
            Node("negative-support", "The count covers the full polynomial support", "negativeCount_eq_all_negative",
                "Filter the support of the exact slope polynomial by strict negativity. The resulting "
                    + "cardinality equals the count over degrees from zero through d because all higher "
                    + "coefficients vanish.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(LimBayad), NegativeSupport()),
            Node("subset-extension", "Weighted extension identity", "weighted_extension",
                "The coefficient e(n,r) is the sum of products of weights over r-element subsets of the "
                    + "first n reciprocal weights. The average is the mean total selected weight with "
                    + "respect to these products. Each extension adds one available reciprocal weight, "
                    + "and each larger subset is obtained in r+1 ways. The identity includes the "
                    + "endpoint r=n.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(), WeightedExtension()),
            Node("harmonic-error", "Uniform harmonic error", "count_harmonic_bound",
                "Let L be the sum of reciprocals from 2 through d−1. The extension identity gives "
                    + "negative signs at positive allowed degrees at most L−1 and positive signs at "
                    + "allowed degrees from L+2 through d. Counting the two parity progressions "
                    + "bounds the distance from L/2 by 3/2 in every dimension d at least three.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(LimBayad),
                HarmonicBound()),
            Node("logarithmic-error", "Uniform logarithmic error", "count_log_bound",
                "Comparing the harmonic sum with the logarithm gives error at most two for every d at least three.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(LimBayad),
                LogBound()),
            Node("half-logarithmic-growth", "Half-logarithmic growth", "count_half_log_growth",
                "Lim and Bayad ask for the growth of the negative block in Section 5. The uniform "
                    + "logarithmic error gives the stated asymptotic. An earlier route follows from "
                    + "Liu, Tao and Xin's Lemma 3.4 with r=d−2. The parity-d projection of their "
                    + "polynomial is (d−2)(d+1)!/2 times the slope. In positive degree s their "
                    + "coefficient is the difference of the unsigned first-kind Stirling entries at "
                    + "s−1 and s in row d. The negative degrees are those of parity d through the "
                    + "unique mode m, giving the floor of (m plus the parity bit of d) divided by two. "
                    + "Erdős proved uniqueness of the mode. Hammersley's mode formula and the estimates in "
                    + "Kabluchko, Marynych and "
                    + "Sulzbach, Section 1.3, already imply the growth rate by this projection. "
                    + "The weighted extension argument above provides a direct proof of the uniform "
                    + "error bounds for the slope.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(LimBayad, LiuTaoXin, StirlingMode),
                Growth(), new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lim-bayad-reeve-negative-block-growth"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, AssessedProvenance provenance, Formula statement,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(statement),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (int index = 0; index < arguments.Length; index++)
        {
            if (index > 0)
                items.AddRange([Comma, Sp]);
            items.Add(arguments[index]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula NatBinder(Formula variable) =>
        Seq(Open, variable, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close);

    private static Formula AuthorSlope()
    {
        Formula d = F.Id("d");
        Formula lower = Seq(d, Sp, Plus, Sp, D(1));
        Formula first = Call("shiftedChoose", Seq(d, Sp, Minus, Sp, D(1)), lower);
        Formula second = Call("shiftedChoose", D(1), lower);
        return Disp(Seq(Forall, Sp, NatBinder(d), Comma, Sp, Call("slope", d), Sp, Eq, Sp,
            Over(Seq(first, Sp, Minus, Sp, second), Seq(d, Sp, Minus, Sp, D(2)))));
    }

    private static Formula SlopeCoefficients()
    {
        Formula n = F.Id("n"), k = F.Id("k");
        Formula successor = Seq(k, Sp, Plus, Sp, D(1));
        Formula coefficient = Call("coeff", Call("slope", Seq(n, Sp, Plus, Sp, D(2))), successor);
        Formula sameParity = Seq(Call("mod", successor, D(2)), Sp, Eq, Sp, Call("mod", n, D(2)));
        Formula differentParity = Seq(Call("mod", successor, D(2)), Sp, Neq, Sp, Call("mod", n, D(2)));
        Formula allowed = Seq(coefficient, Sp, Eq, Sp, D(2), Sp, Call("scale", n), Sp, Open,
            Call("lowerCoeff", n, k), Sp, Minus, Sp, Call("e", n, k), Close);
        return Disp(Seq(Forall, Sp, NatBinder(n), Sp, NatBinder(k), Comma, Sp,
            Open, sameParity, Sp, Implies, Sp, allowed, Close, Sp, Land, Sp,
            Open, differentParity, Sp, Implies, Sp, coefficient, Sp, Eq, Sp, D(0), Close));
    }

    private static Formula NegativeSupport()
    {
        Formula d = F.Id("d"), s = F.Id("s");
        Formula slope = Call("slope", d);
        Formula negative = Seq(Lambda, Sp, s, Sp, Mapsto, Sp, Call("coeff", slope, s), Sp, Lt, Sp, D(0));
        return Disp(Seq(Forall, Sp, NatBinder(d), Comma, Sp, D(3), Sp, Leq, Sp, d, Sp, Implies, Sp,
            Call("negativeCount", d), Sp, Eq, Sp, Call("card", Call("filter", Call("support", slope), negative))));
    }

    private static Formula WeightedExtension()
    {
        Formula n = F.Id("n"), r = F.Id("r");
        Formula successor = Seq(r, Sp, Plus, Sp, D(1));
        return Disp(Seq(Forall, Sp, NatBinder(n), Sp, NatBinder(r), Comma, Sp, r, Sp, Leq, Sp, n, Sp, Implies, Sp,
            Open, successor, Close, Sp, Call("e", n, successor), Sp, Eq, Sp,
            Open, Call("L", n), Sp, Minus, Sp, Call("average", n, r), Close, Sp, Call("e", n, r)));
    }

    private static Formula Over(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula UniformBound(Formula center, Formula error)
    {
        Formula d = F.Id("d");
        return Disp(Seq(Forall, Sp, NatBinder(d), Comma, Sp,
            D(3), Sp, Leq, Sp, d, Sp, Implies, Sp,
            Lvert, Sp, Call("negativeCount", d), Sp, Minus, Sp, center, Sp, Rvert, Sp, Leq, Sp, error));
    }

    private static Formula HarmonicBound() => UniformBound(
        Over(Seq(Call("harmonic", Seq(F.Id("d"), Sp, Minus, Sp, D(1))), Sp, Minus, Sp, D(1)), D(2)),
        Over(D(3), D(2)));

    private static Formula LogCenter() => Over(Seq(Log, Sp, Open, F.Id("d"), Close), D(2));

    private static Formula LogBound() => UniformBound(LogCenter(), D(2));

    private static Formula Growth() => Disp(Seq(Call("negativeCount", F.Id("d")), Sp, Minus, Sp, LogCenter(),
        Sp, Eq, Sp, F.Id("O"), Open, D(1), Close, Comma, Sp, F.Id("d"), Sp, To, Sp, Infty));
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class SmallGaussianIntegersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Modulo a prime for which the residue of -1 is a square, every nonzero residue is a quotient of a "
        + "Gaussian integer by its conjugate, where the norm of the integer has only smaller prime factors.",
        H("Residues as quotients of small Gaussian integers"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("p")),
                Text(" be a prime number for which "),
                M(Minus, D(1)),
                Text(" has a square root "),
                M(F.Id("s")),
                Text(" among the residues modulo "),
                M(F.Id("p")),
                Text(". These are the prime "),
                M(D(2)),
                Text(" and the primes that leave remainder "),
                M(D(1)),
                Text(" on division by "),
                M(D(4)),
                Text(". A Gaussian integer "),
                M(F.Id("A"), Plus, F.Id("Bi")),
                Text(" is sent to the residue "),
                M(F.Id("A"), Plus, F.Id("Bs")),
                Text(" and its conjugate "),
                M(F.Id("A"), Minus, F.Id("Bi")),
                Text(" to "),
                M(F.Id("A"), Minus, F.Id("Bs")),
                Text(". The product of the two residues is "),
                M(F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2))),
                Text(" modulo "),
                M(F.Id("p")),
                Text(".")),
            Paragraph(
                Text("Every nonzero residue "),
                M(F.Id("t")),
                Text(" is a quotient "),
                M(Open, F.Id("A"), Plus, F.Id("Bs"), Close, Slash, Open, F.Id("A"), Minus, F.Id("Bs"), Close),
                Text(" for some integers "),
                M(F.Id("A")),
                Text(" and "),
                M(F.Id("B")),
                Text(", because the two factors can be prescribed separately. It is less clear how small "),
                M(F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2))),
                Text(" can be made. The theorem says that all prime factors of "),
                M(F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2))),
                Text(" can be kept below "),
                M(F.Id("p")),
                Text(", so a problem at the prime "),
                M(F.Id("p")),
                Text(" is passed on to smaller primes.")),
            Theorem("exists_small_gaussian_quotient", "Quotients of small Gaussian integers", ExistsSmallGaussianQuotientFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The quotient is formed in the field "),
                    M(Mathbb, Grp(F.Id("Z")), Slash, F.Id("p"), Mathbb, Grp(F.Id("Z"))),
                    Text(". For "),
                    M(F.Id("p"), Eq, D(5)),
                    Text(" and "),
                    M(F.Id("s"), Eq, D(2)),
                    Text(" the pair "),
                    M(F.Id("A"), Eq, D(1)),
                    Text(", "),
                    M(F.Id("B"), Eq, D(1)),
                    Text(" gives "),
                    M(D(3), Slash, Open, Minus, D(1), Close, Eq, D(2)),
                    Text(" and has "),
                    M(F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2)), Eq, D(2)),
                    Text(". The powers of this quotient are the four nonzero residues modulo "),
                    M(D(5)),
                    Text(", and they are represented by the powers of "),
                    M(D(1), Plus, F.Id("i")),
                    Text(" up to common factors.")),
                Paragraph(
                    Text("The quotients obtained from integers with the stated property form a subgroup "),
                    M(F.Id("D")),
                    Text(" of the nonzero residues. Suppose that "),
                    M(F.Id("t")),
                    Text(" is not in "),
                    M(F.Id("D")),
                    Text(". The pairs "),
                    M(Open, F.Id("A"), Comma, Sp, F.Id("B"), Close),
                    Text(" with "),
                    M(F.Id("A"), Plus, F.Id("Bs"), Eq, F.Id("t"), Open, F.Id("A"), Minus, F.Id("Bs"), Close),
                    Text(" form a planar lattice of area "),
                    M(F.Id("p")),
                    Text(". Its shortest nonzero vector satisfies "),
                    M(
                        F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2)), Sp, Leq, Sp, D(2), F.Id("p"),
                        Slash, Sqrt, Grp(D(3))),
                    Text(". Since "),
                    M(F.Id("t")),
                    Text(" is not in "),
                    M(F.Id("D")),
                    Text(", the norm of this vector must be a prime larger than "),
                    M(F.Id("p")),
                    Text(" and smaller than "),
                    M(D(7), F.Id("p"), Slash, D(6)),
                    Text(".")),
                Paragraph(
                    Text("At least half of the nonzero residues would then need such a prime, and each prime "
                        + "serves only a bounded number of residues. The interval contains too few integers "
                        + "that can be prime. Hence "),
                    M(F.Id("D")),
                    Text(" is the whole group. The primes "),
                    M(D(5)),
                    Text(" and "),
                    M(D(1, 3)),
                    Text(" are treated by hand, and for "),
                    M(F.Id("p"), Eq, D(2)),
                    Text(" the only nonzero residue is "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("The last condition excludes prime factors that leave remainder "),
                    M(D(3)),
                    Text(". It holds because the vector is not a multiple of a smaller one, and a sum of two "
                        + "coprime squares has no such factor."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "small-gaussian-integers-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula ExistsSmallGaussianQuotientFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Comma, Sp,
            F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("p"), Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("s"), Caret, Grp(D(2)), Eq, Minus, D(1),
            Sp, Land, Sp, F.Id("t"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("A"), Minus, F.Id("Bs"), Sp, Neq, Sp, D(0), Sp, Land, Sp, Frac, Grp(F.Id("A"),
            Plus, F.Id("Bs")), Grp(F.Id("A"), Minus, F.Id("Bs")), Eq, F.Id("t")),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")),
            Close, Comma, SemiSpace, Op("prime"), Open, F.Id("l"), Close, Sp, Land, Sp, F.Id("l"), Sp, Mid, Sp,
            F.Id("A"), Caret, Grp(D(2)), Plus, F.Id("B"), Caret, Grp(D(2)), Sp, Rightarrow, Sp, F.Id("l"), Lt,
            F.Id("p"), Sp, Land, Sp, F.Id("l"), Sp, Op("mod"), Sp, D(4), Sp, Neq, Sp, D(3), Close));
}

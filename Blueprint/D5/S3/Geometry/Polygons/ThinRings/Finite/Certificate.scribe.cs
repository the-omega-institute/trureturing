using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class CertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact finite shell certificate.",
        H("The exact finite shell certificate"),
        Blocks(
            Paragraph(Text("For radii n=1,2,3,4,5,6, the normalized axis widths W(n) are 3,12,33,66,129,192. In the "
                + "corresponding integer halfplane systems the supports in the negative coordinate directions are zero, "
                + "and the supports in the positive coordinate directions equal W(n).")),
            Describe.Lean(DescribeId.Create("certificate-six-bases-for-lattice-hull"),
                DeclarationHandle.Create(Module + "six_bases_for_lattice_hull"),
                H("The certified count transports through exact lattice membership"),
                StatementSource.FromAuthor(Disp(Transport)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any lattice membership predicate K agreeing pointwise with the selected halfplanes, the theorem "
                      + "returns an exact duplicate-free list of the radius-n neighbors in the erosion shell of K. Its length "
                      + "is at least Q(n)=2n²+2n+1. K has no convexity premise. The shell uses erosion by the radius-(n+1) "
                      + "box."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

    private static Formula N => Id("n");
    private static Formula Natural => Seq(Mathbb, Grp(Id("N")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [..arguments]);
    private static Formula Member(Formula value, Formula set) => Binary(value, InMacro, set);
    private static Formula ImpliesFrom(Formula premise, Formula body) => Binary(premise, Implies, body);
    private static Formula Binary(Formula left, Formula op, Formula right) =>
        Seq(Open, left, Sp, op, Sp, right, Close);

    private static Formula P => Id("p");
    private static Formula Q => Id("q");
    private static Formula K => Id("K");
    private static Formula NeighborList => Id("L");
    private static Formula Lattice => Binary(new Formula.Integers(), Times, new Formula.Integers());
    private static Formula PositiveRadius => Binary(D(1), Leq, N);
    private static Formula Transport => All("n", Natural,
        ImpliesFrom(PositiveRadius, ImpliesFrom(Binary(N, Leq, D(6)),
            All("K", Binary(Lattice, Rightarrow, Id("Prop")),
                ImpliesFrom(HullBridge, All("p", Lattice, ImpliesFrom(Shell(P), Certificate)))))));
    private static Formula HullBridge => Seq(Open, All("q", Lattice,
        Binary(Apply("K", Q), Iff, Apply("Poly", Apply("facets", N, Apply("W", N)), Q))), Close);
    private static Formula Shell(Formula point) => Apply("LatticeShell", K, N, point);
    private static Formula Certificate => Some("L", Apply("List", Lattice),
        Binary(Apply("Nodup", NeighborList), Land,
            Binary(Binary(Apply("Q", N), Leq, Apply("length", NeighborList)), Land,
                All("q", Lattice, Binary(Member(Q, NeighborList), Iff,
                    Binary(Apply("InBox", N, P, Q), Land, Shell(Q)))))));

    private static DocumentBlock Proof(string name, string leanName, StatementSource statement) => Describe.Lean(
        DescribeId.Create("proof-" + name.Replace("_", "-").ToLowerInvariant()),
        DeclarationHandle.Create(Module + name),
        H(name),
        statement,
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text("Lean declaration `" + leanName + "`."))),
        DescribeRole.Theorem);
    private static Formula NaturalNumbers => Seq(Mathbb, Grp(Id("N")));
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("six_bases", "MehrdadSixBases.six_bases", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Num(1),
                Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Id("n"), Thin, Leq, Thin, Num(6), Thin,
                Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Id("n"), Thin, Open,
                Name("MehrdadSixBases"), Dot, Name("width"), Thin, Id("n"), Close)))),
        Proof("axis_support_six", "MehrdadSixBases.axis_support_six", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Id("n"), Thin, Leq, Thin, Num(6), Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Open, Minus, Num(1), Comma, Thin, Num(0),
                    Close, Thin, Eq, Thin, Num(0), Thin, Land),
                Seq(Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Open, Num(0), Comma, Thin, Minus, Num(1),
                    Close, Thin, Eq, Thin, Num(0), Thin, Land),
                Seq(Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Open, Num(1), Comma, Thin, Num(0), Close,
                    Thin, Eq, Thin, Cast, Open, Name("MehrdadSixBases"), Dot, Name("width"), Thin, Id("n"),
                    Close, Thin, Land),
                Seq(Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Open, Num(0), Comma, Thin, Num(1), Close,
                    Thin, Eq, Thin, Cast, Open, Name("MehrdadSixBases"), Dot, Name("width"), Thin, Id("n"),
                    Close)]))))
    ];
}

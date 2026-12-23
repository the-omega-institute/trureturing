using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class SmallRadiiDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/SmallRadii.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transfer from exact halfplanes at small radii.",
        H("Transfer from exact halfplanes at small radii"),
        Blocks(
            Paragraph(Text("For 1≤n≤6, an embedded lattice point belongs to the normalized zonotope exactly when it satisfies "
                + "the finite certificate’s halfplanes. The construction matches the primitive generators, translation "
                + "and integer support in every selected direction. The active left edge on each row and its reflected "
                + "support bound the point from both sides. Convexity then gives the reverse membership implication.")),
            Describe.Lean(DescribeId.Create("smallradii-small-radius-lower"),
                DeclarationHandle.Create(Module + "small_radius_lower"),
                H("Closed ring-neighborhood lower bound for radii one through six"),
                StatementSource.FromAuthor(Disp(All("n", Natural,
                    ImpliesFrom(PositiveRadius, ImpliesFrom(Binary(N, Leq, D(6)),
                        All("p", Lattice, ImpliesFrom(Member(P, Ring(N)), LowerAt(P)))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lattice hull equivalence identifies both square windows and erosion shells. The finite "
                      + "certificate supplies a duplicate-free neighbor list whose membership agrees exactly with the "
                      + "original filtered finset. Its length equals the original closed count. Here R(n) denotes the "
                      + "original ring, N(n,p) its closed count and Q(n)=2n²+2n+1."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

    private static Formula N => Id("n");
    private static Formula Natural => Seq(Mathbb, Grp(Id("N")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [..arguments]);
    private static Formula Member(Formula value, Formula set) => Binary(value, InMacro, set);
    private static Formula ImpliesFrom(Formula premise, Formula body) => Binary(premise, Implies, body);
    private static Formula Binary(Formula left, Formula op, Formula right) =>
        Seq(Open, left, Sp, op, Sp, right, Close);

    private static Formula P => Id("p");
    private static Formula Lattice => Binary(new Formula.Integers(), Times, new Formula.Integers());
    private static Formula PositiveRadius => Binary(D(1), Leq, N);
    private static Formula Ring(Formula n) => Apply("R", n);
    private static Formula Threshold =>
        Seq(D(2), new Formula.Power(N, D(2)), Plus, D(2), N, Plus, D(1));
    private static Formula LowerAt(Formula p) => Binary(Threshold, Leq, Apply("N", N, p));

    private static DocumentBlock Proof(string name, string leanName, StatementSource statement) => Describe.Lean(
        DescribeId.Create("proof-" + name.Replace("_", "-").ToLowerInvariant()),
        DeclarationHandle.Create(Module + name),
        H(name),
        statement,
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text("Lean declaration `" + leanName + "`."))),
        DescribeRole.Theorem);
    private static Formula NaturalNumbers => Seq(Mathbb, Grp(Id("N")));
    private static Formula IntegerNumbers => new Formula.Integers();
    private static Formula RealNumbers => Seq(Mathbb, Grp(Id("R")));
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("directions_list_nodup", "MehrdadAllRadii.directions_list_nodup", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Open,
                Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Id("n"), Close, Dot, Name("Nodup"))))),
        Proof("list_directions_toFinset", "MehrdadAllRadii.list_directions_toFinset", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Open,
                Name("MehrdadSixBases"), Dot, Name("directions"), Thin, Id("n"), Close, Dot, Name("toFinset"),
                Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin, Id("n"))))),
        Proof("list_sum_directions", "MehrdadAllRadii.list_sum_directions", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("f"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Thin, Rightarrow, Thin,
                    IntegerNumbers, Close, Comma),
                Seq(Open, Name("List"), Dot, Name("map"), Thin, Id("f"), Thin, Open, Name("MehrdadSixBases"),
                    Dot, Name("directions"), Thin, Id("n"), Close, Close, Dot, Name("sum"), Thin, Eq, Thin,
                    Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"),
                    Thin, Id("n"), Comma, Thin, Id("f"), Thin, Id("d"))])))),
        Proof("generator_eq", "MehrdadAllRadii.generator_eq", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("d"),
                Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Close, Comma, Thin,
                Name("MehrdadSixBases"), Dot, Name("generator"), Thin, Id("n"), Thin, Id("d"), Thin, Eq, Thin,
                Name("MehrdadThinRing"), Dot, Name("capacity"), Thin, Id("n"), Thin, Id("d"), Thin, Cdot,
                Thin, Id("d"))))),
        Proof("translation_eq", "MehrdadAllRadii.translation_eq", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadSixBases"), Dot, Name("translation"), Thin, Open, Name("MehrdadSixBases"), Dot,
                Name("generators"), Thin, Id("n"), Close, Thin, Eq, Thin, Name("MehrdadThinRing"), Dot,
                Name("origin"), Thin, Id("n"))))),
        Proof("finite_support_eq", "MehrdadAllRadii.finite_support_eq", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("u"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Id("u"), Thin, Eq, Thin,
                    Name("MehrdadAllRadii"), Dot, Name("support"), Thin, Id("n"), Thin, Id("u"))])))),
        Proof("holds_support_iff", "MehrdadAllRadii.holds_support_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("p"), Thin, Id("u"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Close,
                    Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Halfplane"), Dot, Name("Holds")),
                Seq(OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("u"), Dot, Num(1), Comma, Thin,
                    Id("b"), Thin, Colon, Eq, Thin, Id("u"), Dot, Num(2), Comma, Thin, Id("c"), Thin, Colon,
                    Eq, Thin, Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Id("n"), Close, Thin, Id("u"),
                    Thin, CloseBrace, Thin, Id("p"), Thin, Iff),
                Seq(Name("MehrdadAllRadii"), Dot, Name("eval"), Thin, Id("u"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("p"), Close, Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadAllRadii"), Dot, Name("support"), Thin, Id("n"), Thin, Id("u"), Close)])))),
        Proof("normals_in_facets", "MehrdadAllRadii.normals_in_facets", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot,
                    Id("P"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("u"), Thin, Colon, Eq, Thin, Open, Minus, Id("d"), Dot, Num(2),
                    Comma, Thin, Id("d"), Dot, Num(1), Close, Semi),
                Seq(Name("have"), Thin, Id("f"), Thin, Colon, Eq, Thin, Name("fun"), Thin, Id("v"), Thin, Eq,
                    Gt, Thin, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(1), Comma,
                    Thin, Id("b"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(2), Comma, Thin, Id("c"), Thin,
                    Colon, Eq, Thin, Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Id("n"), Close, Thin, Id("v"),
                    Thin, CloseBrace, Semi),
                Seq(Id("f"), Thin, Id("u"), Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("facets"),
                    Thin, Id("n"), Thin, Id("w"), Thin, Land, Thin, Id("f"), Thin, Open, Minus, Id("u"),
                    Close, Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Id("n"),
                    Thin, Id("w"))])))),
        Proof("hull_height_match", "MehrdadAllRadii.hull_height_match", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Id("n"), Thin, Leq, Thin, Num(6),
                Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Thin, Eq,
                Thin, Name("MehrdadSixBases"), Dot, Name("width"), Thin, Id("n"))))),
        Proof("facet_upward", "MehrdadAllRadii.facet_upward", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot,
                    Name("Direction"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("u"), Thin, Colon, Eq, Thin, Open, Minus, Cast, Id("d"), Dot,
                    Num(2), Comma, Thin, Id("d"), Dot, Num(1), Close, Semi),
                Seq(Name("have"), Thin, Id("f"), Thin, Colon, Eq, Thin, Name("fun"), Thin, Id("v"), Thin, Eq,
                    Gt, Thin, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(1), Comma,
                    Thin, Id("b"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(2), Comma, Thin, Id("c"), Thin,
                    Colon, Eq, Thin, Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Id("n"), Close, Thin, Id("v"),
                    Thin, CloseBrace, Semi),
                Seq(Id("f"), Thin, Id("u"), Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("facets"),
                    Thin, Id("n"), Thin, Id("w"), Thin, Land, Thin, Id("f"), Thin, Open, Minus, Id("u"),
                    Close, Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Id("n"),
                    Thin, Id("w"))])))),
        Proof("facet_reflected", "MehrdadAllRadii.facet_reflected", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot,
                    Name("Direction"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("v"), Thin, Colon, Eq, Thin, Open, Cast, Id("d"), Dot, Num(2),
                    Comma, Thin, Id("d"), Dot, Num(1), Close, Semi),
                Seq(OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(1), Comma, Thin,
                    Id("b"), Thin, Colon, Eq, Thin, Id("v"), Dot, Num(2), Comma, Thin, Id("c"), Thin, Colon,
                    Eq, Thin, Name("MehrdadSixBases"), Dot, Name("support"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("generators"), Thin, Id("n"), Close, Thin, Id("v"),
                    Thin, CloseBrace, Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("facets"), Thin,
                    Id("n"), Thin, Id("w"))])))),
        Proof("walk_right_support", "MehrdadAllRadii.walk_right_support", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot,
                    Name("Direction"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close, Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Name("MehrdadZonotopeRows"), Dot, Name("throughHeight"), Thin,
                    Id("n"), Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close, Thin,
                    Rightarrow),
                Seq(Name("MehrdadAllRadii"), Dot, Name("eval"), Thin, Open, Cast, Id("d"), Dot, Num(2), Comma,
                    Thin, Id("d"), Dot, Num(1), Close),
                Seq(Open, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin,
                    Minus, Thin, Name("MehrdadZonotopeRows"), Dot, Name("walkLine"), Thin, Id("n"), Thin,
                    Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close, Thin, Id("y"),
                    Comma, Thin, Id("y"), Close, Thin, Eq),
                Seq(Cast, Open, Name("MehrdadAllRadii"), Dot, Name("support"), Thin, Id("n"), Thin, Open,
                    Cast, Id("d"), Dot, Num(2), Comma, Thin, Id("d"), Dot, Num(1), Close, Close)])))),
        Proof("finite_facets_match", "MehrdadAllRadii.finite_facets_match", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Id("n"), Thin, Leq, Thin, Num(6), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"),
                    Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("p"), Thin, InMacro, Thin,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin, Iff),
                Seq(Name("MehrdadSixBases"), Dot, Name("Poly"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("facets"), Thin, Id("n"), Thin, Open, Name("MehrdadSixBases"), Dot, Name("width"),
                    Thin, Id("n"), Close, Close, Thin, Id("p"))])))),
        Proof("box_match", "MehrdadAllRadii.box_match", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("p"),
                Thin, Id("q"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Close, Comma, Thin,
                Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("n"), Thin,
                Id("p"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot, Name("InBox"), Thin, Id("n"), Thin,
                Id("p"), Thin, Id("q"))))),
        Proof("shell_match", "MehrdadAllRadii.shell_match", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("p"), Thin, Colon, Thin, Name("MehrdadAllRadii"), Dot, Id("P"), Close, Comma),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Iff),
                Seq(Name("MehrdadSixBases"), Dot, Name("LatticeShell"), Thin, Open, Name("fun"), Thin,
                    Id("q"), Thin, Eq, Gt, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("q"),
                    Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close,
                    Thin, Id("n"), Thin, Id("p"))]))))
    ];
}

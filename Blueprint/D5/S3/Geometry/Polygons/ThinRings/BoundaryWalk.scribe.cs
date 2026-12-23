using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class BoundaryWalkDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Supporting lines of the zonotope.",
        H("Supporting lines of the zonotope"),
        Blocks(
            Paragraph(Text("Increasing values of the cost c=(a+b)/b order the upward generators along the left boundary. Write "
                + "Y(n,c) for the sum of the heights of directions with cost less than c, and X(n,c) for the abscissa "
                + "attained by filling those directions. The supporting line is x=X(n,c)+(c−1)(y−Y(n,c)). Its active "
                + "edge closes at the sum of heights of directions with cost at most c. Reflection supplies the "
                + "opposite supporting line. Strict inequalities in the two supports of each edge and in 0<y<W(n) "
                + "describe the interior.")),
            Describe.Lean(DescribeId.Create("boundarywalk-hull-interior-nonempty"),
                DeclarationHandle.Create(Module + "hull_interior_nonempty"),
                H("The real hull has nonempty interior"),
                StatementSource.FromAuthor(Disp(All("n", Natural, ImpliesFrom(PositiveRadius, Apply("Nonempty", Apply("interior", Hull(N))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the middle row the horizontal generator gives two feasible sites a positive distance apart. Their "
                      + "midpoint satisfies every supporting inequality strictly."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

    private static Formula N => Id("n");
    private static Formula Natural => Seq(Mathbb, Grp(Id("N")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [..arguments]);
    private static Formula ImpliesFrom(Formula premise, Formula body) => Binary(premise, Implies, body);
    private static Formula Binary(Formula left, Formula op, Formula right) =>
        Seq(Open, left, Sp, op, Sp, right, Close);

    private static Formula Hull(Formula n) => Apply("H", n);
    private static Formula PositiveRadius => Binary(D(1), Leq, N);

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
    private static Formula Simeq => Equiv;
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("sum_prefix", "MehrdadZonotopeRows.sum_prefix", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("c"), Thin, Colon, Thin, RealNumbers, Close, Comma),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Comma, Thin, Name("MehrdadZonotopeRows"), Dot, Name("prefixAllocation"),
                    Thin, Id("n"), Thin, Id("c"), Thin, Id("d"), Thin, Eq, Thin, Name("MehrdadZonotopeRows"),
                    Dot, Name("prefixHeight"), Thin, Id("n"), Thin, Id("c"))])))),
        Proof("sum_slope", "MehrdadZonotopeRows.sum_slope", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("c"), Thin, Colon, Thin, RealNumbers, Close, Comma),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Thin, Name("with"), Thin, Name("MehrdadFacets"), Dot, Name("cost"), Thin,
                    Id("d"), Thin, Eq, Thin, Id("c"), Comma, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("height"), Thin, Id("n"), Thin, Id("d"), Close, Thin, Eq),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("throughHeight"), Thin, Id("n"), Thin, Id("c"),
                    Thin, Minus, Thin, Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin, Id("n"),
                    Thin, Id("c"))])))),
        Proof("left_walk_edge", "MehrdadZonotopeRows.left_walk_edge", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("c"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin, Id("n"), Thin, Id("c"),
                    Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Name("MehrdadZonotopeRows"), Dot, Name("throughHeight"), Thin,
                    Id("n"), Thin, Id("c"), Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("x"), Thin, Colon, Eq, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("prefixX"), Thin, Id("n"), Thin, Id("c"), Thin, Plus, Thin, Open, Id("c"), Thin,
                    Minus, Thin, Num(1), Close, Thin, Cdot, Thin, Open, Id("y"), Thin, Minus, Thin,
                    Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin, Id("n"), Thin, Id("c"),
                    Close, Semi),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Land, Thin, Forall, Thin, Open, Id("u"), Thin,
                    Colon, Thin, RealNumbers, Close, Comma, Thin, Open, Id("u"), Comma, Thin, Id("y"), Close,
                    Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin,
                    Rightarrow, Thin, Id("x"), Thin, Leq, Thin, Id("u"))])))),
        Proof("left_walk_covers", "MehrdadZonotopeRows.left_walk_covers", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow),
                Seq(Exists, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close, Thin, Leq, Thin, Id("y"),
                    Thin, Land),
                Seq(Id("y"), Thin, Leq, Thin, Name("MehrdadZonotopeRows"), Dot, Name("throughHeight"), Thin,
                    Id("n"), Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close)])))),
        Proof("left_walk_support", "MehrdadZonotopeRows.left_walk_support", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("c"), Thin, Colon, Thin, RealNumbers, Close, Thin, OpenBrace,
                    Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("prefixX"), Thin, Id("n"), Thin, Id("c"), Thin,
                    Plus, Thin, Open, Id("c"), Thin, Minus, Thin, Num(1), Close, Thin, Cdot, Thin, Open,
                    Id("y"), Thin, Minus, Thin, Name("MehrdadZonotopeRows"), Dot, Name("prefixHeight"), Thin,
                    Id("n"), Thin, Id("c"), Close, Thin, Leq, Thin, Id("x"))])))),
        Proof("mem_hull_iff_walk_halfplanes", "MehrdadZonotopeRows.mem_hull_iff_walk_halfplanes", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers, Close, Comma),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Iff),
                Seq(Id("y"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Land),
                Seq(Forall, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("walkLine"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close, Thin, Id("y"), Thin, Leq,
                    Thin, Id("x"), Thin, Land),
                Seq(Id("x"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Minus, Thin, Name("MehrdadZonotopeRows"), Dot, Name("walkLine"),
                    Thin, Id("n"), Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Close,
                    Thin, Id("y"))])))),
        Proof("walkLine_continuous", "MehrdadZonotopeRows.walkLine_continuous", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("c"),
                Thin, Colon, Thin, RealNumbers, Close, Comma, Thin, Name("Continuous"), Thin, Open,
                Name("MehrdadZonotopeRows"), Dot, Name("walkLine"), Thin, Id("n"), Thin, Id("c"), Close)))),
        Proof("isOpen_strictWalk", "MehrdadZonotopeRows.isOpen_strictWalk", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("IsOpen"), Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("strictWalk"), Thin,
                Id("n"), Close)))),
        Proof("strictWalk_subset", "MehrdadZonotopeRows.strictWalk_subset", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("strictWalk"), Thin, Id("n"), Thin, Subseteq, Thin, Name("MehrdadThinRing"), Dot,
                Name("hull"), Thin, Id("n"))))),
        Proof("interior_fst_room", "MehrdadZonotopeRows.interior_fst_room", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("K"), Thin, Colon, Thin, Name("Set"), Thin, Open, RealNumbers,
                Thin, Times, Thin, RealNumbers, Close, CloseBrace, Thin, OpenBrace, Id("x"), Thin, Id("y"),
                Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Open, Id("x"), Comma, Thin, Id("y"),
                Close, Thin, InMacro, Thin, Name("interior"), Thin, Id("K"), Thin, Rightarrow, Thin, Exists,
                Thin, Varepsilon, Thin, Gt, Thin, Num(0), Comma, Thin, Open, Id("x"), Thin, Minus, Thin,
                Varepsilon, Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Id("K"), Thin, Land, Thin, Open,
                Id("x"), Thin, Plus, Thin, Varepsilon, Comma, Thin, Id("y"), Close, Thin, InMacro, Thin,
                Id("K"))))),
        Proof("interior_eq_strictWalk", "MehrdadZonotopeRows.interior_eq_strictWalk", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("interior"), Thin, Open,
                Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Eq, Thin,
                Name("MehrdadZonotopeRows"), Dot, Name("strictWalk"), Thin, Id("n"))))),
        Proof("box_mem", "MehrdadZonotopeRows.box_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("r"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Id("q"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), CloseBrace, Comma),
                Seq(Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("r"),
                    Thin, Id("p"), Thin, Iff, Thin, Open, Id("p"), Dot, Num(1), Thin, Minus, Thin, Cast,
                    Id("r"), Thin, Leq, Thin, Id("q"), Dot, Num(1), Thin, Land, Thin, Id("q"), Dot, Num(1),
                    Thin, Leq, Thin, Id("p"), Dot, Num(1), Thin, Plus, Thin, Cast, Id("r"), Close, Thin, Land,
                    Thin, Id("p"), Dot, Num(2), Thin, Minus, Thin, Cast, Id("r"), Thin, Leq, Thin, Id("q"),
                    Dot, Num(2), Thin, Land, Thin, Id("q"), Dot, Num(2), Thin, Leq, Thin, Id("p"), Dot,
                    Num(2), Thin, Plus, Thin, Cast, Id("r"))])))),
        Proof("ring_transport", "MehrdadZonotopeRows.ring_transport", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    Open, Id("f"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Thin,
                    Simeq, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Close, Comma),
                Seq(Open, Forall, Thin, Open, Id("r"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("p"), Thin, Id("q"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma, Thin, Id("f"), Thin, Id("q"), Thin, InMacro, Thin,
                    Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("r"), Thin, Open, Id("f"), Thin,
                    Id("p"), Close, Thin, Iff, Thin, Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("box"), Thin, Id("r"), Thin, Id("p"), Close, Thin, Rightarrow),
                Seq(Open, Forall, Thin, Open, Id("q"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Id("f"), Thin, Id("q"), Close,
                    Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin, Iff,
                    Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("q"), Thin, InMacro, Thin,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Open, Id("f"), Thin, Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("ring"), Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                    Close, Thin, Id("n"), Thin, Iff, Thin, Id("p"), Thin, InMacro, Thin,
                    Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Close, Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Open, Id("f"), Thin, Id("p"), Close, Close, Dot, Name("card"), Thin, Eq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Id("p"), Close, Dot, Name("card"))])))),
        Proof("swap_transport", "MehrdadZonotopeRows.swap_transport", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    Open, Id("p"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                    Close, Comma),
                Seq(Open, Name("Prod"), Dot, Name("swap"), Thin, Id("p"), Thin, InMacro, Thin,
                    Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin, Iff),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Close,
                    Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Open, Name("Prod"), Dot, Name("swap"), Thin, Id("p"), Close, Close, Dot, Name("card"),
                    Thin, Eq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Id("p"), Close, Dot, Name("card"))])))),
        Proof("reflectX_transport", "MehrdadZonotopeRows.reflectX_transport", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Name("have"), Thin, Id("W"), Thin, Colon, Eq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Semi),
                Seq(Open, Open, Id("W"), Thin, Minus, Thin, Id("p"), Dot, Num(1), Comma, Thin, Id("p"), Dot,
                    Num(2), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin,
                    Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"),
                    Thin, Iff),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Close,
                    Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Open, Id("W"), Thin, Minus, Thin, Id("p"), Dot, Num(1), Comma, Thin, Id("p"), Dot, Num(2),
                    Close, Close, Dot, Name("card"), Thin, Eq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Id("p"), Close, Dot, Name("card"))])))),
        Proof("reflectY_transport", "MehrdadZonotopeRows.reflectY_transport", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Name("have"), Thin, Id("W"), Thin, Colon, Eq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Semi),
                Seq(Open, Open, Id("p"), Dot, Num(1), Comma, Thin, Id("W"), Thin, Minus, Thin, Id("p"), Dot,
                    Num(2), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin,
                    Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"),
                    Thin, Iff),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Close,
                    Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Open, Id("p"), Dot, Num(1), Comma, Thin, Id("W"), Thin, Minus, Thin, Id("p"), Dot, Num(2),
                    Close, Close, Dot, Name("card"), Thin, Eq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Id("p"), Close, Dot, Name("card"))])))),
        Proof("sector_representative", "MehrdadZonotopeRows.sector_representative", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("p"), Thin, Colon, Thin, IntegerNumbers, Thin, Times, Thin,
                    IntegerNumbers, CloseBrace, Comma),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Rightarrow),
                Seq(Exists, Thin, Id("x"), Thin, Id("y"), Comma),
                Seq(Id("x"), Thin, Leq, Thin, Id("y"), Thin, Land),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Land),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("ring"), Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                    Close, Thin, Id("n"), Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Open, Id("x"), Comma, Thin, Id("y"), Close, Close, Dot, Name("card"), Thin, Eq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Id("p"), Close, Dot, Name("card"))])))),
        Proof("core_of_left_counts", "MehrdadZonotopeRows.core_of_left_counts", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Open, Forall, Thin, Open, Id("y"), Thin, Colon, Thin, IntegerNumbers, Close, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("hullNeighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n")),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Id("y"),
                    Comma, Thin, Id("y"), Close, Close, Dot, Name("card"), Close, Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("p"), Thin, Colon, Thin, IntegerNumbers, Thin, Times, Thin,
                    IntegerNumbers, CloseBrace, Comma),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("ring"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin,
                    Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin, Id("p"), Close, Dot,
                    Name("card"))]))))
    ];
}

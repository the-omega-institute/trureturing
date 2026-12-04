using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class ZonotopeRowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real and lattice rows of the zonotope.",
        H("Real and lattice rows of the zonotope"),
        Blocks(
            Paragraph(Text("Let H_n be the normalized real Minkowski sum of the scaled primitive segments. On each real row y "
                + "between 0 and W(n), the feasible allocations give the left endpoint h(n)−y+excess(n,y) and "
                + "horizontal reflection gives the right endpoint. Write L_n(y)=h(n)−y+⌈excess(n,y)⌉ at integer y. A "
                + "lattice site on that row belongs to H_n exactly when its first coordinate lies in "
                + "[L_n(y),W(n)−L_n(y)]. For n≥7, the sector separation inequalities instantiate the full row Slice "
                + "used in the conditional row theorem.")),
            Describe.Lean(DescribeId.Create("zonotoperows-hull-swap"),
                DeclarationHandle.Create(Module + "hull_swap"),
                H("Coordinate exchange preserves hull membership"),
                StatementSource.FromAuthor(Disp(All("n", Natural, All("x", Real, All("y", Real, Binary(Member(Pair(Y, X), Hull(N)), Iff, Member(Pair(X, Y), Hull(N)))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Swapping coordinates permutes the primitive generators up to sign. The normalized segments absorb "
                      + "this sign choice, so their Minkowski sum is invariant under coordinate exchange."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

    private static Formula N => Id("n");
    private static Formula Natural => Seq(Mathbb, Grp(Id("N")));
    private static Formula Real => Seq(Mathbb, Grp(Id("R")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [..arguments]);
    private static Formula Member(Formula value, Formula set) => Binary(value, InMacro, set);
    private static Formula Binary(Formula left, Formula op, Formula right) =>
        Seq(Open, left, Sp, op, Sp, right, Close);

    private static Formula X => Id("x");
    private static Formula Y => Id("y");
    private static Formula Pair(Formula x, Formula y) => Seq(Open, x, Comma, y, Close);
    private static Formula Hull(Formula n) => Apply("H", n);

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
    private static Formula Coe => Seq(Name("coe"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("embed_add", "MehrdadZonotopeRows.embed_add", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("u"), Thin, Id("v"), Thin, Colon, Thin,
                    Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Id("u"), Thin, Plus, Thin,
                    Id("v"), Close, Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin,
                    Id("u"), Thin, Plus, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("v"))])))),
        Proof("embed_sum", "MehrdadZonotopeRows.embed_sum", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Iota, Thin, Colon, Thin, Name("Type"), Thin,
                    new Formula.Subscript(Id("u"), Num(1)), CloseBrace, Thin, Open, Id("s"), Thin, Colon,
                    Thin, Name("Finset"), Thin, Iota, Close, Thin, Open, Id("v"), Thin, Colon, Thin, Iota,
                    Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Sum, Thin, Id("i"), Thin,
                    InMacro, Thin, Id("s"), Comma, Thin, Id("v"), Thin, Id("i"), Close, Thin, Eq, Thin, Sum,
                    Thin, Id("i"), Thin, InMacro, Thin, Id("s"), Comma, Thin, Name("MehrdadThinRing"), Dot,
                    Name("embed"), Thin, Open, Id("v"), Thin, Id("i"), Close)])))),
        Proof("normalSegment_eq_translate", "MehrdadZonotopeRows.normalSegment_eq_translate", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("v"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Id("v"), Thin, Eq),
                Seq(OpenBrace, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Minus,
                    Name("MehrdadZonotopeRows"), Dot, Name("mins"), Thin, Id("v"), Close, CloseBrace, Thin,
                    Plus, Thin, Name("segment"), Thin, RealNumbers, Thin, Num(0), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("v"), Close)])))),
        Proof("hull_eq_sum_normal", "MehrdadZonotopeRows.hull_eq_sum_normal", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin, Eq),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"),
                    Thin, Id("n"), Comma, Thin, Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin,
                    Open, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Id("d"), Close)])))),
        Proof("mins_neg", "MehrdadZonotopeRows.mins_neg", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("v"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("Lattice"), Close, Comma, Thin, Name("MehrdadZonotopeRows"), Dot, Name("mins"), Thin,
                Open, Minus, Id("v"), Close, Thin, Eq, Thin, Name("MehrdadZonotopeRows"), Dot, Name("mins"),
                Thin, Id("v"), Thin, Minus, Thin, Id("v"))))),
        Proof("normalSegment_neg", "MehrdadZonotopeRows.normalSegment_neg", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("v"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("Lattice"), Close, Comma, Thin, Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"),
                Thin, Open, Minus, Id("v"), Close, Thin, Eq, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("normalSegment"), Thin, Id("v"))))),
        Proof("edge_neg", "MehrdadZonotopeRows.edge_neg", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("d"),
                Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Close, Comma, Thin,
                Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open, Minus, Id("d"),
                Close, Thin, Eq, Thin, Minus, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"),
                Thin, Id("d"))))),
        Proof("mem_directions", "MehrdadZonotopeRows.mem_directions", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Iff),
                Seq(Num(0), Thin, Leq, Thin, Id("d"), Dot, Num(1), Thin, Land, Thin, Id("d"), Dot, Num(1),
                    Thin, Leq, Thin, Cast, Id("n"), Thin, Land, Thin, Minus, Cast, Id("n"), Thin, Leq, Thin,
                    Id("d"), Dot, Num(2), Thin, Land, Thin, Id("d"), Dot, Num(2), Thin, Leq, Thin, Cast,
                    Id("n"), Thin, Land, Thin, Open, Num(0), Thin, Lt, Thin, Id("d"), Dot, Num(1), Thin, Lor,
                    Thin, Num(0), Thin, Lt, Thin, Id("d"), Dot, Num(2), Close, Thin, Land, Thin, Id("d"), Dot,
                    Num(1), Dot, Name("natAbs"), Dot, Name("Coprime"), Thin, Id("d"), Dot, Num(2), Dot,
                    Name("natAbs"))])))),
        Proof("mem_liftUp", "MehrdadZonotopeRows.mem_liftUp", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("Finset"), Dot, Name("map"), Thin,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Open, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Close, Thin, Iff),
                Seq(Minus, Cast, Id("n"), Thin, Leq, Thin, Id("d"), Dot, Num(1), Thin, Land, Thin, Id("d"),
                    Dot, Num(1), Thin, Leq, Thin, Cast, Id("n"), Thin, Land, Thin, Num(0), Thin, Lt, Thin,
                    Id("d"), Dot, Num(2), Thin, Land, Thin, Id("d"), Dot, Num(2), Thin, Leq, Thin, Cast,
                    Id("n"), Thin, Land, Thin, Id("d"), Dot, Num(1), Dot, Name("natAbs"), Dot,
                    Name("Coprime"), Thin, Id("d"), Dot, Num(2), Dot, Name("natAbs"))])))),
        Proof("horizontal_of_zero", "MehrdadZonotopeRows.horizontal_of_zero", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                CloseBrace, Comma, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                Name("directions"), Thin, Id("n"), Thin, Rightarrow, Thin, Id("d"), Dot, Num(2), Thin, Eq,
                Thin, Num(0), Thin, Rightarrow, Thin, Id("d"), Thin, Eq, Thin, Open, Num(1), Comma, Thin,
                Num(0), Close)))),
        Proof("sum_upward", "MehrdadZonotopeRows.sum_upward", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin, Eq),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open, Num(1), Comma,
                    Thin, Num(0), Close, Close, Thin, Plus),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close)])))),
        Proof("edge_horizontal", "MehrdadZonotopeRows.edge_horizontal", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Open,
                Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open, Num(1), Comma,
                Thin, Num(0), Close, Close, Thin, Eq, Thin, OpenBrace, Id("p"), Thin, Bar, Thin, Id("p"), Dot,
                Num(1), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast, Id("n"),
                Thin, Land, Thin, Id("p"), Dot, Num(2), Thin, Eq, Thin, Num(0), CloseBrace)))),
        Proof("edge_coordinates", "MehrdadZonotopeRows.edge_coordinates", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Forall, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close, Close, Dot,
                    Num(2), Thin, Eq),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Id("d"),
                    Close, Thin, Land),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close, Close, Dot,
                    Num(1), Thin, Eq),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Minus, Thin, Num(1),
                    Close, Thin, Cdot, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("height"), Thin,
                    Id("n"), Thin, Id("d"), Close)])))),
        Proof("segment_coordinate", "MehrdadZonotopeRows.segment_coordinate", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, RealNumbers, Thin, Times, Thin,
                    RealNumbers, Close, Comma),
                Seq(Id("p"), Thin, InMacro, Thin, Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"),
                    Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close, Thin, Iff),
                Seq(Id("p"), Dot, Num(2), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0),
                    Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin,
                    Id("d"), Close, Thin, Land),
                Seq(Id("p"), Dot, Num(1), Thin, Eq),
                Seq(Minus, Name("min"), Thin, Num(0), Thin, Open, Name("MehrdadThinRing"), Dot, Name("embed"),
                    Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close, Close, Dot,
                    Num(1), Thin, Plus),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Minus, Thin, Num(1),
                    Close, Thin, Cdot, Thin, Id("p"), Dot, Num(2))])))),
        Proof("horizontal_sum", "MehrdadZonotopeRows.horizontal_sum", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Comma),
                Seq(Open, Minus, Name("min"), Thin, Num(0), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("embed"), Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"),
                    Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("liftUp"), Thin, Id("d"), Close, Close,
                    Close, Dot, Num(1), Thin, Plus),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Minus, Thin, Num(1),
                    Close, Thin, Cdot, Thin, Id("w"), Thin, Id("d"), Close, Thin, Eq),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("supportLevel"), Thin, Id("n"), Thin, Minus, Thin,
                    Id("y"), Thin, Plus, Thin, Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"),
                    Thin, Id("w"))])))),
        Proof("mem_hull_iff_allocation", "MehrdadZonotopeRows.mem_hull_iff_allocation", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers, Close, Comma),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Iff),
                Seq(Exists, Thin, Id("w"), Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Land),
                Seq(Exists, Thin, Id("t"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0),
                    Thin, Cast, Id("n"), Comma, Thin, Id("x"), Thin, Eq, Thin, Name("MehrdadZonotopeRows"),
                    Dot, Name("supportLevel"), Thin, Id("n"), Thin, Minus, Thin, Id("y"), Thin, Plus, Thin,
                    Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Id("w"), Thin, Plus,
                    Thin, Id("t"))])))),
        Proof("feasible_bounds", "MehrdadZonotopeRows.feasible_bounds", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow, Thin, Num(0), Thin, Leq, Thin, Id("y"), Thin, Land, Thin, Id("y"), Thin,
                    Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close)])))),
        Proof("feasible_exists", "MehrdadZonotopeRows.feasible_exists", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Num(0), Thin,
                Leq, Thin, Id("y"), Thin, Rightarrow, Thin, Id("y"), Thin, Leq, Thin, Cast, Open,
                Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow, Thin,
                Exists, Thin, Id("w"), Comma, Thin, Name("MehrdadFacets"), Dot, Name("Feasible"), Thin,
                Id("n"), Thin, Id("y"), Thin, Id("w"))))),
        Proof("exists_hull_on_row_iff", "MehrdadZonotopeRows.exists_hull_on_row_iff", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Forall, Thin, Open, Id("y"), Thin,
                Colon, Thin, RealNumbers, Close, Comma, Thin, Open, Exists, Thin, Id("x"), Comma, Thin, Open,
                Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                Name("hull"), Thin, Id("n"), Close, Thin, Iff, Thin, Id("y"), Thin, InMacro, Thin,
                Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                Name("width"), Thin, Id("n"), Close)))),
        Proof("convex_hull_rows", "MehrdadZonotopeRows.convex_hull_rows", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("Convex"), Thin, RealNumbers, Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"),
                Thin, Id("n"), Close)))),
        Proof("compact_hull_rows", "MehrdadZonotopeRows.compact_hull_rows", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("IsCompact"), Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                Close)))),
        Proof("min_hull_row", "MehrdadZonotopeRows.min_hull_row", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Id("y"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Exists, Thin, Id("x"), Comma, Thin, Open, Id("x"), Comma, Thin, Id("y"), Close, Thin,
                    InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin, Land,
                    Thin, Forall, Thin, Open, Id("u"), Thin, Colon, Thin, RealNumbers, Close, Comma, Thin,
                    Open, Id("u"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Rightarrow, Thin, Id("x"), Thin, Leq, Thin,
                    Id("u"))])))),
        Proof("left_boundary", "MehrdadZonotopeRows.left_boundary", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Id("y"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("x"), Thin, Colon, Eq, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("supportLevel"), Thin, Id("n"), Thin, Minus, Thin, Id("y"), Thin, Plus, Thin,
                    Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("y"), Semi),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Land, Thin, Forall, Thin, Open, Id("u"), Thin,
                    Colon, Thin, RealNumbers, Close, Comma, Thin, Open, Id("u"), Comma, Thin, Id("y"), Close,
                    Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Thin,
                    Rightarrow, Thin, Id("x"), Thin, Leq, Thin, Id("u"))])))),
        Proof("swapDirection_mem", "MehrdadZonotopeRows.swapDirection_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot, Name("swapDirection"),
                    Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"),
                    Thin, Id("n"))])))),
        Proof("swapDirection_twice", "MehrdadZonotopeRows.swapDirection_twice", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot, Name("swapDirection"),
                    Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("swapDirection"), Thin, Id("d"), Close,
                    Thin, Eq, Thin, Id("d"))])))),
        Proof("edge_swap", "MehrdadZonotopeRows.edge_swap", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("d"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot, Name("Lattice"), Close,
                    Comma),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Open, Name("Prod"),
                    Dot, Name("swap"), Thin, Id("d"), Close, Thin, Eq, Thin, Name("Prod"), Dot, Name("swap"),
                    Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("edge"), Thin, Id("n"), Thin, Id("d"),
                    Close)])))),
        Proof("normalSegment_swap", "MehrdadZonotopeRows.normalSegment_swap", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("v"), Thin, Colon, Thin, Name("MehrdadZonotopeRows"), Dot,
                    Name("Lattice"), Close, Comma),
                Seq(Coe, Open, Name("LinearEquiv"), Dot, Name("prodComm"), Thin, RealNumbers, Thin,
                    RealNumbers, Thin, RealNumbers, Close, Thin, Apos, Apos, Thin,
                    Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Id("v"), Thin, Eq),
                Seq(Name("MehrdadZonotopeRows"), Dot, Name("normalSegment"), Thin, Open, Name("Prod"), Dot,
                    Name("swap"), Thin, Id("v"), Close)])))),
        Proof("allocation_term_nonneg", "MehrdadZonotopeRows.allocation_term_nonneg", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("w"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin,
                    Id("w"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Id("d"), Close,
                    Thin, Rightarrow, Thin, Num(0), Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("cost"),
                    Thin, Id("d"), Thin, Cdot, Thin, Open, Id("w"), Thin, Minus, Thin, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("base"), Thin, Id("n"), Thin, Id("d"), Close, Close)])))),
        Proof("support_le", "MehrdadZonotopeRows.support_le", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Forall, Thin, OpenBrace, Id("x"),
                Thin, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Open, Id("x"), Comma,
                Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin,
                Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot, Name("supportLevel"), Thin,
                Id("n"), Thin, Leq, Thin, Id("x"), Thin, Plus, Thin, Id("y"))))),
        Proof("diagonal_mem", "MehrdadZonotopeRows.diagonal_mem", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("diagonal"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                Id("n"))))),
        Proof("tangent_iff", "MehrdadZonotopeRows.tangent_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin,
                    Id("d"), Thin, Eq, Thin, Num(0), Thin, Iff, Thin, Id("d"), Thin, Eq, Thin,
                    Name("MehrdadZonotopeRows"), Dot, Name("diagonal"), Close)])))),
        Proof("diagonal_height", "MehrdadZonotopeRows.diagonal_height", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Name("MehrdadZonotopeRows"),
                Dot, Name("diagonal"), Thin, Eq, Thin, Id("n"))))),
        Proof("diagonal_base", "MehrdadZonotopeRows.diagonal_base", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("base"), Thin, Id("n"), Thin, Name("MehrdadZonotopeRows"),
                Dot, Name("diagonal"), Thin, Eq, Thin, Num(0))))),
        Proof("mem_southwest_facet_iff", "MehrdadZonotopeRows.mem_southwest_facet_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Open, Name("MehrdadZonotopeRows"), Dot, Name("supportLevel"), Thin, Id("n"), Thin, Minus,
                    Thin, Id("y"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Iff),
                Seq(Id("y"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Open, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Close, Thin, Open, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Plus, Thin,
                    Cast, Id("n"), Close)])))),
        Proof("supportLevel_eq", "MehrdadZonotopeRows.supportLevel_eq", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("supportLevel"), Thin, Id("n"), Thin, Eq, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                Name("diagonalLevel"), Thin, Id("n"), Close)))),
        Proof("mirror_mem", "MehrdadZonotopeRows.mirror_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot, Name("mirror"), Thin,
                    Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"))])))),
        Proof("mirror_sum", "MehrdadZonotopeRows.mirror_sum", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("f"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin,
                    Rightarrow, Thin, RealNumbers, Close, Comma),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Comma, Thin, Id("f"), Thin, Open, Name("MehrdadZonotopeRows"), Dot,
                    Name("mirror"), Thin, Id("d"), Close, Thin, Eq, Thin, Sum, Thin, Id("d"), Thin, InMacro,
                    Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin, Id("n"), Comma, Thin, Id("f"),
                    Thin, Id("d"))])))),
        Proof("mirror_slope", "MehrdadZonotopeRows.mirror_slope", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("cost"), Thin, Open, Name("MehrdadZonotopeRows"), Dot,
                    Name("mirror"), Thin, Id("d"), Close, Thin, Minus, Thin, Num(1), Thin, Eq, Thin, Minus,
                    Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Minus, Thin, Num(1),
                    Close)])))),
        Proof("horizontal_allocation_reflect", "MehrdadZonotopeRows.horizontal_allocation_reflect", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin,
                    Name("fun"), Thin, Id("d"), Thin, Eq, Gt, Thin, Id("w"), Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("mirror"), Thin, Id("d"), Close, Close, Thin, Land),
                Seq(Open, Name("MehrdadZonotopeRows"), Dot, Name("supportLevel"), Thin, Id("n"), Thin, Minus,
                    Thin, Id("y"), Thin, Plus),
                Seq(Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Name("fun"), Thin,
                    Id("d"), Thin, Eq, Gt, Thin, Id("w"), Thin, Open, Name("MehrdadZonotopeRows"), Dot,
                    Name("mirror"), Thin, Id("d"), Close, Close, Thin, Eq),
                Seq(Num(2), Thin, Cdot, Thin, Name("MehrdadZonotopeRows"), Dot, Name("leftShift"), Thin,
                    Id("n"), Thin, Minus, Thin, Open, Name("MehrdadZonotopeRows"), Dot, Name("supportLevel"),
                    Thin, Id("n"), Thin, Minus, Thin, Id("y"), Thin, Plus, Thin, Name("MehrdadFacets"), Dot,
                    Name("objective"), Thin, Id("n"), Thin, Id("w"), Close)])))),
        Proof("hull_horizontal_reflect", "MehrdadZonotopeRows.hull_horizontal_reflect", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers,
                    CloseBrace, Comma),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Rightarrow, Thin, Open,
                    Name("MehrdadZonotopeRows"), Dot, Name("horizontalWidth"), Thin, Id("n"), Thin, Minus,
                    Thin, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"))])))),
        Proof("horizontalWidth_eq", "MehrdadZonotopeRows.horizontalWidth_eq", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("MehrdadZonotopeRows"), Dot,
                Name("horizontalWidth"), Thin, Id("n"), Thin, Eq, Thin, Cast, Open, Name("MehrdadFacets"),
                Dot, Name("width"), Thin, Id("n"), Close)))),
        Proof("hull_reflect_x", "MehrdadZonotopeRows.hull_reflect_x", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Forall, Thin, OpenBrace,
                    Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Open,
                    Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Minus,
                    Thin, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Iff, Thin, Open, Id("x"), Comma, Thin, Id("y"),
                    Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"))])))),
        Proof("mem_hull_real_row", "MehrdadZonotopeRows.mem_hull_real_row", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, RealNumbers,
                    CloseBrace, Comma),
                Seq(Id("y"), Thin, InMacro, Thin, Name("Set"), Dot, Name("Icc"), Thin, Num(0), Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("l"), Thin, Colon, Eq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Minus, Thin, Id("y"), Thin, Plus,
                    Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("y"), Semi),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Thin, Iff, Thin, Id("l"), Thin, Leq, Thin, Id("x"),
                    Thin, Land, Thin, Id("x"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("width"), Thin, Id("n"), Close, Thin, Minus, Thin, Id("l"))])))),
        Proof("mem_hull_lattice_row", "MehrdadZonotopeRows.mem_hull_lattice_row", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow),
                Seq(Name("have"), Thin, Id("L"), Thin, Colon, Eq, Thin, Name("MehrdadFacets"), Dot,
                    Name("row"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"), Dot, Name("diagonalLevel"),
                    Thin, Id("n"), Close, Thin, Id("y"), Semi),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Id("x"), Comma, Thin, Id("y"),
                    Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                    Thin, Iff, Thin, Id("L"), Thin, Leq, Thin, Id("x"), Thin, Land, Thin, Id("x"), Thin, Leq,
                    Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin,
                    Minus, Thin, Id("L"))])))),
        Proof("diagonal_support", "MehrdadZonotopeRows.diagonal_support", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(1), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Forall, Thin, OpenBrace,
                    Id("x"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma, Thin,
                    Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Id("x"), Comma, Thin, Id("y"),
                    Close, Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                    Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"),
                    Thin, Leq, Thin, Id("x"), Thin, Plus, Thin, Id("y"))])))),
        Proof("sector_slice", "MehrdadZonotopeRows.sector_slice", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadThinRing"), Dot, Name("Slice"), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin, Open, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Close, Thin, Id("y")),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Close)])))),
        Proof("sector_core_of_left_count", "MehrdadZonotopeRows.sector_core_of_left_count", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Id("x"), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Open, Id("x"), Comma, Thin, Id("y"), Close, Thin, InMacro, Thin, Name("MehrdadThinRing"),
                    Dot, Name("ring"), Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"),
                    Close, Thin, Id("n"), Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq),
                Seq(Open, Name("MehrdadThinRing"), Dot, Name("hullNeighbors"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n")),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Id("y"),
                    Comma, Thin, Id("y"), Close, Close, Dot, Name("card"), Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Open, Name("MehrdadThinRing"), Dot,
                    Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin, Open, Id("x"), Comma, Thin,
                    Id("y"), Close, Close, Dot, Name("card"))]))))
    ];
}

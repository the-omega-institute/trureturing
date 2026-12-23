using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings.Finite;

internal sealed class RowCheckerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer row clipping and exact neighbor counts.",
        H("Integer row clipping and exact neighbor counts"),
        Blocks(
            Paragraph(Text("For an integer halfplane ax+by≤c, the radius-k erosion replaces c by c−k(|a|+|b|). On row y put "
                + "r=c−k(|a|+|b|)−by. A positive a gives the inclusive upper bound ⌊r/a⌋, a negative a gives the "
                + "inclusive lower bound −⌊r/(−a)⌋, and a=0 either leaves the row intact or makes it empty. Starting "
                + "with [0,w], clip at every halfplane to obtain the outer interval at k=0 and the inner interval at "
                + "k=n+1. For each row intersect both intervals with [x−n,x+n] and subtract the inner length from the "
                + "outer length. Summing over y−n through y+n gives the closed shell count. The checker verifies it is "
                + "at least Q(n)=2n²+2n+1 at every outer site that lies outside the inner interval.")),
            new DocumentBlock.Section(H("Lean proof declarations"), Blocks(ProofDeclarations())))));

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
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        new DocumentBlock.Section(H("MehrdadSixBases.Halfplane.mk.inj"), Blocks(new DocumentBlock.DisplayFormula(Disp(
            Seq(Forall, Thin, OpenBrace, Id("a"), Thin, Id("b"), Thin, Id("c"), Thin,
                new Formula.Subscript(Id("a"), Num(1)), Thin, new Formula.Subscript(Id("b"), Num(1)), Thin,
                new Formula.Subscript(Id("c"), Num(1)), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma,
                Thin, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("a"), Comma, Thin, Id("b"), Thin,
                Colon, Eq, Thin, Id("b"), Comma, Thin, Id("c"), Thin, Colon, Eq, Thin, Id("c"), Thin,
                CloseBrace, Thin, Eq, Thin, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin,
                new Formula.Subscript(Id("a"), Num(1)), Comma, Thin, Id("b"), Thin, Colon, Eq, Thin,
                new Formula.Subscript(Id("b"), Num(1)), Comma, Thin, Id("c"), Thin, Colon, Eq, Thin,
                new Formula.Subscript(Id("c"), Num(1)), Thin, CloseBrace, Thin, Rightarrow, Thin, Id("a"),
                Thin, Eq, Thin, new Formula.Subscript(Id("a"), Num(1)), Thin, Land, Thin, Id("b"), Thin, Eq,
                Thin, new Formula.Subscript(Id("b"), Num(1)), Thin, Land, Thin, Id("c"), Thin, Eq, Thin,
                new Formula.Subscript(Id("c"), Num(1))))))),
        new DocumentBlock.Section(H("MehrdadSixBases.Halfplane.mk.injEq"), Blocks(new DocumentBlock.DisplayFormula(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("a"), Thin, Id("b"), Thin, Id("c"), Thin,
                    new Formula.Subscript(Id("a"), Num(1)), Thin, new Formula.Subscript(Id("b"), Num(1)),
                    Thin, new Formula.Subscript(Id("c"), Num(1)), Thin, Colon, Thin, IntegerNumbers, Close,
                    Comma),
                Seq(Open, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin, Id("a"), Comma, Thin, Id("b"),
                    Thin, Colon, Eq, Thin, Id("b"), Comma, Thin, Id("c"), Thin, Colon, Eq, Thin, Id("c"),
                    Thin, CloseBrace, Thin, Eq, Thin, OpenBrace, Thin, Id("a"), Thin, Colon, Eq, Thin,
                    new Formula.Subscript(Id("a"), Num(1)), Comma, Thin, Id("b"), Thin, Colon, Eq, Thin,
                    new Formula.Subscript(Id("b"), Num(1)), Comma, Thin, Id("c"), Thin, Colon, Eq, Thin,
                    new Formula.Subscript(Id("c"), Num(1)), Thin, CloseBrace, Close, Thin, Eq, Thin, Open,
                    Id("a"), Thin, Eq, Thin, new Formula.Subscript(Id("a"), Num(1)), Thin, Land, Thin,
                    Id("b"), Thin, Eq, Thin, new Formula.Subscript(Id("b"), Num(1)), Thin, Land, Thin,
                    Id("c"), Thin, Eq, Thin, new Formula.Subscript(Id("c"), Num(1)), Close)]))))),
        Proof("mem_points", "MehrdadSixBases.Interval.mem_points", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("i"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                Name("Interval"), Close, Thin, Open, Id("x"), Thin, Colon, Thin, IntegerNumbers, Close, Comma,
                Thin, Id("x"), Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                Name("points"), Thin, Id("i"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot,
                Name("Interval"), Dot, Name("Holds"), Thin, Id("i"), Thin, Id("x"))))),
        Proof("length_points", "MehrdadSixBases.Interval.length_points", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("i"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                Name("Interval"), Close, Comma, Thin, Open, Name("MehrdadSixBases"), Dot, Name("Interval"),
                Dot, Name("points"), Thin, Id("i"), Close, Dot, Name("length"), Thin, Eq, Thin,
                Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("length"), Thin, Id("i"))))),
        Proof("points_sorted", "MehrdadSixBases.points_sorted", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("i"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                Name("Interval"), Close, Comma, Thin, Name("List"), Dot, Name("Pairwise"), Thin, Open,
                Name("fun"), Thin, Name("x1"), Thin, Name("x2"), Thin, Eq, Gt, Thin, Name("x1"), Thin, Lt,
                Thin, Name("x2"), Close, Thin, Open, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                Name("points"), Thin, Id("i"), Close)))),
        Proof("sorted_ext", "MehrdadSixBases.sorted_ext", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Name("as"), Thin, Name("bs"), Thin, Colon, Thin, Name("List"),
                    Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Name("List"), Dot, Name("Pairwise"), Thin, Open, Name("fun"), Thin, Name("x1"), Thin,
                    Name("x2"), Thin, Eq, Gt, Thin, Name("x1"), Thin, Lt, Thin, Name("x2"), Close, Thin,
                    Name("as"), Thin, Rightarrow),
                Seq(Name("List"), Dot, Name("Pairwise"), Thin, Open, Name("fun"), Thin, Name("x1"), Thin,
                    Name("x2"), Thin, Eq, Gt, Thin, Name("x1"), Thin, Lt, Thin, Name("x2"), Close, Thin,
                    Name("bs"), Thin, Rightarrow, Thin, Open, Forall, Thin, Open, Id("z"), Thin, Colon, Thin,
                    IntegerNumbers, Close, Comma, Thin, Id("z"), Thin, InMacro, Thin, Name("as"), Thin, Iff,
                    Thin, Id("z"), Thin, InMacro, Thin, Name("bs"), Close, Thin, Rightarrow, Thin, Name("as"),
                    Thin, Eq, Thin, Name("bs"))])))),
        Proof("inter_iff", "MehrdadSixBases.Interval.inter_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("i"), Thin, Id("j"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Interval"), Close, Thin, Open, Id("x"), Thin, Colon, Thin, IntegerNumbers,
                    Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("inter"), Thin, Id("i"), Thin,
                    Id("j"), Close, Thin, Id("x"), Thin, Iff),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Id("i"), Thin,
                    Id("x"), Thin, Land, Thin, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                    Name("Holds"), Thin, Id("j"), Thin, Id("x"))])))),
        Proof("filter_points", "MehrdadSixBases.Interval.filter_points", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("i"), Thin, Id("j"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Interval"), Close, Comma),
                Seq(Name("List"), Dot, Name("filter"), Thin, Open, Name("fun"), Thin, Id("x"), Thin, Eq, Gt,
                    Thin, Name("decide"), Thin, Open, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                    Name("Holds"), Thin, Id("j"), Thin, Id("x"), Close, Close, Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("points"), Thin, Id("i"), Close,
                    Thin, Eq),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("points"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("inter"), Thin, Id("i"), Thin,
                    Id("j"), Close)])))),
        Proof("erode_iff", "MehrdadSixBases.erode_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("h"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Halfplane"), Close, Thin, Open, Id("k"), Thin, Colon, Thin, NaturalNumbers, Close,
                    Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot, Name("Point"),
                    Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Halfplane"), Dot, Name("Holds"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Dot, Name("erode"), Thin, Id("h"), Thin,
                    Cast, Id("k"), Close, Thin, Id("p"), Thin, Iff),
                Seq(Forall, Thin, Open, Id("q"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Point"), Close, Comma, Thin, Name("MehrdadSixBases"), Dot, Name("InBox"), Thin,
                    Id("k"), Thin, Id("p"), Thin, Id("q"), Thin, Rightarrow, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Halfplane"), Dot, Name("Holds"), Thin, Id("h"), Thin, Id("q"))])))),
        Proof("inner_iff", "MehrdadSixBases.inner_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("k"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Inner"), Thin, Name("hs"), Thin, Id("k"), Thin,
                    Id("p"), Thin, Iff, Thin, Forall, Thin, Open, Id("q"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma, Thin, Name("MehrdadSixBases"),
                    Dot, Name("InBox"), Thin, Id("k"), Thin, Id("p"), Thin, Id("q"), Thin, Rightarrow, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Poly"), Thin, Name("hs"), Thin, Id("q"))])))),
        Proof("inner_subset", "MehrdadSixBases.inner_subset", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("k"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Inner"), Thin, Name("hs"), Thin, Id("k"), Thin,
                    Id("p"), Thin, Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("Poly"), Thin,
                    Name("hs"), Thin, Id("p"))])))),
        Proof("clip_iff", "MehrdadSixBases.clip_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("i"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Interval"), Close, Thin, Open, Id("y"), Thin, Id("x"), Thin, Colon, Thin,
                    IntegerNumbers, Close, Thin, Open, Id("h"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Halfplane"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("clip"), Thin, Id("i"), Thin, Id("y"), Thin, Id("h"),
                    Close, Thin, Id("x"), Thin, Iff),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Id("i"), Thin,
                    Id("x"), Thin, Land, Thin, Name("MehrdadSixBases"), Dot, Name("Halfplane"), Dot,
                    Name("Holds"), Thin, Id("h"), Thin, Open, Id("x"), Comma, Thin, Id("y"), Close)])))),
        Proof("clipped_iff", "MehrdadSixBases.clipped_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("k"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("y"), Thin, Id("x"), Thin, Colon, Thin,
                    IntegerNumbers, Close, Thin, Open, Id("i"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Interval"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("clipped"), Thin, Name("hs"), Thin, Id("k"), Thin,
                    Id("y"), Thin, Id("i"), Close, Thin, Id("x"), Thin, Iff),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Id("i"), Thin,
                    Id("x"), Thin, Land, Thin, Name("MehrdadSixBases"), Dot, Name("Inner"), Thin, Name("hs"),
                    Thin, Id("k"), Thin, Open, Id("x"), Comma, Thin, Id("y"), Close)])))),
        Proof("inner_zero", "MehrdadSixBases.inner_zero", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("p"), Thin, Colon,
                    Thin, Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Inner"), Thin, Name("hs"), Thin, Num(0), Thin,
                    Id("p"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot, Name("Poly"), Thin, Name("hs"),
                    Thin, Id("p"))])))),
        Proof("inErosion_iff", "MehrdadSixBases.inErosion_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("k"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("inErosion"), Thin, Name("hs"), Thin, Id("k"), Thin,
                    Id("p"), Thin, Eq, Thin, Name("true"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Inner"), Thin, Name("hs"), Thin, Id("k"), Thin, Id("p"))])))),
        Proof("inShell_iff", "MehrdadSixBases.inShell_iff", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("n"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("inShell"), Thin, Name("hs"), Thin, Id("n"), Thin,
                    Id("p"), Thin, Eq, Thin, Name("true"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Shell"), Thin, Name("hs"), Thin, Id("n"), Thin, Id("p"))])))),
        Proof("mem_shellNeighbors", "MehrdadSixBases.mem_shellNeighbors", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), CloseBrace, Thin, OpenBrace, Id("n"),
                    Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin, OpenBrace, Id("p"), Thin, Id("q"),
                    Thin, Colon, Thin, Name("MehrdadSixBases"), Dot, Name("Point"), CloseBrace, Comma),
                Seq(Id("q"), Thin, InMacro, Thin, Name("MehrdadSixBases"), Dot, Name("shellNeighbors"), Thin,
                    Name("hs"), Thin, Id("n"), Thin, Id("p"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot,
                    Name("InBox"), Thin, Id("n"), Thin, Id("p"), Thin, Id("q"), Thin, Land, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Shell"), Thin, Name("hs"), Thin, Id("n"), Thin,
                    Id("q"))])))),
        Proof("shellNeighbors_nodup", "MehrdadSixBases.shellNeighbors_nodup", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), Close, Thin, Open, Id("n"), Thin, Colon,
                    Thin, NaturalNumbers, Close, Thin, Open, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma),
                Seq(Open, Name("MehrdadSixBases"), Dot, Name("shellNeighbors"), Thin, Name("hs"), Thin,
                    Id("n"), Thin, Id("p"), Close, Dot, Name("Nodup"))])))),
        Proof("shell_iff_latticeShell", "MehrdadSixBases.shell_iff_latticeShell", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), CloseBrace, Thin, OpenBrace, Id("K"),
                    Thin, Colon, Thin, Name("MehrdadSixBases"), Dot, Name("Point"), Thin, Rightarrow, Thin,
                    Name("Prop"), CloseBrace, Comma),
                Seq(Open, Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Point"), Close, Comma, Thin, Id("K"), Thin, Id("p"), Thin, Iff, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Poly"), Thin, Name("hs"), Thin, Id("p"), Close, Thin,
                    Rightarrow),
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("p"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot, Name("Point"), Close, Comma,
                    Thin, Name("MehrdadSixBases"), Dot, Name("LatticeShell"), Thin, Id("K"), Thin, Id("n"),
                    Thin, Id("p"), Thin, Iff, Thin, Name("MehrdadSixBases"), Dot, Name("Shell"), Thin,
                    Name("hs"), Thin, Id("n"), Thin, Id("p"))])))),
        Proof("interval_shell_count", "MehrdadSixBases.interval_shell_count", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("w"), Thin, Name("outer"), Thin, Name("inner"), Thin, Colon, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Close, Comma),
                Seq(Open, Forall, Thin, Open, Id("x"), Thin, Colon, Thin, IntegerNumbers, Close, Comma, Thin,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, Name("inner"),
                    Thin, Id("x"), Thin, Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("Interval"),
                    Dot, Name("Holds"), Thin, Name("outer"), Thin, Id("x"), Close, Thin, Rightarrow),
                Seq(Open, Name("List"), Dot, Name("filter")),
                Seq(Open, Name("fun"), Thin, Id("x"), Thin, Eq, Gt),
                Seq(Name("decide"), Thin, Open, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                    Name("Holds"), Thin, Name("outer"), Thin, Id("x"), Close, Thin, Name("boolAnd"), Thin,
                    Bang, Name("decide"), Thin, Open, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot,
                    Name("Holds"), Thin, Name("inner"), Thin, Id("x"), Close, Close),
                Seq(Open, Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("points"), Thin, Id("w"),
                    Close, Close, Dot, Name("length"), Thin, Eq),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("length"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("inter"), Thin, Id("w"), Thin,
                    Name("outer"), Close, Thin, Minus),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("length"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("inter"), Thin, Id("w"), Thin,
                    Name("inner"), Close)])))),
        Proof("neighborhoodCount_eq", "MehrdadSixBases.neighborhoodCount_eq", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), CloseBrace, Thin, OpenBrace, Id("n"),
                    Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin, OpenBrace, Name("rows"), Thin, Colon,
                    Thin, IntegerNumbers, Thin, Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("Row"),
                    CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("RowsCorrect"), Thin, Name("hs"), Thin, Id("n"), Thin,
                    Name("rows"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadSixBases"), Dot,
                    Name("Point"), Close, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("neighborhoodCount"), Thin, Id("n"), Thin,
                    Name("rows"), Thin, Id("p"), Thin, Eq, Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("shellNeighbors"), Thin, Name("hs"), Thin, Id("n"), Thin, Id("p"), Close, Dot,
                    Name("length"))])))),
        Proof("checkRow_sound", "MehrdadSixBases.checkRow_sound", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Name("hs"), Thin, Colon, Thin, Name("List"), Thin,
                    Name("MehrdadSixBases"), Dot, Name("Halfplane"), CloseBrace, Thin, OpenBrace, Id("n"),
                    Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin, OpenBrace, Name("rows"), Thin, Colon,
                    Thin, IntegerNumbers, Thin, Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("Row"),
                    CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("RowsCorrect"), Thin, Name("hs"), Thin, Id("n"), Thin,
                    Name("rows"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("checkRow"), Thin, Id("n"), Thin, Name("rows"), Thin,
                    Id("y"), Thin, Eq, Thin, Name("true"), Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("Shell"), Thin, Name("hs"), Thin, Id("n"), Thin, Open,
                    Id("x"), Comma, Thin, Id("y"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("threshold"), Thin, Id("n"), Thin, Leq, Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("shellNeighbors"), Thin, Name("hs"), Thin, Id("n"),
                    Thin, Open, Id("x"), Comma, Thin, Id("y"), Close, Close, Dot, Name("length"))])))),
        Proof("mem_directions", "MehrdadSixBases.mem_directions", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("a"), Thin, Id("b"), Thin, Colon, Thin, IntegerNumbers, Close, Comma),
                Seq(Open, Id("a"), Comma, Thin, Id("b"), Close, Thin, InMacro, Thin, Name("MehrdadSixBases"),
                    Dot, Name("directions"), Thin, Id("n"), Thin, Iff),
                Seq(Open, Num(0), Thin, Leq, Thin, Id("a"), Thin, Land, Thin, Id("a"), Thin, Leq, Thin, Cast,
                    Id("n"), Close, Thin, Land, Thin, Open, Minus, Cast, Id("n"), Thin, Leq, Thin, Id("b"),
                    Thin, Land, Thin, Id("b"), Thin, Leq, Thin, Cast, Id("n"), Close, Thin, Land, Thin, Open,
                    Num(0), Thin, Lt, Thin, Id("a"), Thin, Lor, Thin, Num(0), Thin, Lt, Thin, Id("b"), Close,
                    Thin, Land, Thin, Id("a"), Dot, Name("natAbs"), Dot, Name("gcd"), Thin, Id("b"), Dot,
                    Name("natAbs"), Thin, Eq, Thin, Num(1))])))),
        Proof("facet_bounds", "MehrdadSixBases.facet_bounds", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Id("x"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("Poly"), Thin, Open, Name("MehrdadSixBases"), Dot,
                    Name("facets"), Thin, Id("n"), Thin, Id("w"), Close, Thin, Open, Id("x"), Comma, Thin,
                    Id("y"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("Interval"), Dot, Name("Holds"), Thin, OpenBrace, Thin,
                    Name("lo"), Thin, Colon, Eq, Thin, Num(0), Comma, Thin, Name("hi"), Thin, Colon, Eq, Thin,
                    Cast, Id("w"), Thin, CloseBrace, Thin, Id("x"), Thin, Land, Thin, Name("MehrdadSixBases"),
                    Dot, Name("Interval"), Dot, Name("Holds"), Thin, OpenBrace, Thin, Name("lo"), Thin, Colon,
                    Eq, Thin, Num(0), Comma, Thin, Name("hi"), Thin, Colon, Eq, Thin, Cast, Id("w"), Thin,
                    CloseBrace, Thin, Id("y"))])))),
        Proof("rowsCorrect_of_table", "MehrdadSixBases.rowsCorrect_of_table", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Name("table"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("PackedRows"), CloseBrace, Comma),
                Seq(Open, Forall, Thin, Id("j"), Thin, Leq, Thin, Id("w"), Comma, Thin,
                    Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Thin,
                    Cast, Id("j"), Thin, Eq, Thin, Name("MehrdadSixBases"), Dot, Name("calcRow"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Id("n"), Thin, Id("w"), Close, Thin,
                    Id("n"), Thin, Id("w"), Thin, Cast, Id("j"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("RowsCorrect"), Thin, Open, Name("MehrdadSixBases"),
                    Dot, Name("facets"), Thin, Id("n"), Thin, Id("w"), Close, Thin, Id("n"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Close)])))),
        Proof("baseBound_of_table", "MehrdadSixBases.baseBound_of_table", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Name("table"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("PackedRows"), CloseBrace, Comma),
                Seq(Open, Forall, Thin, Id("j"), Thin, Leq, Thin, Id("w"), Comma, Thin,
                    Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Thin,
                    Cast, Id("j"), Thin, Eq, Thin, Name("MehrdadSixBases"), Dot, Name("calcRow"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Id("n"), Thin, Id("w"), Close, Thin,
                    Id("n"), Thin, Id("w"), Thin, Cast, Id("j"), Close, Thin, Rightarrow),
                Seq(Open, Forall, Thin, Id("j"), Thin, Leq, Thin, Id("w"), Comma, Thin,
                    Name("MehrdadSixBases"), Dot, Name("checkRow"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Close,
                    Thin, Cast, Id("j"), Thin, Eq, Thin, Name("true"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("BaseBound"), Thin, Id("n"), Thin, Id("w"))])))),
        Proof("checkRows_at", "MehrdadSixBases.checkRows_at", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Name("table"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("PackedRows"), CloseBrace, Thin, OpenBrace, Name("start"), Thin, Name("size"),
                    Thin, Id("j"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("checkRows"), Thin, Id("n"), Thin, Id("w"), Thin,
                    Name("table"), Thin, Name("start"), Thin, Name("size"), Thin, Eq, Thin, Name("true"),
                    Thin, Rightarrow),
                Seq(Name("start"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow),
                Seq(Id("j"), Thin, Lt, Thin, Name("start"), Thin, Plus, Thin, Name("size"), Thin, Rightarrow),
                Seq(Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Thin,
                    Cast, Id("j"), Thin, Eq, Thin, Name("MehrdadSixBases"), Dot, Name("calcRow"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("facets"), Thin, Id("n"), Thin, Id("w"), Close, Thin,
                    Id("n"), Thin, Id("w"), Thin, Cast, Id("j"))])))),
        Proof("checkCounts_at", "MehrdadSixBases.checkCounts_at", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("w"), Thin, Colon, Thin, NaturalNumbers,
                    CloseBrace, Thin, OpenBrace, Name("table"), Thin, Colon, Thin, Name("MehrdadSixBases"),
                    Dot, Name("PackedRows"), CloseBrace, Thin, OpenBrace, Name("start"), Thin, Name("size"),
                    Thin, Id("j"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("checkCounts"), Thin, Id("n"), Thin, Id("w"), Thin,
                    Name("table"), Thin, Name("start"), Thin, Name("size"), Thin, Eq, Thin, Name("true"),
                    Thin, Rightarrow),
                Seq(Name("start"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow, Thin, Id("j"), Thin, Lt, Thin,
                    Name("start"), Thin, Plus, Thin, Name("size"), Thin, Rightarrow, Thin,
                    Name("MehrdadSixBases"), Dot, Name("checkRow"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadSixBases"), Dot, Name("tableRow"), Thin, Id("w"), Thin, Name("table"), Close,
                    Thin, Cast, Id("j"), Thin, Eq, Thin, Name("true"))])))),
        Proof("cover", "MehrdadSixBases.cover", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("P"), Thin, Colon, Thin, NaturalNumbers, Thin, Rightarrow,
                    Thin, Name("Prop"), CloseBrace, Thin, OpenBrace, Name("lo"), Thin, Name("mid"), Thin,
                    Name("hi"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadSixBases"), Dot, Name("OnRows"), Thin, Id("P"), Thin, Name("lo"), Thin,
                    Name("mid"), Thin, Rightarrow, Thin, Name("MehrdadSixBases"), Dot, Name("OnRows"), Thin,
                    Id("P"), Thin, Name("mid"), Thin, Name("hi"), Thin, Rightarrow, Thin,
                    Name("MehrdadSixBases"), Dot, Name("OnRows"), Thin, Id("P"), Thin, Name("lo"), Thin,
                    Name("hi"))]))))
    ];
}

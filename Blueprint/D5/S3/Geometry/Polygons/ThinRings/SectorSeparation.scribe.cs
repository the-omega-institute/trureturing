using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class SectorSeparationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/SectorSeparation.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Erosion in the lower-left sector.",
        H("Erosion in the lower-left sector"),
        Blocks(
            Paragraph(Text("Write W(n) for the hull width and L_n(y) for the rounded left endpoint. Folding an integer row j "
                + "replaces it by min(j,W(n)−j). The sector starts at s(n)=corner(n)+⌊(n+1)/2⌋. For n≥7, s(n)≤y and "
                + "2y≤W(n), the corner test on a neighboring row j uses C_n(j)=max(L_n(j−n−1),L_n(j+n+1))+n+1. The "
                + "separation estimates keep the right ring interval outside the relevant windows, ensure the erosion "
                + "row is nonempty, and give the endpoint drift inequalities for the row count.")),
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
        Proof("sector_lowest_corner_nonnegative", "MehrdadFacets.sector_lowest_corner_nonnegative", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Num(0), Thin, Leq, Thin,
                Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Minus, Thin, Num(2),
                Thin, Cdot, Thin, Cast, Id("n"), Thin, Minus, Thin, Num(1))))),
        Proof("maximum_erosion_candidates", "MehrdadFacets.maximum_erosion_candidates", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Minus, Thin, Cast,
                    Id("n"), Close, Thin, Eq, Thin, Name("MehrdadFacets"), Dot, Name("diagonalFloor"), Thin,
                    Id("n"), Thin, Plus, Thin, Num(3), Thin, Cdot, Thin, Cast, Id("n"), Thin, Plus, Thin,
                    Num(4), Thin, Land),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Close, Thin, Eq, Thin,
                    Name("MehrdadFacets"), Dot, Name("diagonalFloor"), Thin, Id("n"), Thin, Plus, Thin,
                    Num(2), Thin, Cdot, Thin, Cast, Id("n"), Thin, Plus, Thin, Num(3))])))),
        Proof("folded_row_bounds", "MehrdadFacets.folded_row_bounds", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Id("j"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow),
                Seq(Id("j"), Thin, Leq, Thin, Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Name("MehrdadFacets"), Dot,
                    Name("fold"), Thin, Id("n"), Thin, Id("j"), Thin, Land),
                Seq(Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Thin, Leq, Thin,
                    Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Land, Thin, Num(2), Thin, Cdot, Thin,
                    Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Thin, Leq, Thin,
                    Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close)])))),
        Proof("neighboring_row_bounds", "MehrdadFacets.neighboring_row_bounds", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Id("z"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("z"), Thin, Rightarrow),
                Seq(Id("z"), Thin, Leq, Thin, Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("z"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"),
                    Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Id("z"), Thin, Leq),
                Seq(Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"),
                    Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Id("y"), Thin, Plus, Thin, Cast,
                    Id("n"), Thin, Plus, Thin, Num(1), Thin, Land),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Id("y"), Thin, Leq,
                    Thin, Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Id("z"), Thin,
                    Plus, Thin, Cast, Id("n"), Thin, Plus, Thin, Num(1), Thin, Land),
                Seq(Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"),
                    Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Id("z"), Thin, Plus, Thin, Cast,
                    Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Name("MehrdadFacets"), Dot,
                    Name("erosionLeft"), Thin, Id("n"), Thin, Id("z"))])))),
        Proof("erosion_antitone", "MehrdadFacets.erosion_antitone", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("s"), Thin, Id("t"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Minus, Thin, Cast,
                    Id("n"), Thin, Leq, Thin, Id("s"), Thin, Rightarrow),
                Seq(Id("s"), Thin, Leq, Thin, Id("t"), Thin, Rightarrow, Thin, Num(2), Thin, Cdot, Thin,
                    Id("t"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("erosionLeft"),
                    Thin, Id("n"), Thin, Id("t"), Thin, Leq, Thin, Name("MehrdadFacets"), Dot,
                    Name("erosionLeft"), Thin, Id("n"), Thin, Id("s"))])))),
        Proof("width_gap_int", "MehrdadFacets.width_gap_int", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Num(2), Thin, Cdot, Thin, Open,
                Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Plus,
                Thin, Cast, Id("n"), Close, Thin, Plus, Thin, Open, Num(9), Thin, Cdot, Thin, Cast, Id("n"),
                Thin, Minus, Thin, Num(4), Close, Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                Name("width"), Thin, Id("n"), Close)))),
        Proof("erosion_midpoint_bound", "MehrdadFacets.erosion_midpoint_bound", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Id("j"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow),
                Seq(Id("j"), Thin, Leq, Thin, Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Rightarrow),
                Seq(Num(0), Thin, Leq, Thin, Id("j"), Thin, Minus, Thin, Cast, Id("n"), Thin, Minus, Thin,
                    Num(1), Thin, Land),
                Seq(Id("j"), Thin, Plus, Thin, Cast, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Land),
                Seq(Num(2), Thin, Cdot, Thin, Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"),
                    Thin, Open, Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Close,
                    Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"),
                    Close)])))),
        Proof("full_separation_threshold", "MehrdadFacets.full_separation_threshold", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("w"), Thin, Colon, Thin, IntegerNumbers, Close, Comma),
                Seq(Open, Forall, Thin, Open, Id("y"), Thin, Id("j"), Thin, Colon, Thin, IntegerNumbers,
                    Close, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow),
                Seq(Id("j"), Thin, Leq, Thin, Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Id("y"), Thin,
                    Minus, Thin, Num(1), Thin, Plus, Thin, Cast, Id("n"), Thin, Plus, Thin,
                    Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Close, Thin, Leq),
                Seq(Id("w"), Close, Thin, Iff),
                Seq(Num(2), Thin, Cdot, Thin, Name("MehrdadFacets"), Dot, Name("diagonalFloor"), Thin,
                    Id("n"), Thin, Plus, Thin, Num(6), Thin, Cdot, Thin, Cast, Id("n"), Thin, Plus, Thin,
                    Num(6), Thin, Leq, Thin, Id("w"))])))),
        Proof("full_separation", "MehrdadFacets.full_separation", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Id("j"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("sectorStart"), Thin, Id("n"), Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"),
                    Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Id("y"), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("j"), Thin, Rightarrow),
                Seq(Id("j"), Thin, Leq, Thin, Id("y"), Thin, Plus, Thin, Cast, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Id("y"), Thin,
                    Minus, Thin, Num(1), Thin, Plus, Thin, Cast, Id("n"), Thin, Plus, Thin,
                    Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Close, Thin, Leq),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close)])))),
        Proof("row_at_fold", "MehrdadFacets.row_at_fold", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    Open, Id("h"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers, Close, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow, Thin, Id("y"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Id("h"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("y"), Close, Thin, Eq,
                    Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Id("h"), Thin,
                    Id("y"))])))),
        Proof("erosion_candidate_eq_corner_max", "MehrdadFacets.erosion_candidate_eq_corner_max", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("j"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("j"), Thin, Minus, Thin, Cast, Id("n"), Thin, Minus, Thin,
                    Num(1), Thin, Rightarrow),
                Seq(Id("j"), Thin, Plus, Thin, Cast, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("erosionLeft"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("fold"), Thin, Id("n"), Thin, Id("j"), Close, Thin, Eq),
                Seq(Name("max"), Thin, Open, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin,
                    Open, Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Open,
                    Id("j"), Thin, Minus, Thin, Cast, Id("n"), Thin, Minus, Thin, Num(1), Close, Close),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("diagonalLevel"), Thin, Id("n"), Close, Thin, Open,
                    Id("j"), Thin, Plus, Thin, Cast, Id("n"), Thin, Plus, Thin, Num(1), Close, Close, Thin,
                    Plus),
                Seq(Cast, Id("n"), Thin, Plus),
                Seq(Num(1))]))))
    ];
}

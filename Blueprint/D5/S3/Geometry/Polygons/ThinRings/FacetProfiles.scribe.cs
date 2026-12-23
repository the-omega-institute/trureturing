using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class FacetProfilesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rounded zonotope profiles.",
        H("Rounded zonotope profiles"),
        Blocks(
            Paragraph(Text("For each primitive upward direction d=(a,b) with |a|≤n and 1≤b≤n, its allowed height is "
                + "b⌊n/max(|a|,b)⌋ and its cost is (a+b)/b. The total allowed height is W(n). At height y, allocate "
                + "heights between zero and the respective capacities with sum y. The excess is the infimum of the "
                + "cost-weighted differences from the allocation that fills exactly the directions with a+b<0. Write "
                + "h(n)=2 corner(n)+n, where corner(n) is the height of that allocation. The left row profile is "
                + "L(n,h,y)=h−y+⌈excess(n,y)⌉.")),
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
    private static Formula RealNumbers => Seq(Mathbb, Grp(Id("R")));
    private static Formula Cast => Seq(Name("cast"), Thin);
    private static Formula Name(string value) => Seq(Mathrm, Grp(Id(value)));

    private static DocumentBlock[] ProofDeclarations() =>
    [
        Proof("mem_generators", "MehrdadFacets.mem_generators", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Iff, Thin, Minus, Cast, Id("n"), Thin, Leq, Thin, Id("d"), Dot, Num(1),
                    Thin, Land, Thin, Id("d"), Dot, Num(1), Thin, Leq, Thin, Cast, Id("n"), Thin, Land, Thin,
                    Num(1), Thin, Leq, Thin, Id("d"), Dot, Num(2), Thin, Land, Thin, Id("d"), Dot, Num(2),
                    Thin, Leq, Thin, Id("n"), Thin, Land, Thin, Id("d"), Dot, Num(1), Dot, Name("natAbs"),
                    Dot, Name("Coprime"), Thin, Id("d"), Dot, Num(2))])))),
        Proof("base_le_height", "MehrdadFacets.base_le_height", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("d"),
                Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("base"), Thin, Id("n"), Thin, Id("d"), Thin, Leq, Thin,
                Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Id("d"))))),
        Proof("base_feasible", "MehrdadFacets.base_feasible", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Cast, Open,
                Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Name("fun"), Thin,
                Id("d"), Thin, Eq, Gt, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("base"), Thin,
                Id("n"), Thin, Id("d"), Close)))),
        Proof("feasible_nonempty", "MehrdadFacets.feasible_nonempty", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Num(0), Thin,
                Leq, Thin, Id("y"), Thin, Rightarrow, Thin, Id("y"), Thin, Leq, Thin, Cast, Open,
                Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow, Thin, Open,
                Name("MehrdadFacets"), Dot, Name("values"), Thin, Id("n"), Thin, Id("y"), Close, Dot,
                Name("Nonempty"))))),
        Proof("cost_sign", "MehrdadFacets.cost_sign", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin,
                    Id("d"), Thin, Lt, Thin, Num(0), Thin, Iff, Thin, Name("MehrdadFacets"), Dot,
                    Name("southwest"), Thin, Id("d"), Close)])))),
        Proof("objective_nonneg", "MehrdadFacets.objective_nonneg", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                RealNumbers, CloseBrace, Comma, Thin, Name("MehrdadFacets"), Dot, Name("Feasible"), Thin,
                Id("n"), Thin, Id("y"), Thin, Id("w"), Thin, Rightarrow, Thin, Num(0), Thin, Leq, Thin,
                Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Id("w"))))),
        Proof("values_bddBelow", "MehrdadFacets.values_bddBelow", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("y"),
                Thin, Colon, Thin, RealNumbers, Close, Comma, Thin, Name("BddBelow"), Thin, Open,
                Name("MehrdadFacets"), Dot, Name("values"), Thin, Id("n"), Thin, Id("y"), Close)))),
        Proof("excess_nonneg", "MehrdadFacets.excess_nonneg", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Num(0), Thin,
                Leq, Thin, Id("y"), Thin, Rightarrow, Thin, Id("y"), Thin, Leq, Thin, Cast, Open,
                Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow, Thin,
                Num(0), Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin,
                Id("y"))))),
        Proof("excess_le", "MehrdadFacets.excess_le", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin,
                    Id("y"), Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"),
                    Thin, Id("w"))])))),
        Proof("corner_le_width", "MehrdadFacets.corner_le_width", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Thin, Leq, Thin,
                Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"))))),
        Proof("excess_mono_from_corner", "MehrdadFacets.excess_mono_from_corner", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("s"), Thin, Id("t"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Leq,
                    Thin, Id("s"), Thin, Rightarrow),
                Seq(Id("s"), Thin, Leq, Thin, Id("t"), Thin, Rightarrow, Thin, Id("t"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("s"), Thin, Leq,
                    Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("t"))])))),
        Proof("steep_mem", "MehrdadFacets.steep_mem", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("m"), Thin, Colon, Thin, NaturalNumbers,
                CloseBrace, Comma, Thin, Num(2), Thin, Leq, Thin, Id("m"), Thin, Rightarrow, Thin, Id("m"),
                Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("steep"),
                Thin, Id("m"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                Id("n"))))),
        Proof("steep_sw", "MehrdadFacets.steep_sw", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("m"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(2), Thin, Leq, Thin, Id("m"), Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot,
                Name("southwest"), Thin, Open, Name("MehrdadFacets"), Dot, Name("steep"), Thin, Id("m"),
                Close)))),
        Proof("steep_height", "MehrdadFacets.steep_height", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Id("m"), Thin, Colon, Thin, NaturalNumbers,
                CloseBrace, Comma, Thin, Id("m"), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Id("n"),
                Thin, Lt, Thin, Num(2), Thin, Cdot, Thin, Id("m"), Thin, Rightarrow, Thin,
                Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"),
                Dot, Name("steep"), Thin, Id("m"), Close, Thin, Eq, Thin, Id("m"), Thin, Minus, Thin, Num(1))))),
        Proof("steep_cost", "MehrdadFacets.steep_cost", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("m"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(2), Thin, Leq, Thin, Id("m"), Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot,
                Name("cost"), Thin, Open, Name("MehrdadFacets"), Dot, Name("steep"), Thin, Id("m"), Close,
                Thin, Eq, Thin, Minus, Num(1), Thin, Slash, Thin, Cast, Open, Id("m"), Thin, Minus, Thin,
                Num(1), Close)))),
        Proof("steep_bound", "MehrdadFacets.steep_bound", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Num(2), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("southwest"), Thin, Id("d"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("j"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Id("j"), Thin, Eq, Thin, Id("n"), Thin, Minus, Thin, Num(1), Thin, Lor, Thin, Id("j"),
                    Thin, Eq, Thin, Id("n"), Thin, Minus, Thin, Num(2), Thin, Rightarrow, Thin, Num(0), Thin,
                    Lt, Thin, Id("j"), Thin, Rightarrow, Thin, Open, Id("j"), Thin, Eq, Thin, Id("n"), Thin,
                    Minus, Thin, Num(2), Thin, Rightarrow, Thin, Id("d"), Thin, Neq, Thin,
                    Name("MehrdadFacets"), Dot, Name("steep"), Thin, Id("n"), Close, Thin, Rightarrow, Thin,
                    Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Leq, Thin, Minus, Num(1),
                    Thin, Slash, Thin, Cast, Id("j"))])))),
        Proof("support_bound", "MehrdadFacets.support_bound", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow),
                Seq(Forall, Thin, Id("m"), Thin, Leq, Thin, Num(0), Comma),
                Seq(Forall, Thin, Open, Id("b"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot,
                    Name("Direction"), Thin, Rightarrow, Thin, RealNumbers, Close, Comma),
                Seq(Open, Forall, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("southwest"), Thin, Id("d"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Leq, Thin, Id("m"), Thin,
                    Lor, Thin, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Minus,
                    Thin, Id("m"), Close, Thin, Cdot, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("height"), Thin, Id("n"), Thin, Id("d"), Close, Thin, Leq, Thin, Id("b"), Thin,
                    Id("d"), Close, Thin, Rightarrow),
                Seq(Open, Forall, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma, Thin, Num(0), Thin, Leq, Thin, Id("b"), Thin,
                    Id("d"), Close, Thin, Rightarrow),
                Seq(Id("m"), Thin, Cdot, Thin, Open, Id("y"), Thin, Minus, Thin, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Close, Thin, Minus,
                    Thin, Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot,
                    Name("generators"), Thin, Id("n"), Comma, Thin, Id("b"), Thin, Id("d"), Thin, Leq, Thin,
                    Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Id("w"))])))),
        Proof("allocations_below_corner", "MehrdadFacets.allocations_below_corner", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("d"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("southwest"), Thin, Id("d"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("q"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("q"), Thin, Rightarrow),
                Seq(Id("q"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("height"), Thin,
                    Id("n"), Thin, Id("d"), Close, Thin, Rightarrow),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin,
                    Name("fun"), Thin, Id("g"), Thin, Eq, Gt, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("base"), Thin, Id("n"), Thin, Id("g"), Close, Close, Thin, Rightarrow),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Open, Id("y"),
                    Thin, Minus, Thin, Id("q"), Close, Thin, Name("fun"), Thin, Id("g"), Thin, Eq, Gt, Thin,
                    Cast, Open, Name("MehrdadFacets"), Dot, Name("base"), Thin, Id("n"), Thin, Id("g"), Close,
                    Thin, Minus, Thin, Name("if"), Thin, Id("g"), Thin, Eq, Thin, Id("d"), Thin, Name("then"),
                    Thin, Id("q"), Thin, Name("else"), Thin, Num(0), Close, Thin, Land),
                Seq(Open, Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Name("fun"),
                    Thin, Id("g"), Thin, Eq, Gt, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("base"),
                    Thin, Id("n"), Thin, Id("g"), Close, Thin, Minus, Thin, Name("if"), Thin, Id("g"), Thin,
                    Eq, Thin, Id("d"), Thin, Name("then"), Thin, Id("q"), Thin, Name("else"), Thin, Num(0),
                    Close, Thin, Eq),
                Seq(Minus, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Id("d"), Thin, Cdot, Thin,
                    Id("q"), Close)])))),
        Proof("first_support", "MehrdadFacets.first_support", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow, Thin, Id("y"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close,
                    Thin, Minus, Thin, Id("y"), Close, Thin, Slash, Thin, Cast, Open, Id("n"), Thin, Minus,
                    Thin, Num(1), Close, Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin,
                    Id("n"), Thin, Id("y"))])))),
        Proof("excess_first_edge", "MehrdadFacets.excess_first_edge", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Forall, Thin, OpenBrace,
                    Id("q"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma, Thin, Num(0), Thin, Leq, Thin,
                    Id("q"), Thin, Rightarrow, Thin, Id("q"), Thin, Leq, Thin, Cast, Open, Id("n"), Thin,
                    Minus, Thin, Num(1), Close, Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot,
                    Name("excess"), Thin, Id("n"), Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("corner"), Thin, Id("n"), Close, Thin, Minus, Thin, Id("q"), Close, Thin, Eq, Thin,
                    Id("q"), Thin, Slash, Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1), Close)])))),
        Proof("second_support", "MehrdadFacets.second_support", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow),
                Seq(Num(1), Thin, Plus, Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"),
                    Thin, Id("n"), Close, Thin, Minus, Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1),
                    Close, Thin, Minus, Thin, Id("y"), Close, Thin, Slash, Thin, Cast, Open, Id("n"), Thin,
                    Minus, Thin, Num(2), Close, Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("excess"),
                    Thin, Id("n"), Thin, Id("y"))])))),
        Proof("excess_second_edge", "MehrdadFacets.excess_second_edge", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("q"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("q"), Thin, Rightarrow, Thin, Id("q"), Thin, Leq, Thin, Cast,
                    Open, Id("n"), Thin, Minus, Thin, Num(2), Close, Thin, Rightarrow, Thin,
                    Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Open, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Minus, Thin, Cast,
                    Open, Id("n"), Thin, Minus, Thin, Num(1), Close, Thin, Minus, Thin, Id("q"), Close, Thin,
                    Eq, Thin, Num(1), Thin, Plus, Thin, Id("q"), Thin, Slash, Thin, Cast, Open, Id("n"), Thin,
                    Minus, Thin, Num(2), Close)])))),
        Proof("row_slope", "MehrdadFacets.row_slope", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("h"), Thin, Id("s"), Thin, Id("t"), Thin, Colon, Thin,
                    IntegerNumbers, Close, Comma),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Minus,
                    Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1), Close, Thin, Leq, Thin, Id("s"),
                    Thin, Rightarrow),
                Seq(Id("s"), Thin, Leq, Thin, Id("t"), Thin, Rightarrow, Thin, Id("t"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Id("h"), Thin,
                    Id("s"), Thin, Minus, Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin,
                    Id("h"), Thin, Id("t"), Thin, Leq, Thin, Id("t"), Thin, Minus, Thin, Id("s"), Thin, Plus,
                    Thin, Num(1))])))),
        Proof("mirror_mem", "MehrdadFacets.mirror_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("mirror"), Thin,
                    Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"))])))),
        Proof("mirror_height", "MehrdadFacets.mirror_height", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open, Id("d"),
                Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Close, Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Open, Name("MehrdadFacets"),
                Dot, Name("mirror"), Thin, Id("d"), Close, Thin, Eq, Thin, Name("MehrdadFacets"), Dot,
                Name("height"), Thin, Id("n"), Thin, Id("d"))))),
        Proof("sum_mirror_real", "MehrdadFacets.sum_mirror_real", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Thin, Open,
                    Id("f"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin,
                    Rightarrow, Thin, RealNumbers, Close, Comma),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"),
                    Thin, Id("n"), Comma, Thin, Id("f"), Thin, Open, Name("MehrdadFacets"), Dot,
                    Name("mirror"), Thin, Id("d"), Close, Thin, Eq, Thin, Sum, Thin, Id("d"), Thin, InMacro,
                    Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin, Id("n"), Comma, Thin, Id("f"),
                    Thin, Id("d"))])))),
        Proof("mirror_cost", "MehrdadFacets.mirror_cost", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("generators"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("cost"), Thin, Open,
                    Name("MehrdadFacets"), Dot, Name("mirror"), Thin, Id("d"), Close, Thin, Minus, Thin,
                    Num(1), Thin, Eq, Thin, Minus, Open, Name("MehrdadFacets"), Dot, Name("cost"), Thin,
                    Id("d"), Thin, Minus, Thin, Num(1), Close)])))),
        Proof("objective_reflect", "MehrdadFacets.objective_reflect", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Thin, OpenBrace, Id("w"),
                    Thin, Colon, Thin, Name("MehrdadFacets"), Dot, Name("Direction"), Thin, Rightarrow, Thin,
                    RealNumbers, CloseBrace, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Id("y"), Thin, Id("w"),
                    Thin, Rightarrow),
                Seq(Exists, Thin, Id("u"), Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("Feasible"), Thin, Id("n"), Thin, Open, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Minus, Thin,
                    Id("y"), Close, Thin, Id("u"), Thin, Land),
                Seq(Name("MehrdadFacets"), Dot, Name("objective"), Thin, Id("n"), Thin, Id("u"), Thin, Minus,
                    Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close,
                    Thin, Minus, Thin, Id("y"), Close, Thin, Eq, Thin, Name("MehrdadFacets"), Dot,
                    Name("objective"), Thin, Id("n"), Thin, Id("w"), Thin, Minus, Thin, Id("y"))])))),
        Proof("excess_reflect_le", "MehrdadFacets.excess_reflect_le", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("y"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow),
                Seq(Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Open, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Minus, Thin,
                    Id("y"), Close, Thin, Minus, Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("width"), Thin, Id("n"), Close, Thin, Minus, Thin, Id("y"), Close, Thin, Leq),
                Seq(Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("y"), Thin, Minus,
                    Thin, Id("y"))])))),
        Proof("row_reflect", "MehrdadFacets.row_reflect", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    Open, Id("h"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers, Close, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("y"), Thin, Rightarrow),
                Seq(Id("y"), Thin, Leq, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin,
                    Id("n"), Close, Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin,
                    Id("n"), Thin, Id("h"), Thin, Open, Cast, Open, Name("MehrdadFacets"), Dot, Name("width"),
                    Thin, Id("n"), Close, Thin, Minus, Thin, Id("y"), Close, Thin, Eq, Thin,
                    Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Id("h"), Thin, Id("y"))])))),
        Proof("sum_negative_eq_positive", "MehrdadFacets.sum_negative_eq_positive", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("negative"),
                    Thin, Id("n"), Comma, Thin, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"),
                    Thin, Id("d"), Thin, Eq),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("positive"),
                    Thin, Id("n"), Comma, Thin, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"),
                    Thin, Id("d"))])))),
        Proof("width_partition", "MehrdadFacets.width_partition", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Thin, Eq),
                Seq(Num(2), Thin, Cdot, Thin, Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"),
                    Dot, Name("negative"), Thin, Id("n"), Comma, Thin, Name("MehrdadFacets"), Dot,
                    Name("height"), Thin, Id("n"), Thin, Id("d"), Thin, Plus),
                Seq(Sum, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("vertical"),
                    Thin, Id("n"), Comma, Thin, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"),
                    Thin, Id("d"))])))),
        Proof("sum_sw", "MehrdadFacets.sum_sw", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Sum, Thin,
                Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("downwardToDiagonal"), Thin,
                Id("n"), Comma, Thin, Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin,
                Id("d"), Thin, Eq, Thin, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"))))),
        Proof("diagonalAndShallow_mem", "MehrdadFacets.diagonalAndShallow_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadFacets"), Dot,
                    Name("Direction"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadFacets"), Dot, Name("diagonalAndShallow"),
                    Thin, Id("n"), Thin, Rightarrow, Thin, Id("d"), Thin, InMacro, Thin,
                    Name("MehrdadFacets"), Dot, Name("negative"), Thin, Id("n"), Thin, Land, Thin, Neg,
                    Name("MehrdadFacets"), Dot, Name("southwest"), Thin, Id("d"))])))),
        Proof("sum_diagonalAndShallow", "MehrdadFacets.sum_diagonalAndShallow", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Sum, Thin, Id("d"), Thin, InMacro,
                Thin, Name("MehrdadFacets"), Dot, Name("diagonalAndShallow"), Thin, Id("n"), Comma, Thin,
                Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Id("d"), Thin, Eq, Thin,
                Id("n"), Thin, Plus, Thin, Num(2), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2), Thin,
                Cdot, Thin, Open, Id("n"), Thin, Minus, Thin, Num(1), Close)))),
        Proof("midpoint_gap", "MehrdadFacets.midpoint_gap", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow, Thin, Num(2), Thin, Cdot, Thin, Open,
                Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Thin, Plus, Thin, Id("n"), Close,
                Thin, Plus, Thin, Open, Num(9), Thin, Cdot, Thin, Id("n"), Thin, Minus, Thin, Num(4), Close,
                Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"))))),
        Proof("half_width_available", "MehrdadFacets.half_width_available", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Leq,
                    Thin, Num(2), Thin, Cdot, Thin, Sum, Thin, Id("d"), Thin, InMacro, Thin,
                    Name("MehrdadFacets"), Dot, Name("generators"), Thin, Id("n"), Comma, Thin, Name("if"),
                    Thin, Id("d"), Dot, Num(1), Thin, Leq, Thin, Num(0), Thin, Name("then"), Thin, Cast, Open,
                    Name("MehrdadFacets"), Dot, Name("height"), Thin, Id("n"), Thin, Id("d"), Close, Thin,
                    Name("else"), Thin, Num(0))])))),
        Proof("left_antitone", "MehrdadFacets.left_antitone", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("s"), Thin, Id("t"), Thin, Colon, Thin, RealNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("s"), Thin, Rightarrow, Thin, Id("s"), Thin, Leq, Thin,
                    Id("t"), Thin, Rightarrow, Thin, Num(2), Thin, Cdot, Thin, Id("t"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin, Id("n"), Thin, Id("t"), Thin,
                    Minus, Thin, Id("t"), Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("excess"), Thin,
                    Id("n"), Thin, Id("s"), Thin, Minus, Thin, Id("s"))])))),
        Proof("row_antitone", "MehrdadFacets.row_antitone", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    Open, Id("h"), Thin, Colon, Thin, IntegerNumbers, Close, Thin, OpenBrace, Id("s"), Thin,
                    Id("t"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("s"), Thin, Rightarrow, Thin, Id("s"), Thin, Leq, Thin,
                    Id("t"), Thin, Rightarrow, Thin, Num(2), Thin, Cdot, Thin, Id("t"), Thin, Leq, Thin, Cast,
                    Open, Name("MehrdadFacets"), Dot, Name("width"), Thin, Id("n"), Close, Thin, Rightarrow,
                    Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin, Id("h"), Thin,
                    Id("t"), Thin, Leq, Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin,
                    Id("h"), Thin, Id("s"))])))),
        Proof("row_below_diagonal", "MehrdadFacets.row_below_diagonal", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("h"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers, Close,
                    Comma),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Minus,
                    Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1), Close, Thin, Leq, Thin, Id("y"),
                    Thin, Rightarrow, Thin, Id("y"), Thin, Lt, Thin, Cast, Open, Name("MehrdadFacets"), Dot,
                    Name("corner"), Thin, Id("n"), Close, Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot,
                    Name("row"), Thin, Id("n"), Thin, Id("h"), Thin, Id("y"), Thin, Eq, Thin, Id("h"), Thin,
                    Minus, Thin, Id("y"), Thin, Plus, Thin, Num(1))])))),
        Proof("row_two_edges_below", "MehrdadFacets.row_two_edges_below", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma),
                Seq(Num(7), Thin, Leq, Thin, Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, Open, Id("h"), Thin, Id("y"), Thin, Colon, Thin, IntegerNumbers, Close,
                    Comma),
                Seq(Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin, Id("n"), Close, Thin, Minus,
                    Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1), Close, Thin, Minus, Thin, Cast,
                    Open, Id("n"), Thin, Minus, Thin, Num(2), Close, Thin, Leq, Thin, Id("y"), Thin,
                    Rightarrow),
                Seq(Id("y"), Thin, Lt, Thin, Cast, Open, Name("MehrdadFacets"), Dot, Name("corner"), Thin,
                    Id("n"), Close, Thin, Minus, Thin, Cast, Open, Id("n"), Thin, Minus, Thin, Num(1), Close,
                    Thin, Rightarrow, Thin, Name("MehrdadFacets"), Dot, Name("row"), Thin, Id("n"), Thin,
                    Id("h"), Thin, Id("y"), Thin, Eq, Thin, Id("h"), Thin, Minus, Thin, Id("y"), Thin, Plus,
                    Thin, Num(2))]))))
    ];
}

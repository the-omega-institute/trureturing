using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.ThinRings;

internal sealed class VertexCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/ThinRings/VertexCounts.";
    private static Formula Id(string name) => FormulaDsl.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Neighborhoods at lattice vertices.",
        H("Neighborhoods at lattice vertices"),
        Blocks(
            Paragraph(Text("Write H_n for the normalized hull, R_n for the radius-(n+1) erosion ring, N_n(p) for the number of "
                + "sites of R_n in the closed radius-n lattice box about p, and J_n(p) for the count in the same box "
                + "using all hull sites. Both counts include the center when it belongs to the counted set. Put "
                + "Q(n)=2n²+2n+1 and E_n=extremePoints ℝ H_n.")),
            Describe.Lean(DescribeId.Create("vertexcounts-vertex-counts"),
                DeclarationHandle.Create(Module + "vertex_counts"),
                H("Both closed counts at an extreme site"),
                StatementSource.FromAuthor(Disp(All("n", Natural, All("p", Lattice, ImpliesFrom(Extreme, Binary(Binary(Apply("N", N, P), Eq, Threshold), Land, Binary(Apply("J", N, P), Eq, Threshold))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A zonotope extreme point uses endpoints of the generator segments, giving an integral "
                      + "representation. This representation supplies the lower bound. Extremality excludes simultaneous "
                      + "opposite neighbors, giving the upper bound in the hull. It also ensures the hull and ring neighbor "
                      + "sets coincide at that center."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("vertexcounts-vertex-mem-ring"),
                DeclarationHandle.Create(Module + "vertex_mem_ring"),
                H("An extreme lattice site belongs to the ring"),
                StatementSource.FromAuthor(Disp(All("n", Natural, All("p", Lattice, ImpliesFrom(Extreme, Member(P, Ring(N))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The center is a hull neighbor of itself. At an extreme site the neighbor sets agree, so the center "
                      + "belongs to the ring."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("vertexcounts-exists-lattice-vertex"),
                DeclarationHandle.Create(Module + "exists_lattice_vertex"),
                H("A lattice extreme point exists at every radius"),
                StatementSource.FromAuthor(Disp(All("n", Natural, Some("p", Lattice, Extreme)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The hull is the convex hull of the finite sums of its generator endpoints, translated by the "
                      + "normalization vector. Compactness and nonemptiness give an extreme point, and the endpoint "
                      + "representation makes it integral."))),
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
    private static Formula Lattice => Binary(new Formula.Integers(), Times, new Formula.Integers());
    private static Formula Extreme => Member(Apply("embed", P), Apply("E", N));
    private static Formula Ring(Formula n) => Apply("R", n);
    private static Formula Threshold => Apply("Q", N);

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
        Proof("embed_add", "MehrdadThinRing.embed_add", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("a"), Thin, Id("b"), Thin, Colon, Thin, Name("MehrdadThinRing"),
                    Dot, Name("LatticePoint"), Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Id("a"), Thin, Plus, Thin,
                    Id("b"), Close, Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin,
                    Id("a"), Thin, Plus, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("b"))])))),
        Proof("embed_sum", "MehrdadThinRing.embed_sum", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, Open, Id("s"), Thin, Colon, Thin, Name("Finset"), Thin,
                    Name("MehrdadThinRing"), Dot, Name("LatticePoint"), Close, Thin, Open, Id("f"), Thin,
                    Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"), Thin, Rightarrow, Thin,
                    Name("MehrdadThinRing"), Dot, Name("LatticePoint"), Close, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open, Sum, Thin, Id("d"), Thin,
                    InMacro, Thin, Id("s"), Comma, Thin, Id("f"), Thin, Id("d"), Close, Thin, Eq, Thin, Sum,
                    Thin, Id("d"), Thin, InMacro, Thin, Id("s"), Comma, Thin, Name("MehrdadThinRing"), Dot,
                    Name("embed"), Thin, Open, Id("f"), Thin, Id("d"), Close)])))),
        Proof("integralRepresentation_mem_hull", "MehrdadThinRing.integralRepresentation_mem_hull", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("IntegralRepresentation"), Thin, Id("n"), Thin,
                    Id("p"), Thin, Rightarrow, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin,
                    Id("p"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"))])))),
        Proof("mem_directions", "MehrdadThinRing.mem_directions", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Iff),
                Seq(Open, Num(0), Thin, Leq, Thin, Id("d"), Dot, Num(1), Thin, Land, Thin, Id("d"), Dot,
                    Num(1), Thin, Leq, Thin, Cast, Id("n"), Close, Thin, Land, Thin, Open, Minus, Cast,
                    Id("n"), Thin, Leq, Thin, Id("d"), Dot, Num(2), Thin, Land, Thin, Id("d"), Dot, Num(2),
                    Thin, Leq, Thin, Cast, Id("n"), Close, Thin, Land, Thin, Open, Num(0), Thin, Lt, Thin,
                    Id("d"), Dot, Num(1), Thin, Lor, Thin, Num(0), Thin, Lt, Thin, Id("d"), Dot, Num(2),
                    Close, Thin, Land, Thin, Id("d"), Dot, Num(1), Dot, Name("natAbs"), Dot, Name("Coprime"),
                    Thin, Id("d"), Dot, Num(2), Dot, Name("natAbs"))])))),
        Proof("box_mem", "MehrdadThinRing.box_mem", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Id("q"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                    Name("LatticePoint"), CloseBrace, Comma),
                Seq(Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("n"),
                    Thin, Id("p"), Thin, Iff, Thin, Open, Id("p"), Dot, Num(1), Thin, Minus, Thin, Cast,
                    Id("n"), Thin, Leq, Thin, Id("q"), Dot, Num(1), Thin, Land, Thin, Id("q"), Dot, Num(1),
                    Thin, Leq, Thin, Id("p"), Dot, Num(1), Thin, Plus, Thin, Cast, Id("n"), Close, Thin, Land,
                    Thin, Id("p"), Dot, Num(2), Thin, Minus, Thin, Cast, Id("n"), Thin, Leq, Thin, Id("q"),
                    Dot, Num(2), Thin, Land, Thin, Id("q"), Dot, Num(2), Thin, Leq, Thin, Id("p"), Dot,
                    Num(2), Thin, Plus, Thin, Cast, Id("n"))])))),
        Proof("mem_halfOffsets", "MehrdadThinRing.mem_halfOffsets", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("u"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Id("u"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("halfOffsets"), Thin,
                    Id("n"), Thin, Iff, Thin, Id("u"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("box"), Thin, Id("n"), Thin, Num(0), Thin, Land, Thin, Open, Num(0), Thin, Lt, Thin,
                    Id("u"), Dot, Num(1), Thin, Lor, Thin, Id("u"), Dot, Num(1), Thin, Eq, Thin, Num(0), Thin,
                    Land, Thin, Num(0), Thin, Lt, Thin, Id("u"), Dot, Num(2), Close)])))),
        Proof("halfOffsets_card", "MehrdadThinRing.halfOffsets_card", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Open,
                Name("MehrdadThinRing"), Dot, Name("halfOffsets"), Thin, Id("n"), Close, Dot, Name("card"),
                Thin, Eq, Thin, Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus,
                Thin, Num(2), Thin, Cdot, Thin, Id("n"))))),
        Proof("decompose_halfOffset", "MehrdadThinRing.decompose_halfOffset", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("u"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Id("u"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("halfOffsets"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Exists, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("directions"), Thin, Id("n"), Comma, Thin, Exists, Thin, Id("k"), Comma, Thin,
                    Num(0), Thin, Lt, Thin, Id("k"), Thin, Land, Thin, Id("k"), Thin, Leq, Thin,
                    Name("MehrdadThinRing"), Dot, Name("capacity"), Thin, Id("n"), Thin, Id("d"), Thin, Land,
                    Thin, Id("u"), Thin, Eq, Thin, Cast, Id("k"), Thin, Cdot, Thin, Id("d"))])))),
        Proof("scaled_mem_box", "MehrdadThinRing.scaled_mem_box", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("k"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma,
                    Thin, Id("k"), Dot, Name("natAbs"), Thin, Leq, Thin, Name("MehrdadThinRing"), Dot,
                    Name("capacity"), Thin, Id("n"), Thin, Id("d"), Thin, Rightarrow, Thin, Id("k"), Thin,
                    Cdot, Thin, Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("box"), Thin,
                    Id("n"), Thin, Num(0))])))),
        Proof("scaled_injective", "MehrdadThinRing.scaled_injective", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("d"), Thin, Id("e"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                    Name("LatticePoint"), CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Id("e"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow, Thin, Forall, Thin, OpenBrace, Id("k"), Thin, Id("l"), Thin,
                    Colon, Thin, IntegerNumbers, CloseBrace, Comma, Thin, Id("k"), Thin, Neq, Thin, Num(0),
                    Thin, Rightarrow, Thin, Id("l"), Thin, Neq, Thin, Num(0), Thin, Rightarrow, Thin, Id("k"),
                    Thin, Cdot, Thin, Id("d"), Thin, Eq, Thin, Id("l"), Thin, Cdot, Thin, Id("e"), Thin,
                    Rightarrow, Thin, Id("d"), Thin, Eq, Thin, Id("e"), Thin, Land, Thin, Id("k"), Thin, Eq,
                    Thin, Id("l"))])))),
        Proof("integralRepresentation_add_offset", "MehrdadThinRing.integralRepresentation_add_offset", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Id("d"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                    Name("LatticePoint"), CloseBrace, Thin, OpenBrace, Id("c"), Thin, Colon, Thin,
                    Name("MehrdadThinRing"), Dot, Name("LatticePoint"), Thin, Rightarrow, Thin,
                    IntegerNumbers, CloseBrace, Comma),
                Seq(Id("d"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("directions"), Thin,
                    Id("n"), Thin, Rightarrow),
                Seq(Open, Forall, Thin, Id("j"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("directions"), Thin, Id("n"), Comma, Thin, Num(0), Thin, Leq, Thin, Id("c"), Thin,
                    Id("j"), Thin, Land, Thin, Id("c"), Thin, Id("j"), Thin, Leq, Thin, Cast, Open,
                    Name("MehrdadThinRing"), Dot, Name("capacity"), Thin, Id("n"), Thin, Id("j"), Close,
                    Close, Thin, Rightarrow),
                Seq(Id("p"), Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("origin"), Thin, Id("n"),
                    Thin, Plus, Thin, Sum, Thin, Id("j"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("directions"), Thin, Id("n"), Comma, Thin, Id("c"), Thin, Id("j"), Thin, Cdot, Thin,
                    Id("j"), Thin, Rightarrow),
                Seq(Forall, Thin, OpenBrace, Id("k"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("c"), Thin, Id("d"), Thin, Plus, Thin, Id("k"), Thin, Land,
                    Thin, Id("c"), Thin, Id("d"), Thin, Plus, Thin, Id("k"), Thin, Leq, Thin, Cast, Open,
                    Name("MehrdadThinRing"), Dot, Name("capacity"), Thin, Id("n"), Thin, Id("d"), Close, Thin,
                    Rightarrow),
                Seq(Name("MehrdadThinRing"), Dot, Name("IntegralRepresentation"), Thin, Id("n"), Thin, Open,
                    Id("p"), Thin, Plus, Thin, Id("k"), Thin, Cdot, Thin, Id("d"), Close)])))),
        Proof("coefficientMove_bounds", "MehrdadThinRing.coefficientMove_bounds", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("c"), Thin, Id("m"), Thin, Colon, Thin, IntegerNumbers,
                    CloseBrace, Thin, OpenBrace, Id("k"), Thin, Colon, Thin, NaturalNumbers, CloseBrace,
                    Comma),
                Seq(Num(0), Thin, Leq, Thin, Id("c"), Thin, Land, Thin, Id("c"), Thin, Leq, Thin, Id("m"),
                    Thin, Rightarrow),
                Seq(Num(0), Thin, Lt, Thin, Id("k"), Thin, Rightarrow),
                Seq(Cast, Id("k"), Thin, Leq, Thin, Id("m"), Thin, Rightarrow),
                Seq(Open, Num(0), Thin, Leq, Thin, Id("c"), Thin, Plus, Thin, Name("MehrdadThinRing"), Dot,
                    Name("coefficientMove"), Thin, Id("c"), Thin, Id("k"), Thin, Land, Thin, Id("c"), Thin,
                    Plus, Thin, Name("MehrdadThinRing"), Dot, Name("coefficientMove"), Thin, Id("c"), Thin,
                    Id("k"), Thin, Leq, Thin, Id("m"), Close, Thin, Land),
                Seq(Cast, Open, Name("MehrdadThinRing"), Dot, Name("coefficientMove"), Thin, Id("c"), Thin,
                    Id("k"), Close, Dot, Name("natAbs"), Thin, Leq, Thin, Id("m"), Thin, Land, Thin,
                    Name("MehrdadThinRing"), Dot, Name("coefficientMove"), Thin, Id("c"), Thin, Id("k"), Thin,
                    Neq, Thin, Num(0))])))),
        Proof("coefficientMove_inj", "MehrdadThinRing.coefficientMove_inj", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("c"), Thin, Colon, Thin, IntegerNumbers, CloseBrace, Thin,
                OpenBrace, Id("k"), Thin, Id("l"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Comma, Thin,
                Num(0), Thin, Lt, Thin, Id("k"), Thin, Rightarrow, Thin, Num(0), Thin, Lt, Thin, Id("l"),
                Thin, Rightarrow, Thin, Name("MehrdadThinRing"), Dot, Name("coefficientMove"), Thin, Id("c"),
                Thin, Id("k"), Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("coefficientMove"), Thin,
                Id("c"), Thin, Id("l"), Thin, Rightarrow, Thin, Id("k"), Thin, Eq, Thin, Id("l"))))),
        Proof("translate_box", "MehrdadThinRing.translate_box", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                OpenBrace, Id("p"), Thin, Id("u"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                Name("LatticePoint"), CloseBrace, Comma, Thin, Id("u"), Thin, InMacro, Thin,
                Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("n"), Thin, Num(0), Thin, Rightarrow,
                Thin, Id("p"), Thin, Plus, Thin, Id("u"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                Name("box"), Thin, Id("n"), Thin, Id("p"))))),
        Proof("hullNeighbors_lower_of_integralRepresentation", "MehrdadThinRing.hullNeighbors_lower_of_integralRepresentation", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("IntegralRepresentation"), Thin, Id("n"), Thin,
                    Id("p"), Thin, Rightarrow),
                Seq(Num(2), Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1), Thin, Leq, Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("hullNeighbors"), Thin, Open, Name("MehrdadThinRing"),
                    Dot, Name("hull"), Thin, Id("n"), Close, Thin, Id("n"), Thin, Id("p"), Close, Dot,
                    Name("card"))])))),
        Proof("embed_injective", "MehrdadThinRing.embed_injective", StatementSource.FromAuthor(Disp(
            Seq(Name("Function"), Dot, Name("Injective"), Thin, Name("MehrdadThinRing"), Dot, Name("embed"))))),
        Proof("convexHull_endpointSum", "MehrdadThinRing.convexHull_endpointSum", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("n"), Thin, Colon, Thin, NaturalNumbers, Close, Comma, Thin, Open,
                Name("convexHull"), Thin, RealNumbers, Close, Thin, Open, Name("MehrdadThinRing"), Dot,
                Name("endpointSum"), Thin, Id("n"), Close, Thin, Eq, Thin, Name("MehrdadThinRing"), Dot,
                Name("hull"), Thin, Id("n"))))),
        Proof("vertex_integralRepresentation", "MehrdadThinRing.vertex_integralRepresentation", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("z"), Thin, Colon, Thin, RealNumbers, Thin, Times, Thin, RealNumbers,
                    CloseBrace, Comma),
                Seq(Id("z"), Thin, InMacro, Thin, Name("Set"), Dot, Name("extremePoints"), Thin, RealNumbers,
                    Thin, Open, Name("MehrdadThinRing"), Dot, Name("hull"), Thin, Id("n"), Close, Thin,
                    Rightarrow),
                Seq(Exists, Thin, Id("p"), Comma, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin,
                    Id("p"), Thin, Eq, Thin, Id("z"), Thin, Land, Thin, Name("MehrdadThinRing"), Dot,
                    Name("IntegralRepresentation"), Thin, Id("n"), Thin, Id("p"))])))),
        Proof("opposite_involutive", "MehrdadThinRing.opposite_involutive", StatementSource.FromAuthor(Disp(
            Seq(Forall, Thin, Open, Id("p"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                Name("LatticePoint"), Close, Comma, Thin, Name("Function"), Dot, Name("Involutive"), Thin,
                Open, Name("MehrdadThinRing"), Dot, Name("opposite"), Thin, Id("p"), Close)))),
        Proof("opposite_mem_box", "MehrdadThinRing.opposite_mem_box", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("n"), Thin, Colon, Thin, NaturalNumbers, CloseBrace, Thin,
                    OpenBrace, Id("p"), Thin, Id("q"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot,
                    Name("LatticePoint"), CloseBrace, Comma),
                Seq(Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot, Name("box"), Thin, Id("n"),
                    Thin, Id("p"), Thin, Rightarrow, Thin, Name("MehrdadThinRing"), Dot, Name("opposite"),
                    Thin, Id("p"), Thin, Id("q"), Thin, InMacro, Thin, Name("MehrdadThinRing"), Dot,
                    Name("box"), Thin, Id("n"), Thin, Id("p"))])))),
        Proof("extreme_opposite", "MehrdadThinRing.extreme_opposite", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("K"), Thin, Colon, Thin, Name("Set"), Thin, Open, RealNumbers,
                    Thin, Times, Thin, RealNumbers, Close, CloseBrace, Thin, OpenBrace, Id("p"), Thin,
                    Id("q"), Thin, Colon, Thin, Name("MehrdadThinRing"), Dot, Name("LatticePoint"),
                    CloseBrace, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("p"), Thin, InMacro, Thin,
                    Name("Set"), Dot, Name("extremePoints"), Thin, RealNumbers, Thin, Id("K"), Thin,
                    Rightarrow),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("q"), Thin, InMacro, Thin, Id("K"),
                    Thin, Rightarrow, Thin, Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Open,
                    Name("MehrdadThinRing"), Dot, Name("opposite"), Thin, Id("p"), Thin, Id("q"), Close, Thin,
                    InMacro, Thin, Id("K"), Thin, Rightarrow, Thin, Id("q"), Thin, Eq, Thin, Id("p"))])))),
        Proof("extreme_hullNeighbors_upper", "MehrdadThinRing.extreme_hullNeighbors_upper", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("K"), Thin, Colon, Thin, Name("Set"), Thin, Open, RealNumbers,
                    Thin, Times, Thin, RealNumbers, Close, CloseBrace, Thin, OpenBrace, Id("n"), Thin, Colon,
                    Thin, NaturalNumbers, CloseBrace, Thin, OpenBrace, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadThinRing"), Dot, Name("LatticePoint"), CloseBrace, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("p"), Thin, InMacro, Thin,
                    Name("Set"), Dot, Name("extremePoints"), Thin, RealNumbers, Thin, Id("K"), Thin,
                    Rightarrow, Thin, Open, Name("MehrdadThinRing"), Dot, Name("hullNeighbors"), Thin,
                    Id("K"), Thin, Id("n"), Thin, Id("p"), Close, Dot, Name("card"), Thin, Leq, Thin, Num(2),
                    Thin, Cdot, Thin, Id("n"), Thin, Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(2), Thin,
                    Cdot, Thin, Id("n"), Thin, Plus, Thin, Num(1))])))),
        Proof("extreme_neighbors_eq_hullNeighbors", "MehrdadThinRing.extreme_neighbors_eq_hullNeighbors", StatementSource.FromAuthor(Disp(
            new Formula.Aligned([
                Seq(Forall, Thin, OpenBrace, Id("K"), Thin, Colon, Thin, Name("Set"), Thin, Open, RealNumbers,
                    Thin, Times, Thin, RealNumbers, Close, CloseBrace, Thin, OpenBrace, Id("n"), Thin, Colon,
                    Thin, NaturalNumbers, CloseBrace, Thin, OpenBrace, Id("p"), Thin, Colon, Thin,
                    Name("MehrdadThinRing"), Dot, Name("LatticePoint"), CloseBrace, Comma),
                Seq(Name("MehrdadThinRing"), Dot, Name("embed"), Thin, Id("p"), Thin, InMacro, Thin,
                    Name("Set"), Dot, Name("extremePoints"), Thin, RealNumbers, Thin, Id("K"), Thin,
                    Rightarrow),
                Seq(Name("MehrdadThinRing"), Dot, Name("neighbors"), Thin, Id("K"), Thin, Id("n"), Thin,
                    Id("p"), Thin, Eq, Thin, Name("MehrdadThinRing"), Dot, Name("hullNeighbors"), Thin,
                    Id("K"), Thin, Id("n"), Thin, Id("p"))]))))
    ];
}

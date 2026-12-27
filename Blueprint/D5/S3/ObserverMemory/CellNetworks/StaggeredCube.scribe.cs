using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class StaggeredCubeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/StaggeredCube.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a cube of eight cells, coupled by two different transpositions and one rotation, exactly one "
        + "symmetry sends a given cell and axis to a given cell and axis. The axes can be turned in place, "
        + "but not by the same rotation at all cells.",
        H("A cube whose axes turn in opposite directions"),
        Blocks(
            Paragraph(
                Text("A cell has three axes, numbered by "),
                M(Mathbb, Grp(F.Id("Z")), Slash, D(3)),
                Text(", and in a network every cell reads the public words of its neighbours, each through a "
                    + "permutation of the axes. The public word of a cell is the word that it shows to its "
                    + "neighbours. A relabelling moves the cells and permutes the axes at every cell. By "),
                Ref("D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff"),
                Text(" it is a symmetry exactly if it turns the axes cyclically, preserves the graph and "
                    + "carries every coupling to the coupling of the image pair. The group of all "
                    + "relabellings of a set "),
                M(F.Id("V")),
                Text(" of cells is written "),
                M(Op("Rel"), Underscore, Grp(D(3)), Open, F.Id("V"), Close),
                Text(", and the group of the symmetries of a network "),
                M(F.Id("N")),
                Text(" is written "),
                M(Op("Sym"), Open, F.Id("N"), Close),
                Text(".")),
            Paragraph(
                Text("This page works out one example. Eight cells sit at the corners of a cube, so a cell "
                    + "is a point "),
                M(
                    F.Id("i"), Eq, Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("i"), Underscore,
                    Grp(D(1)), Comma, Sp, F.Id("i"), Underscore, Grp(D(2)), Close),
                Text(" with coordinates in "),
                M(Mathbb, Grp(F.Id("Z")), Slash, D(2)),
                Text(", and neighbours differ in one coordinate. Neighbours in the direction "),
                M(D(0)),
                Text(" read each other through the exchange of the axes "),
                M(D(0)),
                Text(" and "),
                M(D(1)),
                Text(", in the direction "),
                M(D(1)),
                Text(" through the exchange of the axes "),
                M(D(1)),
                Text(" and "),
                M(D(2)),
                Text(", and in the direction "),
                M(D(2)),
                Text(" through the cyclic shift of the axes.")),
            Definition("Cube", "The cells of the cube", CubeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("There are eight cells."))),
            Definition("cubeCoupling", "The three couplings", CubeCouplingFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first two couplings are transpositions of the three axes and the third is a "
                        + "rotation."))),
            Definition("cubeNetwork", "The network", CubeNetworkFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the network with these direction couplings, see "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork"),
                    Text("."))),
            Definition("cubeSymmetry", "Translations with staggered rotations", CubeSymmetryFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("All cells are translated by "),
                    M(F.Id("a")),
                    Text(". The axes of the cell "),
                    M(F.Id("i")),
                    Text(" are turned by "),
                    M(F.Id("b")),
                    Text(" if "),
                    M(F.Id("i"), Underscore, Grp(D(0)), Plus, F.Id("i"), Underscore, Grp(D(1))),
                    Text(" is even and by "),
                    M(Minus, F.Id("b")),
                    Text(" if it is odd. Here "),
                    M(Rho, Underscore, Grp(F.Id("b")), Open, F.Id("k"), Close, Eq, F.Id("k"), Plus, F.Id("b")),
                    Text("."))),
            Theorem("mem_cubeNetwork_symmetries_iff", "All symmetries of the example", MemCubeNetworkSymmetriesIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every symmetry is a translation combined with a staggered rotation.")),
                Paragraph(
                    Text("By "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine"),
                    Text(" it remains to see that no permutation of the three directions other than the "
                        + "identity is compatible. The direction "),
                    M(D(2)),
                    Text(" is the only one with a rotation. The directions "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(" cannot be exchanged, because "),
                    M(
                        F.Id("s"), Underscore, Grp(D(1)), Eq, Rho, Underscore, Grp(DeltaLower), F.Id("s"), Underscore,
                        Grp(D(0))),
                    Text(" and "),
                    M(
                        F.Id("s"), Underscore, Grp(D(0)), Eq, Rho, Underscore, Grp(DeltaLower), F.Id("s"), Underscore,
                        Grp(D(1))),
                    Text(" would give "),
                    M(D(2), DeltaLower, Eq, D(0)),
                    Text(" and hence "),
                    M(F.Id("s"), Underscore, Grp(D(0)), Eq, F.Id("s"), Underscore, Grp(D(1))),
                    Text("."))),
            Theorem("existsUnique_cubeNetwork_symmetry", "One symmetry for every pair of places", ExistsUniqueCubeNetworkSymmetryFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("There are "),
                    M(D(8), Sp, Cdot, Sp, D(3), Eq, D(2, 4)),
                    Text(" pairs of a cell and an axis. For any two of them, exactly one symmetry carries "
                        + "the first to the second. So all cells and all axes look the same, and a symmetry "
                        + "is known as soon as one knows where it moves one axis of one cell. In particular "
                        + "there are exactly "),
                    M(D(2, 4)),
                    Text(" symmetries, one for every pair "),
                    M(Open, F.Id("j"), Comma, Sp, F.Id("l"), Close),
                    Text(" if "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("k")),
                    Text(" are fixed.")),
                Paragraph(
                    Text("The symmetry "),
                    M(Op("g"), Underscore, Grp(F.Id("a"), Comma, Sp, F.Id("b"))),
                    Text(" carries the cell "),
                    M(F.Id("i")),
                    Text(" to "),
                    M(F.Id("i"), Plus, F.Id("a")),
                    Text(", which gives "),
                    M(F.Id("a"), Eq, F.Id("j"), Minus, F.Id("i")),
                    Text(", and the axis "),
                    M(F.Id("k")),
                    Text(" of the cell "),
                    M(F.Id("i")),
                    Text(" to "),
                    M(F.Id("k"), Plus, F.Id("b")),
                    Text(" or "),
                    M(F.Id("k"), Minus, F.Id("b")),
                    Text(", which gives "),
                    M(F.Id("b")),
                    Text("."))),
            Definition("claim", "A plausible statement", ClaimFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("It says: if the axes of a connected network can be turned in place at all, then "
                        + "they can also be turned by one and the same rotation at every cell."))),
            Theorem("result", "The statement is false", ResultFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("On the cube above the axes can be turned in place, by "),
                    M(Op("g"), Underscore, Grp(D(0), Comma, Sp, F.Id("b"))),
                    Text(" with "),
                    M(F.Id("b"), Sp, Neq, Sp, D(0)),
                    Text(". The cells with even "),
                    M(F.Id("i"), Underscore, Grp(D(0)), Plus, F.Id("i"), Underscore, Grp(D(1))),
                    Text(" turn one way and the others turn the opposite way. A rotation by the same "),
                    M(F.Id("b"), Sp, Neq, Sp, D(0)),
                    Text(" everywhere is not a symmetry, because the couplings in the directions "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(" are transpositions; see "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/HiddenRotations.uniform_rotation_mem_symmetries_iff"),
                    Text(".")),
                Paragraph(
                    Text("This criterion already gives a smaller counterexample, two cells joined by one "
                        + "transposition. The cube shows more: the statement fails even in a network in which "
                        + "every cell and every axis looks the same."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "cell-network-cube-example-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula CubeFormula() => Rows(
        Row(Op("Cube"), Eq, Open, Mathbb, Grp(F.Id("Z")), Slash, D(2), Close, Caret, Grp(D(3))));

    private static Formula CubeCouplingFormula() => Rows(
        Row(
            F.Id("s"), Underscore, Grp(D(0)), Eq, Open, D(0), SemiSpace, D(1), Close, Sp, Land, Sp, F.Id("s"),
            Underscore, Grp(D(1)), Eq, Open, D(1), SemiSpace, D(2), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, F.Id("s"), Underscore,
            Grp(D(2)), Open, F.Id("k"), Close, Eq, F.Id("k"), Plus, D(1)));

    private static Formula CubeNetworkFormula() => Rows(
        Row(
            Op("C"), Eq, Op("D"), Open, Open, D(2), Comma, Sp, D(2), Comma, Sp, D(2), Close, Comma, Sp, F.Id("s"),
            Close));

    private static Formula CubeSymmetryFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("a"), Sp, Colon, Sp, Op("Cube"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Slash, D(3), Close, Open, F.Id("i"), Sp, Colon, Sp, Op("Cube"), Close, Comma, SemiSpace,
            Op("g"), Underscore, Grp(F.Id("a"), Comma, Sp, F.Id("b")), Eq, Open, Pi, Comma, Sp, Tau, Close, Comma,
            SemiSpace, Pi, Open, F.Id("i"), Close, Eq, F.Id("i"), Plus, F.Id("a"), Sp, Land, Sp, Tau, Underscore,
            Grp(F.Id("i")), Eq, Rho, Underscore, Grp(Open, Minus, D(1), Close, Caret, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Plus, F.Id("i"), Underscore, Grp(D(1))), F.Id("b"))));

    private static Formula MemCubeNetworkSymmetriesIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"), Underscore, Grp(D(3)), Open, Op("Cube"), Close,
            Close, Comma, SemiSpace, F.Id("g"), Sp, InMacro, Sp, Op("Sym"), Open, Op("C"), Close, Sp, Leftrightarrow,
            Sp, Exists, Sp, Open, F.Id("a"), Sp, Colon, Sp, Op("Cube"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, F.Id("g"), Eq, Op("g"), Underscore, Grp(F.Id("a"),
            Comma, Sp, F.Id("b"))));

    private static Formula ExistsUniqueCubeNetworkSymmetryFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, Op("Cube"), Close, Open, F.Id("k"),
            Comma, Sp, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, Exists,
            Bang, Sp, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, InMacro, Sp, Op("Sym"), Open, Op("C"),
            Close, Comma, SemiSpace, Pi, Open, F.Id("i"), Close, Eq, F.Id("j"), Sp, Land, Sp, Tau, Underscore,
            Grp(F.Id("i")), Open, F.Id("k"), Close, Eq, F.Id("l")));

    private static Formula ClaimFormula() => Rows(
        Row(
            Op("Claim"), Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open,
            F.Id("N"), Eq, Open, F.Id("G"), Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore,
            Grp(D(3)), Open, F.Id("V"), Close, Close, Comma, SemiSpace, Op("Connected"), Open, F.Id("G"), Close, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Open, Exists, Sp, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, InMacro, Sp, Op("Sym"),
            Open, F.Id("N"), Close, Comma, SemiSpace, Pi, Eq, D(1), Sp, Land, Sp, F.Id("g"), Sp, Neq, Sp, D(1), Close,
            Sp, Rightarrow, Sp, Exists, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3),
            Close, Comma, SemiSpace, F.Id("b"), Sp, Neq, Sp, D(0), Sp, Land, Sp, Open, D(1), Comma, Sp, F.Id("i"), Sp,
            Mapsto, Sp, Rho, Underscore, Grp(F.Id("b")), Close, Sp, InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close));

    private static Formula ResultFormula() => Rows(
        Row(Neg, Sp, Op("Claim")));
}

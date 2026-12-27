using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class DirectionCouplingsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On products of cycles and lines with one coupling for each direction, the symmetries that move no "
        + "cell are listed explicitly. So are all symmetries, unless a length four occurs together with "
        + "another length two or four.",
        H("Networks with one coupling for each direction"),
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
                Text("Let "),
                M(F.Id("I")),
                Text(" be a set of directions, and let every direction "),
                M(F.Id("e")),
                Text(" have a length "),
                M(F.Id("L"), Underscore, Grp(F.Id("e"))),
                Text(". The points of the product of cycles "),
                M(Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L"))),
                Text(" have a coordinate "),
                M(
                    F.Id("x"), Underscore, Grp(F.Id("e")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("L"),
                    Underscore, Grp(F.Id("e"))),
                Text(" for every direction. The length "),
                M(D(0)),
                Text(" is allowed and gives the line, because "),
                M(Mathbb, Grp(F.Id("Z")), Slash, D(0), Eq, Mathbb, Grp(F.Id("Z"))),
                Text(". Two points are adjacent if they differ by one step in one direction. On this page a "
                    + "cell sits at every point, and there are finitely many directions. All pairs of "
                    + "neighbours that differ in the direction "),
                M(F.Id("e")),
                Text(" read each other through the same permutation "),
                M(F.Id("s"), Underscore, Grp(F.Id("e"))),
                Text(" of the three axes.")),
            Paragraph(
                Text("Turning the axes without moving a cell must reverse its direction across every "
                    + "transposition. Along a cycle of odd length that is coupled by a transposition this is "
                    + "impossible. The theorems below say that nothing else can go wrong, and describe the "
                    + "symmetries that move cells.")),
            Definition("directionNetwork", "The network of a direction coupling", DirectionNetworkFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Ell, Underscore, Grp(F.Id("x"), Comma, Sp, F.Id("y"))),
                    Text(" is the permutation through which the cell "),
                    M(F.Id("x")),
                    Text(" reads the cell "),
                    M(F.Id("y")),
                    Text(". Two cells that differ in the direction "),
                    M(F.Id("e")),
                    Text(" and in no other direction get the coupling "),
                    M(F.Id("s"), Underscore, Grp(F.Id("e"))),
                    Text(". The values for other pairs of cells are never used."))),
            Theorem("label_step", "The couplings are well defined", LabelStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A step in a direction of length other than "),
                    M(D(1)),
                    Text(" changes exactly this coordinate. So both orders of the pair carry the coupling of "
                        + "that direction, also in a direction of length "),
                    M(D(2)),
                    Text(". The other directions may have any length."))),
            Definition("directionSign", "The sign of a cell", DirectionSignFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("r"), Open, F.Id("x"), Underscore, Grp(F.Id("e")), Close),
                    Text(" is the representative between "),
                    M(D(0)),
                    Text(" and "),
                    M(F.Id("L"), Underscore, Grp(F.Id("e")), Minus, D(1)),
                    Text(" if "),
                    M(F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Geq, Sp, D(1)),
                    Text(", and the absolute value if "),
                    M(F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(0)),
                    Text(". Only the directions with a transposition contribute. The sign changes with every "
                        + "step in such a direction, except at the place where a cycle of odd length closes."))),
            Theorem("mem_hiddenSymmetries_iff", "Turning the axes in place", MemHiddenSymmetriesIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("Hid"), Open, F.Id("N"), Close),
                    Text(" is the group of the symmetries of "),
                    M(F.Id("N")),
                    Text(" that move no cell, and "),
                    M(Op("st"), Underscore, Grp(Theta), Open, F.Id("a"), Close),
                    Text(" is the staggered rotation, which moves no cell and turns the axes of the cell "),
                    M(F.Id("x")),
                    Text(" by "),
                    M(Theta, Open, F.Id("x"), Close, F.Id("a")),
                    Text(". So the axes turn by "),
                    M(F.Id("a")),
                    Text(" at cells of sign "),
                    M(D(1)),
                    Text(" and by "),
                    M(Minus, F.Id("a")),
                    Text(" at cells of sign "),
                    M(Minus, D(1)),
                    Text(". If every direction that is coupled by a transposition is a line or a cycle of "
                        + "even length, all three values of "),
                    M(F.Id("a")),
                    Text(" occur. Otherwise only the identity remains.")),
                Paragraph(
                    Text("This is the criterion of "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff"),
                    Text(" on closed walks. In a product of cycles and lines it is enough to go once around "
                        + "every cycle, since "),
                    M(D(2)),
                    Text(" divides "),
                    M(D(0)),
                    Text(" for the lines."))),
            Definition("IsCompatible", "Compatible permutations of the directions", IsCompatibleFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The permutation keeps the lengths and the couplings that are rotations, and it "
                        + "multiplies all transpositions by one and the same rotation "),
                    M(Rho, Underscore, Grp(DeltaLower)),
                    Text(", where "),
                    M(Rho, Underscore, Grp(DeltaLower), Open, F.Id("k"), Close, Eq, F.Id("k"), Plus, DeltaLower),
                    Text("."))),
            Theorem("mem_symmetries_iff_affine", "All symmetries", MemSymmetriesIffAffineFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every symmetry is a translation, combined with reflections of single directions, "
                        + "with a compatible permutation of the directions, with the same rotation "),
                    M(Rho, Underscore, Grp(D(2), DeltaLower)),
                    Text(" at all cells, and with a staggered rotation. The map "),
                    M(Op("A"), Underscore, Grp(F.Id("P"), Comma, Sp, Varepsilon, Comma, Sp, F.Id("a"))),
                    Text(" is defined in "),
                    Ref("D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine"),
                    Text(".")),
                Paragraph(
                    Text("An automorphism of the graph is affine by "),
                    Ref("D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.automorphism_iff"),
                    Text(". The rotations at neighbouring cells are tied by the coupling: across a rotation "
                        + "they agree, and across a transposition their sum is the shift between "),
                    M(F.Id("s"), Underscore, Grp(F.Id("e"))),
                    Text(" and "),
                    M(F.Id("s"), Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close)),
                    Text(". The rotation by "),
                    M(D(2), DeltaLower),
                    Text(" satisfies this, and the remaining freedom is a hidden symmetry.")),
                Paragraph(
                    Text("All translations and all reflections of single directions are symmetries for every "
                        + "choice of the couplings. Only the permutations of the directions and the staggered "
                        + "rotations depend on "),
                    M(F.Id("s")),
                    Text(".")),
                Paragraph(
                    Text("The second condition on the lengths is the one under which the automorphisms of "
                        + "the graph are known. Without it the directions of length four are split first; see "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism"),
                    Text("."))))));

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
        "cell-network-direction-couplings-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula DirectionNetworkFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Comma, SemiSpace, Op("D"), Open,
            F.Id("L"), Comma, Sp, F.Id("s"), Close, Eq, Open, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")),
            Comma, Sp, Sim, Comma, Sp, Ell, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close,
            Comma, SemiSpace, OpenBrace, F.Id("f"), Sp, InMacro, Sp, F.Id("I"), Sp, Mid, Sp, F.Id("x"), Underscore,
            Grp(F.Id("f")), Sp, Neq, Sp, F.Id("y"), Underscore, Grp(F.Id("f")), CloseBrace, Eq, OpenBrace, F.Id("e"),
            CloseBrace, Sp, Rightarrow, Sp, Ell, Underscore, Grp(F.Id("x"), Comma, Sp, F.Id("y")), Eq, F.Id("s"),
            Underscore, Grp(F.Id("e"))));

    private static Formula LabelStepFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Open, F.Id("x"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"),
            Close, Comma, SemiSpace, F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Neq, Sp, D(1), Sp, Rightarrow),
        Row(
            Quad, Sp, Ell, Underscore, Grp(F.Id("x"), Comma, Sp, F.Id("x"), Plus, Op("u"), Underscore,
            Grp(F.Id("e"))), Eq, F.Id("s"), Underscore, Grp(F.Id("e")), Sp, Land, Sp, Ell, Underscore, Grp(F.Id("x"),
            Plus, Op("u"), Underscore, Grp(F.Id("e")), Comma, Sp, F.Id("x")), Eq, F.Id("s"), Underscore,
            Grp(F.Id("e"))));

    private static Formula DirectionSignFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Open, F.Id("x"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, Theta, Underscore, Grp(F.Id("s")), Open, F.Id("x"), Close, Eq, Prod, Underscore, Grp(F.Id("e"),
            Sp, InMacro, Sp, F.Id("I")), Sp, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")), Close, Caret,
            Grp(Op("r"), Open, F.Id("x"), Underscore, Grp(F.Id("e")), Close)));

    private static Formula MemHiddenSymmetriesIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Comma, SemiSpace, Open, Forall,
            Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"), Underscore,
            Grp(F.Id("e")), Sp, Neq, Sp, D(1), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"), Underscore, Grp(D(3)), Open, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Close, Comma, SemiSpace, F.Id("g"), Sp, InMacro, Sp,
            Op("Hid"), Open, Op("D"), Open, F.Id("L"), Comma, Sp, F.Id("s"), Close, Close, Sp, Leftrightarrow, Sp,
            Exists, Sp, Open, F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace,
            F.Id("g"), Eq, Op("st"), Underscore, Grp(Theta, Underscore, Grp(F.Id("s"))), Open, F.Id("a"), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, F.Id("a"), Eq, D(0), Sp, Lor, Sp, Forall, Sp, Open, F.Id("e"), Sp,
            Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")),
            Close, Eq, Minus, D(1), Sp, Rightarrow, Sp, D(2), Sp, Mid, Sp, F.Id("L"), Underscore, Grp(F.Id("e")),
            Close));

    private static Formula IsCompatibleFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Open, F.Id("P"), Sp, Colon, Sp,
            Op("Perm"), Open, F.Id("I"), Close, Close, Open, DeltaLower, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash,
            D(3), Close, Comma),
        Row(
            Quad, Sp, Op("Compatible"), Open, F.Id("P"), Comma, Sp, DeltaLower, Close, Sp, Leftrightarrow, Sp, Open,
            Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"), Underscore,
            Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("L"), Underscore, Grp(F.Id("e")), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")), Close, Eq, D(1), Sp, Rightarrow, Sp,
            F.Id("s"), Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("s"), Underscore, Grp(F.Id("e")),
            Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")), Close, Eq, Minus, D(1), Sp, Rightarrow,
            Sp, F.Id("s"), Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, Rho, Underscore, Grp(DeltaLower),
            F.Id("s"), Underscore, Grp(F.Id("e"))));

    private static Formula MemSymmetriesIffAffineFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Comma, SemiSpace, Open, Forall,
            Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"), Underscore,
            Grp(F.Id("e")), Sp, Neq, Sp, D(1), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("e"), Comma, Sp, F.Id("f"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, F.Id("e"), Sp, Neq, Sp, F.Id("f"), Sp, Land, Sp, F.Id("L"), Underscore, Grp(F.Id("e")), Eq,
            D(4), Sp, Rightarrow, Sp, F.Id("L"), Underscore, Grp(F.Id("f")), Sp, Neq, Sp, D(2), Sp, Land, Sp,
            F.Id("L"), Underscore, Grp(F.Id("f")), Sp, Neq, Sp, D(4), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, Colon, Sp, Op("Rel"),
            Underscore, Grp(D(3)), Open, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Close, Comma,
            SemiSpace, F.Id("g"), Sp, InMacro, Sp, Op("Sym"), Open, Op("D"), Open, F.Id("L"), Comma, Sp, F.Id("s"),
            Close, Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("P"), Sp, Colon, Sp, Op("Perm"), Open, F.Id("I"), Close, Close, Open,
            DeltaLower, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Open, Varepsilon, Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, OpenBrace, D(1), Comma, Sp, Minus, D(1), CloseBrace, Close, Open, F.Id("a"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Open, F.Id("b"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, Op("Compatible"), Open, F.Id("P"), Comma,
            Sp, DeltaLower, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, F.Id("b"), Eq, D(0), Sp, Lor, Sp, Forall, Sp, Open, F.Id("e"), Sp,
            Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")),
            Close, Eq, Minus, D(1), Sp, Rightarrow, Sp, D(2), Sp, Mid, Sp, F.Id("L"), Underscore, Grp(F.Id("e")),
            Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Pi, Eq, Op("A"), Underscore, Grp(F.Id("P"), Comma, Sp, Varepsilon, Comma,
            Sp, F.Id("a")), Sp, Land, Sp, Forall, Sp, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")),
            Underscore, Grp(F.Id("L")), Close, Comma, SemiSpace, Tau, Underscore, Grp(F.Id("x")), Eq, Rho, Underscore,
            Grp(D(2), DeltaLower, Plus, Theta, Underscore, Grp(F.Id("s")), Open, F.Id("x"), Close, F.Id("b"))));
}

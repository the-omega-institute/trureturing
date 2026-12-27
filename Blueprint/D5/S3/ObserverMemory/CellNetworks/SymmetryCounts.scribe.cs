using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class SymmetryCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A direction of length four can be split into two directions of length two, which determines the "
        + "number of symmetries of every direction coupling on a finite product of cycles.",
        H("Counting the symmetries on products of cycles"),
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
                Text(". Two points are adjacent if they differ by one step in one direction. All neighbours "
                    + "that differ in the direction "),
                M(F.Id("e")),
                Text(" read each other through the same permutation "),
                M(F.Id("s"), Underscore, Grp(F.Id("e"))),
                Text(" of the axes; this network is "),
                M(Op("D"), Open, F.Id("L"), Comma, Sp, F.Id("s"), Close),
                Text(", see "),
                Ref("D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork"),
                Text(".")),
            Paragraph(
                Text("The symmetries are listed in "),
                Ref("D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine"),
                Text(" if a length four does not occur together with another length two or four. All other "
                    + "cases are reduced to this one. Going around a square one passes the corners "),
                M(D(0, 0)),
                Text(", "),
                M(D(0, 1)),
                Text(", "),
                M(D(1, 1)),
                Text(", "),
                M(D(1, 0)),
                Text(". This list is the Gray code, and it shows that a cycle of length four is the product "
                    + "of two cycles of length two.")),
            Definition("splitLength", "The lengths after splitting", SplitLengthFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every direction "),
                    M(F.Id("e")),
                    Text(" of length four gets length two and a new partner "),
                    M(Overline, Grp(F.Id("e"))),
                    Text(", also of length two. The other directions stay as they are."))),
            Definition("splitCoupling", "The couplings after splitting", SplitCouplingFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Both halves carry the old coupling."))),
            Definition("grayHi", "The first bit of the Gray code", GrayHiFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The argument is a number modulo four and the value is a bit."))),
            Definition("grayLo", "The second bit of the Gray code", GrayLoFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The pairs "),
                    M(Open, Op("hi"), Open, F.Id("z"), Close, Comma, Sp, Op("lo"), Open, F.Id("z"), Close, Close),
                    Text(" for "),
                    M(F.Id("z"), Eq, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3)),
                    Text(" are "),
                    M(D(0, 0)),
                    Text(", "),
                    M(D(0, 1)),
                    Text(", "),
                    M(D(1, 1)),
                    Text(", "),
                    M(D(1, 0)),
                    Text(". From each pair to the next, and from the last to the first, exactly one bit "
                        + "changes."))),
            Definition("grayMap", "The Gray code in every direction of length four", GrayMapFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The point "),
                    M(GammaLower, Open, F.Id("x"), Close),
                    Text(" belongs to "),
                    M(Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L"), Apos)),
                    Text(". Coordinates in directions of other lengths are copied."))),
            Definition("gray", "The Gray code as a bijection", GrayFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The map "),
                    M(GammaLower),
                    Text(" is a bijection, because the four pairs of bits are different and exhaust all "
                        + "possibilities."))),
            Theorem("gray_isomorphism", "Splitting is an isomorphism of networks", GrayIsomorphismFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Ell),
                    Text(" and "),
                    M(Ell, Apos),
                    Text(" are the couplings of the networks "),
                    M(Op("D"), Open, F.Id("L"), Comma, Sp, F.Id("s"), Close),
                    Text(" and "),
                    M(Op("D"), Open, F.Id("L"), Apos, Comma, Sp, F.Id("s"), Apos, Close),
                    Text(". The Gray code preserves adjacency and couplings, for all lengths. One step "
                        + "around the square changes exactly one of the two bits, and every such change is "
                        + "one step.")),
                Paragraph(
                    Text("By "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/Symmetries.transport_mem_symmetries_iff"),
                    Text(" the symmetries of the first network therefore correspond to those of the second, "
                        + "by "),
                    M(F.Id("g"), Sp, Mapsto, Sp, GammaLower, Underscore, Grp(Star), Open, F.Id("g"), Close),
                    Text(". No length in "),
                    M(F.Id("L"), Apos),
                    Text(" is "),
                    M(D(4)),
                    Text(". So if no length in "),
                    M(F.Id("L")),
                    Text(" is "),
                    M(D(1)),
                    Text(", the list in "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine"),
                    Text(" applies to the second network.")),
                Paragraph(
                    Text("In particular a network on a cycle of length four has symmetries that exchange the "
                        + "two new directions. They are the reflections of the square in its two diagonals "
                        + "and its two quarter turns."))),
            Theorem("card_symmetries", "The number of symmetries", CardSymmetriesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The factors are the number of translations, one factor two for the reflection of "
                        + "every direction of length at least three after splitting, the number of compatible "
                        + "permutations of the directions after splitting, and the number of hidden "
                        + "symmetries. A direction of length two has no reflection, since "),
                    M(Minus, D(1), Eq, D(1)),
                    Text(" there.")),
                Paragraph(
                    Text("For a cube, that is three directions of length two, the count depends only on the "
                        + "couplings. If the three couplings are the three different transpositions, then "
                        + "multiplying them by a rotation permutes them cyclically, so three permutations of "
                        + "the directions are compatible, and there are "),
                    M(D(8), Sp, Cdot, Sp, D(3), Sp, Cdot, Sp, D(3), Eq, D(7, 2)),
                    Text(" symmetries. If all three couplings are equal, then all six permutations are "
                        + "compatible, and there are "),
                    M(D(8), Sp, Cdot, Sp, D(6), Sp, Cdot, Sp, D(3), Eq, D(1, 4, 4)),
                    Text(" symmetries.")),
                Paragraph(
                    Text("The shift "),
                    M(DeltaLower),
                    Text(" is not an additional choice. If some coupling is a transposition, then "),
                    M(F.Id("P")),
                    Text(" determines "),
                    M(DeltaLower),
                    Text(", and otherwise the rotation "),
                    M(Rho, Underscore, Grp(D(2), DeltaLower)),
                    Text(" at all cells is a hidden symmetry that has been counted already."))))));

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
        "cell-network-symmetry-counts-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula SplitLengthFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("I"), Apos, Eq, F.Id("I"), Sp, Cup, Sp,
            OpenBrace, Overline, Grp(F.Id("e")), Sp, Mid, Sp, F.Id("e"), Sp, InMacro, Sp, F.Id("I"), Sp, Land, Sp,
            F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(4), CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, Open,
            F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(4), Sp, Rightarrow, Sp, F.Id("L"), Underscore,
            Grp(F.Id("e")), Apos, Eq, F.Id("L"), Underscore, Grp(Overline, Grp(F.Id("e"))), Apos, Eq, D(2), Close, Sp,
            Land, Sp, Open, F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Neq, Sp, D(4), Sp, Rightarrow, Sp, F.Id("L"),
            Underscore, Grp(F.Id("e")), Apos, Eq, F.Id("L"), Underscore, Grp(F.Id("e")), Close));

    private static Formula SplitCouplingFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Open, F.Id("e"), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, F.Id("s"), Underscore, Grp(F.Id("e")), Apos, Eq, F.Id("s"),
            Underscore, Grp(F.Id("e")), Sp, Land, Sp, Open, F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(4), Sp,
            Rightarrow, Sp, F.Id("s"), Underscore, Grp(Overline, Grp(F.Id("e"))), Apos, Eq, F.Id("s"), Underscore,
            Grp(F.Id("e")), Close));

    private static Formula GrayHiFormula() => Rows(
        Row(
            Op("hi"), Open, D(0), Close, Eq, D(0), Sp, Land, Sp, Op("hi"), Open, D(1), Close, Eq, D(0), Sp, Land, Sp,
            Op("hi"), Open, D(2), Close, Eq, D(1), Sp, Land, Sp, Op("hi"), Open, D(3), Close, Eq, D(1)));

    private static Formula GrayLoFormula() => Rows(
        Row(
            Op("lo"), Open, D(0), Close, Eq, D(0), Sp, Land, Sp, Op("lo"), Open, D(1), Close, Eq, D(1), Sp, Land, Sp,
            Op("lo"), Open, D(2), Close, Eq, D(1), Sp, Land, Sp, Op("lo"), Open, D(3), Close, Eq, D(0)));

    private static Formula GrayMapFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")),
            Underscore, Grp(F.Id("L")), Close, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace,
            Open, F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Neq, Sp, D(4), Sp, Rightarrow, Sp, GammaLower, Open,
            F.Id("x"), Close, Underscore, Grp(F.Id("e")), Eq, F.Id("x"), Underscore, Grp(F.Id("e")), Close),
        Row(
            Quad, Sp, Land, Sp, Open, F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(4), Sp, Rightarrow, Sp, GammaLower,
            Open, F.Id("x"), Close, Underscore, Grp(F.Id("e")), Eq, Op("hi"), Open, F.Id("x"), Underscore,
            Grp(F.Id("e")), Close, Sp, Land, Sp, GammaLower, Open, F.Id("x"), Close, Underscore, Grp(Overline,
            Grp(F.Id("e"))), Eq, Op("lo"), Open, F.Id("x"), Underscore, Grp(F.Id("e")), Close, Close));

    private static Formula GrayFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, GammaLower, Sp, InMacro, Sp, Op("Bijection"),
            Open, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Comma, Sp, Mathbb, Grp(F.Id("T")), Underscore,
            Grp(F.Id("L"), Apos), Close));

    private static Formula GrayIsomorphismFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")),
            Underscore, Grp(F.Id("L")), Close, Comma, SemiSpace, GammaLower, Open, F.Id("x"), Close, Sp, Sim, Sp,
            GammaLower, Open, F.Id("y"), Close, Sp, Leftrightarrow, Sp, F.Id("x"), Sp, Sim, Sp, F.Id("y"), Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma, SemiSpace, F.Id("x"), Sp, Sim, Sp, F.Id("y"),
            Sp, Rightarrow, Sp, Ell, Underscore, Grp(GammaLower, Open, F.Id("x"), Close, Comma, Sp, GammaLower, Open,
            F.Id("y"), Close), Apos, Eq, Ell, Underscore, Grp(F.Id("x"), Comma, Sp, F.Id("y"))));

    private static Formula CardSymmetriesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Close, Comma, SemiSpace, Open, Forall,
            Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, D(2), Sp, Leq, Sp, F.Id("L"),
            Underscore, Grp(F.Id("e")), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Op("card"), Open, Op("Sym"), Open, Op("D"), Open, F.Id("L"), Comma, Sp, F.Id("s"), Close, Close,
            Close, Eq, Open, Prod, Underscore, Grp(F.Id("e"), Sp, InMacro, Sp, F.Id("I")), Sp, F.Id("L"), Underscore,
            Grp(F.Id("e")), Close, Sp, Cdot, Sp, D(2), Caret, Grp(Op("card"), OpenBrace, F.Id("i"), Sp, InMacro, Sp,
            F.Id("I"), Apos, Sp, Mid, Sp, D(3), Sp, Leq, Sp, F.Id("L"), Underscore, Grp(F.Id("i")), Apos, CloseBrace),
            Sp, Cdot, Sp, Op("C"), Sp, Cdot, Sp, Op("h"), Comma),
        Row(
            Quad, Sp, Op("where"), SemiSpace, Op("C"), Eq, Op("card"), OpenBrace, F.Id("P"), Sp, InMacro, Sp,
            Op("Perm"), Open, F.Id("I"), Apos, Close, Sp, Mid, Sp, Exists, Sp, Open, DeltaLower, Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, Op("Compatible"), Underscore, Grp(F.Id("L"),
            Apos, Comma, Sp, F.Id("s"), Apos), Open, F.Id("P"), Comma, Sp, DeltaLower, Close, CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Open, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")), Close, Eq, Minus, D(1), Sp, Rightarrow,
            Sp, D(2), Sp, Mid, Sp, F.Id("L"), Underscore, Grp(F.Id("e")), Close, Sp, Rightarrow, Sp, Op("h"), Eq,
            D(3), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Neg, Sp, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close,
            Comma, SemiSpace, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("e")), Close, Eq, Minus, D(1), Sp,
            Rightarrow, Sp, D(2), Sp, Mid, Sp, F.Id("L"), Underscore, Grp(F.Id("e")), Close, Sp, Rightarrow, Sp,
            Op("h"), Eq, D(1), Close));
}

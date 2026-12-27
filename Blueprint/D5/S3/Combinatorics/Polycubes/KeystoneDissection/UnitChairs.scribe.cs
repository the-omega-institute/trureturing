using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class UnitChairsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.";

    private static readonly LibraryNoteRef Kamenetsky =
        LibraryNoteRef.Create("D5/L/Convexity/kamenetsky2026chair");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A notched cube of double size has exactly one partition into notched cubes of the "
            + "original size, and the rule that produces this partition describes the tilings of a "
            + "doubled region that have a piece in every block.",
        H("Unit Chairs and the Keystone Dissection"),
        Blocks(
            Paragraph(
                Text("Cut a cube of side two into "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" unit cubes and remove one of them. For "),
                M(F.Id("d"), Sp, Eq, Sp, D(2)),
                Text(" the rest is an L-shaped tromino, for "),
                M(F.Id("d"), Sp, Eq, Sp, D(3)),
                Text(" it consists of seven cubes. Such a figure is called a chair. How can a chair of "
                    + "double size be cut into chairs of the original size?")),
            Paragraph(
                Text("A cell is a vector "),
                M(F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                Text("; it stands for the unit cube with smallest corner "),
                M(F.Id("x")),
                Text(". For a set "),
                M(F.Id("X")),
                Text(" of cells and a vector "),
                M(F.Id("w")),
                Text(" the set "),
                M(F.Id("w"), Sp, Plus, Sp, F.Id("X")),
                Text(" is the translate of "),
                M(F.Id("X")),
                Text(", and "),
                M(Mathbf, Grp(D(1))),
                Text(" is the vector with all entries "),
                M(D(1)),
                Text(". The letters "),
                M(Tau),
                Text(" and "),
                M(SigmaLower),
                Text(" stand for sets of figures, that is, for sets of sets of cells, and "),
                M(Op("union"), Open, Tau, Close),
                Text(" is the union of the members of "),
                M(Tau),
                Text(".")),
            Definition("keystone-block", "block", "The block of side two",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, Sp,
                        SemiSpace, F.Id("Q"), Underscore, Grp(F.Id("d")), Sp, Eq, Sp, OpenBrace, Sp, F.Id("x"),
                        Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Sp, Mid, Sp, Forall, Sp,
                        F.Id("i"), Comma, Sp, SemiSpace, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp,
                        D(0), Sp, Lor, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, D(1), Sp,
                        CloseBrace)),
                Paragraph(
                    Text("The block has "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" cells. Its elements also name the octants, the "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" directions in which the corners of a cube point."))),
            Definition("keystone-notched", "notched", "The chair with a given notch",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("o"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Comma,
                        Sp, SemiSpace, F.Id("K"), Underscore, Grp(F.Id("o")), Sp, Eq, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Sp, Setminus, Sp, OpenBrace, Sp, F.Id("o"), Sp, CloseBrace)),
                Paragraph(
                    Text("For "),
                    M(F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                    Text(" the cell "),
                    M(F.Id("o")),
                    Text(" is called the notch. The chair "),
                    M(F.Id("K"), Underscore, Grp(F.Id("o"))),
                    Text(" has "),
                    M(D(2), Caret, Grp(F.Id("d")), Sp, Minus, Sp, D(1)),
                    Text(" cells."))),
            Definition("keystone-ischair", "IsChair", "Unit chairs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("T"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma),
                    Row(1,
                        Op("IsChair"), Open, F.Id("T"), Close, Sp, Leftrightarrow, Sp, Exists, Sp, F.Id("w"),
                        Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace,
                        Exists, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Comma,
                        Sp, SemiSpace, F.Id("T"), Sp, Eq, Sp, F.Id("w"), Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(F.Id("o")))),
                Paragraph(
                    Text("All "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" positions of the notch are allowed. In dimension two these are the four "
                        + "rotated copies of the L-tromino. In every dimension a rotation or reflection "
                        + "of the cubic lattice maps unit chairs to unit chairs."))),
            Definition("keystone-istiling", "IsTiling", "Tilings by unit chairs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Tau, Sp,
                        Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Close, Open, F.Id("R"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Close, Comma, Sp, SemiSpace, Op("IsTiling"), Open, Tau, Comma, Sp, F.Id("R"), Close, Sp,
                        Leftrightarrow),
                    Row(1,
                        Open, Forall, Sp, F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp, SemiSpace, Op("IsChair"),
                        Open, F.Id("T"), Close, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("S"), Comma, Sp,
                        F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp, SemiSpace, F.Id("S"), Sp, Neq, Sp,
                        F.Id("T"), Sp, Rightarrow, Sp, Op("Disjoint"), Open, F.Id("S"), Comma, Sp, F.Id("T"),
                        Close, Close),
                    Row(1, Land, Sp, SemiSpace, Op("union"), Open, Tau, Close, Sp, Eq, Sp, F.Id("R"))),
                Paragraph(
                    Text("A tiling of "),
                    M(F.Id("R")),
                    Text(" is a partition of "),
                    M(F.Id("R")),
                    Text(" into unit chairs. It is a set of chairs, so two tilings are equal when they "
                        + "have the same pieces."))),
            Definition("keystone-double", "double", "The doubled region",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("F"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma, Sp, SemiSpace, Op("double"), Open, F.Id("F"), Close, Sp, Eq, Sp, OpenBrace, Sp,
                        D(2), F.Id("z"), Sp, Plus, Sp, F.Id("q"), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("F"), Comma, Sp, SemiSpace, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Sp, CloseBrace)),
                Paragraph(
                    Text("Every cell "),
                    M(F.Id("z")),
                    Text(" of "),
                    M(F.Id("F")),
                    Text(" is replaced by the block "),
                    M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                    Text(". This is the region "),
                    M(F.Id("F")),
                    Text(" enlarged by the factor two, written again as a set of unit cells."))),
            Definition("keystone-dissect", "dissect", "The keystone rule",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Tau, Sp,
                        Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Close, Comma),
                    Row(1,
                        Op("dissect"), Open, Tau, Close, Sp, Eq, Sp, OpenBrace, Sp, F.Id("T"), Sp, Mid, Sp,
                        Exists, Sp, F.Id("w"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Comma, Sp, SemiSpace, Exists, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("w"), Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(F.Id("o")), Sp, InMacro, Sp, Tau, SemiSpace, Land),
                    Row(2,
                        Open, F.Id("T"), Sp, Eq, Sp, D(2), F.Id("w"), Sp, Plus, Sp, Mathbf, Grp(D(1)), Sp, Plus,
                        Sp, F.Id("K"), Underscore, Grp(F.Id("o")), Sp, Lor, Sp, Exists, Sp, F.Id("e"), Sp,
                        InMacro, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("e"), Sp,
                        Neq, Sp, F.Id("o"), Sp, Land, Sp, F.Id("T"), Sp, Eq, Sp, D(2), Open, F.Id("w"), Sp,
                        Plus, Sp, F.Id("e"), Close, Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(Mathbf, Grp(D(1)), Sp, Minus, Sp, F.Id("e")), Close, Sp, CloseBrace)),
                Paragraph(
                    Text("The rule treats each chair "),
                    M(F.Id("w"), Sp, Plus, Sp, F.Id("K"), Underscore, Grp(F.Id("o"))),
                    Text(" separately. The doubled chair consists of the blocks "),
                    M(
                        D(2), Open, F.Id("w"), Sp, Plus, Sp, F.Id("e"), Close, Sp, Plus, Sp, F.Id("Q"),
                        Underscore, Grp(F.Id("d"))),
                    Text(" with "),
                    M(F.Id("e"), Sp, Neq, Sp, F.Id("o")),
                    Text(". Each block gives up the cell next to the centre of the figure and becomes a "
                        + "chair with notch "),
                    M(Mathbf, Grp(D(1)), Sp, Minus, Sp, F.Id("e")),
                    Text(", called an arm. The "),
                    M(D(2), Caret, Grp(F.Id("d")), Sp, Minus, Sp, D(1)),
                    Text(" cells that were given up form the central chair "),
                    M(
                        D(2), F.Id("w"), Sp, Plus, Sp, Mathbf, Grp(D(1)), Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(F.Id("o"))),
                    Text(", called the keystone. It has the notch of the original chair."))),
            Theorem("keystone-dissect-bijon-evenblocks",
                "dissect_bijOn_evenBlocks", "The tilings obtained by the rule",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("F"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma),
                    Row(1,
                        Op("BijOn"), Open, Op("dissect"), Comma, Sp, OpenBrace, Sp, Tau, Sp, Mid, Sp,
                        Op("IsTiling"), Open, Tau, Comma, Sp, F.Id("F"), Close, Sp, CloseBrace, Comma),
                    Row(2,
                        OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, Op("double"),
                        Open, F.Id("F"), Close, Close, Sp, Land, Sp, Forall, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("F"), Comma, Sp, SemiSpace, Exists, Sp, F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp,
                        SemiSpace, F.Id("T"), Sp, Subseteq, Sp, D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"),
                        Underscore, Grp(F.Id("d")), Sp, CloseBrace, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    M(Op("BijOn"), Open, F.Id("f"), Comma, Sp, F.Id("A"), Comma, Sp, F.Id("B"), Close),
                    Text(" says that "),
                    M(F.Id("f")),
                    Text(" restricts to a bijection from "),
                    M(F.Id("A")),
                    Text(" onto "),
                    M(F.Id("B")),
                    Text(". The rule maps tilings of "),
                    M(F.Id("F")),
                    Text(" to tilings of "),
                    M(Op("double"), Open, F.Id("F"), Close),
                    Text(", it loses no information, and the tilings that arise are exactly those with "
                        + "a piece inside every block.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(2)),
                    Text(" the reason is the following. A chair inside a block leaves one cell of the "
                        + "block free. The remaining pieces are made of these free cells, one from each "
                        + "block, so no piece among them contains two cells of one block. Such a piece "
                        + "has a smallest corner with odd entries, say "),
                    M(D(2), F.Id("w"), Sp, Plus, Sp, Mathbf, Grp(D(1))),
                    Text(", and the blocks of its cells are those of the cells of a chair with smallest "
                        + "corner "),
                    M(F.Id("w")),
                    Text(". These chairs tile "),
                    M(F.Id("F")),
                    Text(", and the rule gives back the tiling.")),
                Paragraph(
                    Text("The condition on the blocks cannot be dropped. In the plane the region "),
                    M(
                        Op("double"), Open, Op("double"), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close,
                        Close),
                    Text(" has "),
                    M(D(4, 0, 9)),
                    Text(" tilings by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane"),
                    Text(", while "),
                    M(Op("double"), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close),
                    Text(" has one."))),
            Theorem("keystone-istiling-double-vadd-notched-iff",
                "isTiling_double_vadd_notched_iff", "The doubled chair has one tiling",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("w"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Open, F.Id("o"), Sp, InMacro, Sp,
                        F.Id("Q"), Underscore, Grp(F.Id("d")), Close, Open, Tau, Sp, Subseteq, Sp, Op("Set"),
                        Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Open, Op("IsTiling"), Open, Tau, Comma, Sp, Op("double"), Open, F.Id("w"), Sp, Plus, Sp,
                        F.Id("K"), Underscore, Grp(F.Id("o")), Close, Close, Sp, Leftrightarrow, Sp, Tau, Sp,
                        Eq, Sp, Op("dissect"), Open, OpenBrace, Sp, F.Id("w"), Sp, Plus, Sp, F.Id("K"),
                        Underscore, Grp(F.Id("o")), Sp, CloseBrace, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Op("dissect"), Open, OpenBrace, Sp, F.Id("w"), Sp, Plus, Sp,
                        F.Id("K"), Underscore, Grp(F.Id("o")), Sp, CloseBrace, Close, Sp, Eq, Sp, OpenBrace, Sp,
                        D(2), F.Id("w"), Sp, Plus, Sp, Mathbf, Grp(D(1)), Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(F.Id("o")), Sp, CloseBrace, Sp, Cup, Sp, OpenBrace, Sp, D(2), Open, F.Id("w"), Sp,
                        Plus, Sp, F.Id("e"), Close, Sp, Plus, Sp, F.Id("K"), Underscore,
                        Grp(Mathbf, Grp(D(1)), Sp, Minus, Sp, F.Id("e")), Sp, Mid, Sp, F.Id("e"), Sp, InMacro,
                        Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Sp, Setminus, Sp, OpenBrace, Sp, F.Id("o"),
                        Sp, CloseBrace, Sp, CloseBrace)),
                AssessedProvenance.FromRepo(Kamenetsky),
                Paragraph(
                    Text("A chair of double size can be cut into unit chairs in one way only. The first "
                        + "line contains existence and uniqueness, the second line lists the "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" pieces.")),
                Paragraph(
                    Text("Uniqueness is seen at the outer corners. For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(2)),
                    Text(" let "),
                    M(F.Id("e"), Sp, Neq, Sp, F.Id("o")),
                    Text(". The cell "),
                    M(D(2), F.Id("w"), Sp, Plus, Sp, D(3), F.Id("e")),
                    Text(" is a corner of the cube of side four around the doubled chair. A unit chair "
                        + "has cells with both values of every coordinate, so a piece that contains this "
                        + "corner lies in the block "),
                    M(
                        D(2), Open, F.Id("w"), Sp, Plus, Sp, F.Id("e"), Close, Sp, Plus, Sp, F.Id("Q"),
                        Underscore, Grp(F.Id("d"))),
                    Text(". Hence every block contains a piece, and the tiling comes from a tiling of "),
                    M(F.Id("w"), Sp, Plus, Sp, F.Id("K"), Underscore, Grp(F.Id("o"))),
                    Text(" by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks"),
                    Text(". The only tiling of a chair is the chair itself. In dimension one a chair is "
                        + "a single cell and there is nothing to prove.")),
                Paragraph(
                    Text("The dissection itself is classical. Theorem 5.1 of Kamenetsky gives explicit "
                        + "coordinates for all "),
                    M(F.Id("d"), Sp, Geq, Sp, D(2)),
                    Text(". The case "),
                    M(F.Id("d"), Sp, Eq, Sp, D(3)),
                    Text(", for the notch "),
                    M(Mathbf, Grp(D(1))),
                    Text(" and with a different description of the pieces, is "),
                    Ref("D5/S3/Combinatorics/Polycubes/BareChair.subdivision"),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("d"), Sp, Eq, Sp, D(0)),
                    Text(" the block is one point and the chair is empty. The empty region then has two "
                        + "tilings, with no piece and with the empty chair as a piece, so the hypothesis "),
                    M(D(0), Sp, Lt, Sp, F.Id("d")),
                    Text(" is needed."))))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class ChairAddressesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The eight pieces of the three-dimensional chair and the classes of cells with a common "
            + "address are the only tilings of these chairs by unit chairs.",
        H("Octal Addresses of the Three-Dimensional Chair Are Forced"),
        Blocks(
            Paragraph(
                Text("The notation is that of "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs"),
                Text(": cells are vectors of "),
                M(Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                Text(", "),
                M(
                    F.Id("Q"), Underscore, Grp(F.Id("d")), Sp, Eq, Sp, OpenBrace, Sp, D(0), Comma, Sp, D(1), Sp,
                    CloseBrace, Caret, Grp(F.Id("d"))),
                Text(" is the block of side two, the unit chairs are the translates of "),
                M(
                    F.Id("K"), Underscore, Grp(F.Id("o")), Sp, Eq, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")),
                    Sp, Setminus, Sp, OpenBrace, Sp, F.Id("o"), Sp, CloseBrace),
                Text(" for "),
                M(F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                Text(", a tiling is a partition into unit chairs, "),
                M(Op("double"), Open, F.Id("F"), Close),
                Text(" replaces every cell "),
                M(F.Id("z")),
                Text(" of "),
                M(F.Id("F")),
                Text(" by the block "),
                M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                Text(", and "),
                M(Op("dissect")),
                Text(" is the rule that cuts every chair, doubled in size, into "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" unit chairs. An exponent on "),
                M(Op("double")),
                Text(" or "),
                M(Op("dissect")),
                Text(" counts repetitions.")),
            Paragraph(
                Text("In dimension three the cells of a chair of side "),
                M(D(2), Caret, Grp(F.Id("n"), Sp, Plus, Sp, D(1))),
                Text(" have addresses. A digit is an element of "),
                M(F.Id("B"), Sp, Eq, Sp, OpenBrace, Sp, D(0), Comma, Sp, D(1), Sp, CloseBrace, Caret, Grp(D(3))),
                Text(", stored as three truth values, and it names one of the eight octants. An address "
                    + "is a word "),
                M(F.Id("a"), Sp, InMacro, Sp, F.Id("B"), Caret, Grp(F.Id("n"), Sp, Plus, Sp, D(1))),
                Text(" of "),
                M(F.Id("n"), Sp, Plus, Sp, D(1)),
                Text(" digits, and "),
                M(Op("init"), Open, F.Id("a"), Close, Sp, InMacro, Sp, F.Id("B"), Caret, Grp(F.Id("n"))),
                Text(" is the word without its last digit. The first "),
                M(F.Id("n")),
                Text(" digits choose one of the eight smaller chairs at each scale, the last digit "
                    + "chooses a cell of the unit chair that is reached. The words "),
                M(F.Id("a")),
                Text(" with "),
                M(Op("valid"), Open, F.Id("n"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("a"), Close),
                Text(" are those whose last digit does not hit the notch of the unit chair, and "),
                M(Op("decode"), Open, F.Id("n"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("a"), Close),
                Text(" is the cell with address "),
                M(F.Id("a")),
                Text(". These functions, the predicate "),
                M(Op("cell")),
                Text(" of the scaled chair with side "),
                M(D(2), Caret, Grp(F.Id("n"), Sp, Plus, Sp, D(1))),
                Text(" and notch octant "),
                M(F.Id("o")),
                Text(", and the coordinates of the pieces are defined in "),
                Ref("D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses"),
                Text(".")),
            Theorem("keystone-istiling-cell-iff",
                "isTiling_cell_iff", "The address classes are the only tiling",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("o"), Sp, InMacro, Sp, F.Id("B"), Close, Open, Tau, Sp, Subseteq, Sp, Op("Set"),
                        Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(D(3)), Close, Close, Comma),
                    Row(1,
                        Op("IsTiling"), Open, Tau, Comma, Sp, OpenBrace, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(D(3)), Sp, Mid, Sp, Op("cell"), Open, D(2), Caret,
                        Grp(F.Id("n")), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("p"), Close, Sp, CloseBrace,
                        Close, Sp, Leftrightarrow),
                    Row(2,
                        Tau, Sp, Eq, Sp, OpenBrace, Sp, OpenBrace, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(D(3)), Sp, Mid, Sp, Exists, Sp, F.Id("a"), Sp, InMacro, Sp,
                        F.Id("B"), Caret, Grp(F.Id("n"), Sp, Plus, Sp, D(1)), Comma, Sp, SemiSpace, Op("valid"),
                        Open, F.Id("n"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("a"), Close, Sp, Land, Sp,
                        Op("init"), Open, F.Id("a"), Close, Sp, Eq, Sp, F.Id("w"), Sp, Land, Sp, Op("decode"),
                        Open, F.Id("n"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("a"), Close, Sp, Eq, Sp,
                        F.Id("p"), Sp, CloseBrace, Sp, Mid, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("B"), Caret,
                        Grp(F.Id("n")), Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Take all cells whose address begins with a given word "),
                    M(F.Id("w")),
                    Text(" of "),
                    M(F.Id("n")),
                    Text(" digits. These "),
                    M(D(8), Caret, Grp(F.Id("n"))),
                    Text(" sets are unit chairs, they tile the chair of side "),
                    M(D(2), Caret, Grp(F.Id("n"), Sp, Plus, Sp, D(1))),
                    Text(", and no other tiling exists. The addresses are thus determined by the shape "
                        + "of the chair alone, up to the names of the digits.")),
                Paragraph(
                    Text("That the classes form a tiling is seen by induction on "),
                    M(F.Id("n")),
                    Text(", one digit at a time. Uniqueness is the case "),
                    M(F.Id("d"), Sp, Eq, Sp, D(3)),
                    Text(" of "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff"),
                    Text(". For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(" there is one empty word and one piece."))),
            Theorem("keystone-istiling-barechair-iff", "isTiling_bareChair_iff", "The eight pieces are forced",
                Rows(
                    Row(0,
                        Forall, Open, Tau, Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Caret,
                        Grp(D(3)), Close, Close, Comma),
                    Row(1,
                        Op("IsTiling"), Open, Tau, Comma, Sp, OpenBrace, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(D(3)), Sp, Mid, Sp, Op("cell"), Open, D(2), Comma, Sp,
                        F.Id("p"), Close, Sp, CloseBrace, Close, Sp, Leftrightarrow),
                    Row(2,
                        Tau, Sp, Eq, Sp, OpenBrace, Sp, OpenBrace, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(D(3)), Sp, Mid, Sp, Exists, Sp, F.Id("u"), Sp, InMacro, Sp,
                        Mathbb, Grp(F.Id("Z")), Caret, Grp(D(3)), Comma, Sp, SemiSpace, Op("cell"), Open, D(1),
                        Comma, Sp, F.Id("u"), Close, Sp, Land, Sp, Op("place"), Open, D(1), Comma, Sp,
                        F.Id("i"), Comma, Sp, F.Id("u"), Close, Sp, Eq, Sp, F.Id("p"), Sp, CloseBrace, Sp, Mid,
                        Sp, F.Id("i"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("i"),
                        Sp, Lt, Sp, D(8), Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("cell"), Open, F.Id("s"), Comma, Sp, F.Id("p"), Close),
                    Text(" says that "),
                    M(F.Id("p")),
                    Text(" lies in the chair of side "),
                    M(D(2), F.Id("s")),
                    Text(" with the upper corner cube removed, and "),
                    M(Op("place"), Open, D(1), Comma, Sp, F.Id("i"), Comma, Sp, F.Id("u"), Close),
                    Text(" is the position of the cell "),
                    M(F.Id("u")),
                    Text(" of a unit chair in the "),
                    M(F.Id("i")),
                    Text("-th of eight placements. Both are defined in "),
                    Ref("D5/S3/Combinatorics/Polycubes/BareChair"),
                    Text(", where "),
                    Ref("D5/S3/Combinatorics/Polycubes/BareChair.subdivision"),
                    Text(" shows that the eight placed chairs cover every cell of the chair of side "
                        + "four exactly once. The present statement adds that no other tiling exists. In "
                        + "Lean the triples of "),
                    Ref("D5/S3/Combinatorics/Polycubes/BareChair"),
                    Text(" are nested pairs, and the points of "),
                    M(Mathbb, Grp(F.Id("Z")), Caret, Grp(D(3))),
                    Text(" are translated to them coordinate by coordinate.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/BareChair")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses")),
        ]));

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

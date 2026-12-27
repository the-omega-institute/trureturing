using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class DoublingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Outside dimension two, a region that is bounded on one side in every coordinate direction "
            + "has as many tilings by chairs as the same region enlarged by a power of two.",
        H("The Doubling Theorem for Chair Tilings"),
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
                Text("A tiling of a region "),
                M(F.Id("F")),
                Text(" gives a tiling of the region of double size, by one application of "),
                M(Op("dissect")),
                Text(". Are there other tilings of the larger region? In the plane there are many. In "
                    + "every other dimension there are none, as long as the region does not extend to "
                    + "infinity on both sides of some coordinate direction.")),
            Theorem("keystone-mem-iterate-double-iff",
                "mem_iterate_double_iff", "The cells of an enlarged region",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("F"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Open,
                        F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Sp, InMacro,
                        Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Comma),
                    Row(1,
                        F.Id("x"), Sp, InMacro, Sp, Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("F"), Close,
                        Sp, Leftrightarrow, Sp, Open, Lfloor, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Slash,
                        D(2), Caret, Grp(F.Id("k")), Sp, Rfloor, Close, Underscore, Grp(F.Id("i")), Sp, InMacro,
                        Sp, F.Id("F"))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Enlarging "),
                    M(F.Id("k")),
                    Text(" times replaces the cell "),
                    M(F.Id("z")),
                    Text(" by the "),
                    M(D(2), Caret, Grp(F.Id("k"), F.Id("d"))),
                    Text(" cells "),
                    M(F.Id("x")),
                    Text(" with "),
                    M(
                        D(2), Caret, Grp(F.Id("k")), F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Leq, Sp,
                        F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("k")), Open,
                        F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, D(1), Close),
                    Text(" for all "),
                    M(F.Id("i")),
                    Text("."))),
            Theorem("keystone-iterate-dissect-bijon",
                "iterate_dissect_bijOn", "Doubling keeps the number of tilings",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        F.Id("d"), Sp, Neq, Sp, D(2), Close, Open, F.Id("F"), Sp, Subseteq, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, Op("BddBelow"), Open, OpenBrace, Sp,
                        F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("F"), Sp, CloseBrace, Close, Sp, Lor, Sp, Op("BddAbove"), Open, OpenBrace, Sp,
                        F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("F"), Sp, CloseBrace, Close, Close, Sp, Rightarrow, Sp, Forall, Open, F.Id("k"),
                        Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
                    Row(2,
                        Op("BijOn"), Open, Op("dissect"), Caret, Grp(F.Id("k")), Comma, Sp, OpenBrace, Sp, Tau,
                        Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, F.Id("F"), Close, Sp, CloseBrace,
                        Comma, Sp, OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp,
                        Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("F"), Close, Close, Sp, CloseBrace,
                        Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    M(Op("BijOn"), Open, F.Id("f"), Comma, Sp, F.Id("A"), Comma, Sp, F.Id("B"), Close),
                    Text(" says that "),
                    M(F.Id("f")),
                    Text(" restricts to a bijection from "),
                    M(F.Id("A")),
                    Text(" onto "),
                    M(F.Id("B")),
                    Text(". The hypothesis says that in every coordinate direction the entries of the "
                        + "cells of "),
                    M(F.Id("F")),
                    Text(" are bounded below or bounded above. Finite sets and subsets of an orthant "
                        + "are examples.")),
                Paragraph(
                    Text("In particular "),
                    M(F.Id("F")),
                    Text(" and all its enlargements have the same number of tilings, finite or "
                        + "infinite. A region that has no tiling does not acquire one by enlargement.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(3)),
                    Text(" the region has an outermost block, all neighbours of which on one side are "
                        + "empty. By "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock"),
                    Text(" this block contains a piece, and then the same holds for the next blocks. So "
                        + "every block contains a piece, and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks"),
                    Text(" applies. For "),
                    M(F.Id("d"), Sp, Eq, Sp, D(1)),
                    Text(" a chair is a single cell and every region has exactly one tiling.")),
                Paragraph(
                    Text("Both hypotheses are needed. For "),
                    M(F.Id("d"), Sp, Eq, Sp, D(2)),
                    Text(" see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane"),
                    Text(". For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(3)),
                    Text(" let "),
                    M(F.Id("F")),
                    Text(" be the whole space "),
                    M(Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                    Text(", which has a tiling because each of its "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" orthants has one. Translate a tiling "),
                    M(Op("dissect"), Open, Tau, Close),
                    Text(" by one unit along a coordinate axis. No piece of the translated tiling lies "
                        + "in a block "),
                    M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                    Text(", so this tiling of "),
                    M(Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                    Text(" is not obtained from the rule. The last example was checked by hand and is "
                        + "not compiled in Lean."))),
            Theorem("keystone-insert-dissect-bijon",
                "insert_dissect_bijOn", "Doubling a region without one cell",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Comma, Sp, SemiSpace, F.Id("d"), Sp, Neq, Sp, D(2), Close,
                        Open, F.Id("F"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Open, F.Id("z"), Sp, InMacro, Sp, F.Id("F"), Close, Open, F.Id("y"), Sp, InMacro, Sp,
                        D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Close, Comma, Sp,
                        SemiSpace, Op("Finite"), Open, F.Id("F"), Close, Sp, Rightarrow),
                    Row(1,
                        Op("BijOn"), Open, Tau, Sp, Mapsto, Sp, OpenBrace, Sp, Open, D(2), F.Id("z"), Sp, Plus,
                        Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Close, Sp, Setminus, Sp, OpenBrace, Sp,
                        F.Id("y"), Sp, CloseBrace, Sp, CloseBrace, Sp, Cup, Sp, Op("dissect"), Open, Tau, Close,
                        Comma),
                    Row(2,
                        OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, F.Id("F"), Sp,
                        Setminus, Sp, OpenBrace, Sp, F.Id("z"), Sp, CloseBrace, Close, Sp, CloseBrace, Comma,
                        Sp, OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, Op("double"),
                        Open, F.Id("F"), Close, Sp, Setminus, Sp, OpenBrace, Sp, F.Id("y"), Sp, CloseBrace,
                        Close, Sp, CloseBrace, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Remove one cell "),
                    M(F.Id("y")),
                    Text(" from the enlarged region. It lies in the block of a cell "),
                    M(F.Id("z")),
                    Text(" of "),
                    M(F.Id("F")),
                    Text(". Every tiling of what remains contains the chair "),
                    M(
                        Open, D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Close, Sp,
                        Setminus, Sp, OpenBrace, Sp, F.Id("y"), Sp, CloseBrace),
                    Text(", and the other pieces are the dissection of a tiling of "),
                    M(F.Id("F")),
                    Text(" without "),
                    M(F.Id("z")),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(3)),
                    Text(" the blocks other than "),
                    M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                    Text(" are treated from the outside, each one from a side that does not contain the "
                        + "damaged block behind it. At the end all neighbours of the damaged block "
                        + "are saturated, and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock"),
                    Text(" applies to it from every side. The proof uses that "),
                    M(F.Id("F")),
                    Text(" is finite.")),
                Paragraph(
                    Text("By induction one obtains the tilings of a cube from which one cell was "
                        + "removed, see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff"),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece")),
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

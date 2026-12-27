using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class ForcedPieceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In dimension three or more, a covered block of side two contains a chair as soon as the "
            + "neighbouring blocks on one side are nearly closed.",
        H("A Chair Forced into a Block"),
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
                Text("In the plane a large L-shaped region can be tiled by L-trominoes in ways that "
                    + "ignore every division into blocks. From dimension three on this freedom "
                    + "disappears. The reason is a local statement about one block and its neighbours. "
                    + "Let "),
                M(Tau),
                Text(" be a set of pairwise disjoint unit chairs. Call the block "),
                M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                Text(" saturated when at most one of its cells is covered by chairs of "),
                M(Tau),
                Text(" that are not contained in it. A block that contains a chair of "),
                M(Tau),
                Text(" is saturated for "),
                M(F.Id("d"), Sp, Geq, Sp, D(2)),
                Text(", because the chair leaves only one cell free, and so is a block that meets no "
                    + "chair.")),
            Theorem("keystone-exists-piece-subset-evenblock",
                "exists_piece_subset_evenBlock", "A block behind saturated blocks contains a chair",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(3), Sp, Leq, Sp, F.Id("d"), Close, Open, Tau, Sp, Subseteq, Sp, Op("Set"), Open,
                        Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Close, Open, F.Id("z"), Sp,
                        InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Open, F.Id("s"), Sp,
                        InMacro, Sp, OpenBrace, Sp, D(1), Comma, Sp, Minus, Sp, D(1), Sp, CloseBrace, Caret,
                        Grp(F.Id("d")), Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp, SemiSpace, Op("IsChair"),
                        Open, F.Id("T"), Close, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("S"), Comma, Sp,
                        F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp, SemiSpace, F.Id("S"), Sp, Neq, Sp,
                        F.Id("T"), Sp, Rightarrow, Sp, Op("Disjoint"), Open, F.Id("S"), Comma, Sp, F.Id("T"),
                        Close, Close),
                    Row(1,
                        Land, Sp, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, D(2), F.Id("z"), Sp, Plus, Sp,
                        F.Id("Q"), Underscore, Grp(F.Id("d")), Comma, Sp, SemiSpace, Exists, Sp, F.Id("T"), Sp,
                        InMacro, Sp, Tau, Comma, Sp, SemiSpace, F.Id("x"), Sp, InMacro, Sp, F.Id("T"), Close),
                    Row(1,
                        Land, Sp, Open, Forall, Sp, F.Id("z"), Apos, Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")),
                        Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("z"), Apos, Sp, Neq, Sp, F.Id("z"),
                        Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, F.Id("z"), Apos,
                        Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Lor,
                        Sp, F.Id("z"), Apos, Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("z"), Underscore,
                        Grp(F.Id("i")), Sp, Plus, Sp, F.Id("s"), Underscore, Grp(F.Id("i")), Close, Sp,
                        Rightarrow),
                    Row(3,
                        Lvert, Sp, OpenBrace, Sp, F.Id("x"), Sp, InMacro, Sp, D(2), F.Id("z"), Apos, Sp, Plus,
                        Sp, F.Id("Q"), Underscore, Grp(F.Id("d")), Sp, Mid, Sp, Exists, Sp, F.Id("T"), Sp,
                        InMacro, Sp, Tau, Comma, Sp, SemiSpace, F.Id("x"), Sp, InMacro, Sp, F.Id("T"), Sp, Land,
                        Sp, Neg, Open, F.Id("T"), Sp, Subseteq, Sp, D(2), F.Id("z"), Apos, Sp, Plus, Sp,
                        F.Id("Q"), Underscore, Grp(F.Id("d")), Close, Sp, CloseBrace, Sp, Rvert, Sp, Leq, Sp,
                        D(1), Close),
                    Row(2,
                        Rightarrow, Sp, Exists, Sp, F.Id("T"), Sp, InMacro, Sp, Tau, Comma, Sp, SemiSpace,
                        F.Id("T"), Sp, Subseteq, Sp, D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The vector "),
                    M(F.Id("s")),
                    Text(" chooses one of the "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" orthant directions. The Lean statement stores the sign "),
                    M(F.Id("s"), Underscore, Grp(F.Id("i"))),
                    Text(" as a truth value, true for "),
                    M(D(1)),
                    Text(". The "),
                    M(D(2), Caret, Grp(F.Id("d")), Sp, Minus, Sp, D(1)),
                    Text(" blocks "),
                    M(D(2), F.Id("z"), Apos, Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                    Text(" are the neighbours of the given block in this direction, and they are "
                        + "assumed to be saturated. The other neighbours may be arbitrary.")),
                Paragraph(
                    Text("Outline of the proof. A reflection reduces the claim to "),
                    M(F.Id("z"), Sp, Eq, Sp, D(0)),
                    Text(" and "),
                    M(F.Id("s"), Sp, Eq, Sp, Minus, Sp, Mathbf, Grp(D(1))),
                    Text(". Suppose that no chair lies in the block. A chair that covers one of its "
                        + "cells then sticks out of the block. If it sticks out into a neighbour of the "
                        + "given kind and extends over two cells of the block, it reaches several cells "
                        + "of saturated neighbours, although it misses only one cell of the cube around "
                        + "it. This contradiction shows that such chairs meet the block in one cell. "
                        + "Starting at the corner of the block next to the neighbours one finds two such "
                        + "chairs at adjacent cells, say in direction "),
                    M(F.Id("i")),
                    Text(". Each of the neighbours in the directions "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(F.Id("l")),
                    Text(" and in the diagonal direction of "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(F.Id("l")),
                    Text(" would receive a cell from both of them, unless one of the two is missing "
                        + "there. That makes three missing cells for two chairs, but every chair misses "
                        + "only one.")),
                Paragraph(
                    Text("The argument uses three different directions "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(", "),
                    M(F.Id("l")),
                    Text(", and dimension two is a true exception. If the statement held for "),
                    M(F.Id("d"), Sp, Eq, Sp, D(2)),
                    Text(", working through the blocks of a bounded region from one corner would give a "
                        + "chair in every block, and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks"),
                    Text(" would give as many tilings of "),
                    M(Op("double"), Open, F.Id("F"), Close),
                    Text(" as of "),
                    M(F.Id("F")),
                    Text(". The numbers in "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane"),
                    Text(" contradict this.")),
                Paragraph(
                    Text("A region that is bounded on one side in every coordinate direction has blocks "
                        + "with nothing behind them. From there the statement propagates from block to "
                        + "block. This is how "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn"),
                    Text(" is proved.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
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

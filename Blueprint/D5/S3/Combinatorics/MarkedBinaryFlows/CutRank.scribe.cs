using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class CutRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational rank of the decoded two-replica character matrix.",
        H("A normal form for signed cut matrices"),
        Blocks(
            Paragraph(Text("The star denotes the algebraic dual over the indicated field. "
                + "For a set of states, Option consists of the tagged states some and the "
                + "failed decode none. Rank is the dimension of the image of the matrix map "
                + "from the finite column space into the space of rational functions on the rows.")),
            Describe.Lean(DescribeId.Create("raw-cut-normal-form-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState"),
                H("Exact rational rank with zero padding and signed copies"),
                StatementSource.FromAuthor(RawFourStateStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The column section embeds the model column states in "
                    + "the finite column set, forcing the label space and right vector space "
                    + "to be finite. The left space may be infinite because each model row "
                    + "depends only on its label and its character on the finite right space. "
                    + "After compression, the row section only needs to represent every label "
                    + "and every distinct row character in the range of the replica pairing. "
                    + "The displayed column section uses every raw evaluation state as a "
                    + "simple sufficient choice. The same lower-bound argument only needs a "
                    + "finite evaluation family whose character submatrix has full rank, so "
                    + "duplicate raw columns can be removed when such a spanning family is "
                    + "supplied. With all model spaces trivial, dropping either the compressed "
                    + "row coverage or the raw column coverage lets a decoder always fail on "
                    + "that side, making the matrix zero while the formula gives rank one. "
                    + "Distinct character rows are orthogonal within each block. The decoders "
                    + "give the upper bound, and their sections recover a signed copy of the "
                    + "character table for the reverse bound."))),
                DescribeRole.Theorem))));

    private static Formula RawFourStateStatement()
    {
        var dSpace = F.Id("D");
        var uSpace = F.Id("U");
        var vSpace = F.Id("V");
        var mSet = F.Id("M");
        var nSet = F.Id("N");
        var pairing = F.Id("B");
        var iSpace = F.Id("I");
        var jSpace = F.Id("J");
        var i = F.Id("i");
        var j = F.Id("j");
        var d = F.Id("d");
        var e = F.Id("e");
        var u = F.Id("u");
        var v = F.Id("v");
        var x = F.Id("x");
        var y = F.Id("y");
        var m = F.Id("m");
        var n = F.Id("n");
        var s = F.Id("s");
        var t = F.Id("t");
        var r = F.Id("r");
        var c = F.Id("c");
        var matrix = F.Id("R");
        var sign = Operator("sgn");
        var crossed = Add(At(pairing, Indexed(u, D(1)), Indexed(v, D(2))),
            At(pairing, Indexed(u, D(2)), Indexed(v, D(1))));
        var pairingMap = Indexed(pairing, Operator("lin"));
        var replica = Call("replicaPairing", pairing);
        var compressedISpace = Indexed(iSpace, Operator("char"));
        var compress = Call("compress", pairing);
        var rankExponent = Add(Dimension(BinaryField, dSpace),
            Dimension(BinaryField, Seq(Operator("im"), Sp, pairingMap)));

        return Lines(
            Seq(Forall, Sp, dSpace, Comma, uSpace, Comma, vSpace, Quad, Sp,
                Say("vector spaces over"), BinaryField, Comma, Quad, Sp,
                Forall, Sp, mSet, Quad, Sp, Say("a set"), Comma, Quad, Sp,
                Forall, Sp, nSet, Quad, Sp, Say("a finite set"), Comma),
            Seq(Forall, Sp, pairing, Colon, uSpace, Times, Sp, vSpace, To, BinaryField,
                Quad, Sp, Say("bilinear"), Comma),
            Seq(pairingMap, Colon, uSpace, To, Sp, Dual(vSpace), Comma, Quad, Sp,
                Forall, Sp, x, InMacro, Sp, uSpace, Comma, y, InMacro, Sp, vSpace, Comma, Quad, Sp,
                At(At(pairingMap, x), y), Eq, At(pairing, x, y), Comma),
            Seq(iSpace, Colon, Eq, Square(dSpace), Times, Sp, Square(uSpace), Comma, Quad, Sp,
                jSpace, Colon, Eq, Square(dSpace), Times, Sp, Square(vSpace), Comma),
            Seq(compressedISpace, Colon, Eq, Square(dSpace), Times, Sp,
                Seq(Operator("im"), Sp, replica), Comma),
            Seq(Forall, Sp, u, InMacro, Sp, Square(uSpace), Comma, Sp,
                v, InMacro, Sp, Square(vSpace), Comma, Quad, Sp,
                At(At(replica, u), v), Eq, crossed, Comma),
            Seq(compress, Colon, iSpace, To, Sp, compressedISpace, Comma, Quad, Sp,
                Forall, Sp, Open, d, Comma, u, Close, InMacro, Sp, iSpace, Comma,
                At(compress, d, u), Eq, Open, d, Comma, At(replica, u), Close, Comma),
            Seq(Forall, Sp, Operator("row"), Colon, mSet, To, Call("Option", iSpace), Comma, Quad, Sp,
                Operator("col"), Colon, nSet, To, Call("Option", jSpace), Comma),
            Seq(Forall, Sp, s, Colon, mSet, To, BinaryField, Comma, Quad, Sp,
                t, Colon, nSet, To, BinaryField, Comma),
            Seq(Forall, Sp, r, Colon, compressedISpace, To, Sp, mSet, Comma, Quad, Sp,
                c, Colon, jSpace, To, Sp, nSet, Comma, Quad, Sp, Say("with")),
            Seq(Open, Forall, Sp, i, InMacro, Sp, compressedISpace, Comma,
                    Call("map", compress, Call("row", At(r, i))), Eq,
                    Call("some", i), Close, Land,
                Open, Forall, Sp, j, InMacro, Sp, jSpace, Comma, Call("col", At(c, j)), Eq,
                    Call("some", j), Close, Comma),
            Seq(sign, Colon, BinaryField, To, Rationals, Comma, Quad, Sp,
                At(sign, D(0)), Eq, D(1), Comma, Quad, Sp, At(sign, D(1)), Eq, Minus, D(1), Comma),
            Seq(matrix, Colon, Eq, Call("rawFourState", pairing, Operator("row"), Operator("col"), s, t),
                InMacro, Seq(Rationals, Caret, Grp(mSet, Times, Sp, nSet)), Comma),
            Seq(Forall, Sp, Open, m, Comma, n, Close, InMacro, Sp, mSet, Times, Sp, nSet, Comma),
            Seq(Indexed(matrix, Seq(m, Comma, n)), Eq, D(0), Quad, Sp, Say("if"),
                Call("row", m), Eq, Operator("none"), Quad, Sp, Say("or"),
                Call("col", n), Eq, Operator("none"), Comma),
            Seq(Forall, Sp, Open, d, Comma, u, Close, InMacro, Sp, iSpace, Comma, Quad, Sp,
                Open, e, Comma, v, Close, InMacro, Sp, jSpace, Comma, Quad, Sp, Say("with")),
            Seq(Call("row", m), Eq, Call("some", Seq(Open, d, Comma, u, Close)), Quad, Sp,
                Say("and"), Call("col", n), Eq, Call("some", Seq(Open, e, Comma, v, Close)), Comma),
            Seq(Indexed(matrix, Seq(m, Comma, n)), Eq,
                Begin, Grp(F.Id("cases")),
                At(sign, At(s, m)), Thin, At(sign, crossed), Thin, At(sign, At(t, n)),
                Amp, Say("if"), d, Eq, e, RowBreak,
                D(0), Amp, Say("otherwise"),
                End, Grp(F.Id("cases")), Comma),
            Equal(At(Indexed(Operator("rank"), Rationals), matrix), Seq(D(4), Caret, Grp(rankExponent))));
    }

    private static Formula BinaryField => Indexed(Seq(Mathbb, Grp(F.Id("F"))), D(2));
    private static Formula Rationals => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Square(Formula space) => Seq(space, Caret, Grp(D(2)));
    private static Formula Dual(Formula space) => Seq(space, Caret, Grp(Star));
    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Dimension(Formula field, Formula space) =>
        Seq(Indexed(Operator("dim"), field), Thin, space);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Indexed(Formula symbol, Formula index) =>
        Seq(symbol, Underscore, Grp(index));

    private static Formula Lines(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Say(string words) =>
        Seq(F.Text, Grp([.. words.Split(' ').SelectMany(word => new[] { F.Id(word), Sp })]));
}

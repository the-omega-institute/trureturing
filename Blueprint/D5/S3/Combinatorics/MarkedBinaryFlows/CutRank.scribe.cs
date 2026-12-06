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
                + "failed decode none.")),
            Describe.Lean(DescribeId.Create("raw-cut-normal-form-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState"),
                H("Exact rational rank with zero padding and signed copies"),
                StatementSource.FromAuthor(RawFourStateStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The decoder sections ensure that every model row and "
                    + "column occurs. Each matching pair of interface labels gives a block whose "
                    + "distinct character rows are orthogonal. The side signs are rational units, "
                    + "so they preserve rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("systematic-cut-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank"),
                H("Cut rank in systematic coordinates"),
                StatementSource.FromAuthor(SystematicStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In systematic "
                    + "coordinates the two parity maps go from opposite information coordinates "
                    + "to parity coordinates across the cut. The restricted map pairs their "
                    + "kernels by evaluating A on those subspaces."))),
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
        var u = F.Id("u");
        var v = F.Id("v");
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
        var rankExponent = Add(Dimension(BinaryField, dSpace),
            Dimension(BinaryField, Seq(Operator("im"), Sp, pairingMap)));

        return Lines(
            Seq(Forall, Sp, dSpace, Comma, uSpace, Comma, vSpace, Quad, Sp,
                Say("finite vector spaces over"), BinaryField, Comma, Quad, Sp,
                Forall, Sp, mSet, Comma, nSet, Quad, Sp, Say("finite sets"), Comma),
            Seq(Forall, Sp, pairing, Colon, uSpace, Times, Sp, vSpace, To, BinaryField,
                Quad, Sp, Say("bilinear"), Comma),
            Seq(pairingMap, Colon, uSpace, To, Sp, Dual(vSpace), Comma, Quad, Sp,
                u, Mapsto, Sp, Open, v, Mapsto, Sp, At(pairing, u, v), Close, Comma),
            Seq(iSpace, Colon, Eq, Square(dSpace), Times, Sp, Square(uSpace), Comma, Quad, Sp,
                jSpace, Colon, Eq, Square(dSpace), Times, Sp, Square(vSpace), Comma),
            Seq(Forall, Sp, Operator("row"), Colon, mSet, To, Call("Option", iSpace), Comma, Quad, Sp,
                Operator("col"), Colon, nSet, To, Call("Option", jSpace), Comma),
            Seq(Forall, Sp, s, Colon, mSet, To, BinaryField, Comma, Quad, Sp,
                t, Colon, nSet, To, BinaryField, Comma),
            Seq(Forall, Sp, r, Colon, iSpace, To, Sp, mSet, Comma, Quad, Sp,
                c, Colon, jSpace, To, Sp, nSet, Comma, Quad, Sp, Say("with")),
            Seq(Open, Forall, Sp, i, InMacro, Sp, iSpace, Comma, Call("row", At(r, i)), Eq,
                    Call("some", i), Close, Land,
                Open, Forall, Sp, j, InMacro, Sp, jSpace, Comma, Call("col", At(c, j)), Eq,
                    Call("some", j), Close, Comma),
            Seq(sign, Colon, BinaryField, To, Rationals, Comma, Quad, Sp,
                At(sign, D(0)), Eq, D(1), Comma, Quad, Sp, At(sign, D(1)), Eq, Minus, D(1), Comma),
            Seq(matrix, Colon, Eq, Call("rawFourState", pairing, Operator("row"), Operator("col"), s, t),
                InMacro, Seq(Rationals, Caret, Grp(mSet, Times, Sp, nSet)), Comma),
            Seq(Say("entries for"), Open, m, Comma, n, Close, InMacro, Sp, mSet, Times, Sp, nSet, Colon),
            Seq(Indexed(matrix, Seq(m, Comma, n)), Eq,
                Begin, Grp(F.Id("cases")),
                At(sign, At(s, m)), Thin, At(sign, crossed), Thin, At(sign, At(t, n)), Amp,
                Seq(Begin, Grp(F.Id("aligned")), Amp, Say("if"), Call("row", m), Eq,
                    Call("some", Seq(Open, d, Comma, u, Close)),
                    RowBreak, Amp, Say("and"), Call("col", n), Eq,
                    Call("some", Seq(Open, d, Comma, v, Close)),
                    End, Grp(F.Id("aligned"))), RowBreak,
                D(0), Amp, Say("otherwise"),
                End, Grp(F.Id("cases")), Comma),
            Equal(At(Indexed(Operator("rank"), Rationals), matrix), Seq(D(4), Caret, Grp(rankExponent))));
    }

    private static Formula SystematicStatement()
    {
        var field = F.Id("K");
        var xSpace = F.Id("X");
        var tSpace = F.Id("T");
        var zSpace = F.Id("Z");
        var vSpace = F.Id("V");
        var m = F.Id("M");
        var a = F.Id("A");
        var p = F.Id("P");
        var block = F.Id("F");
        var restricted = F.Id("G");
        var x = F.Id("x");
        var t = F.Id("t");
        var f = F.Id("f");
        var kerM = Seq(Ker, Sp, m);
        var kerP = Seq(Ker, Sp, p);
        var dimensionTerm = Subtract(Subtract(Dimension(field, Seq(Open, xSpace, Times, Sp, tSpace, Close)),
            Dimension(field, kerM)), Dimension(field, kerP));

        return Lines(
            Seq(Forall, Sp, field, Quad, Sp, Say("field"), Comma),
            Seq(Forall, Sp, xSpace, Comma, tSpace, Comma, zSpace, Quad, Sp,
                Say("finite dimensional vector spaces over"), field, Comma, Quad, Sp,
                Forall, Sp, vSpace, Quad, Sp, Say("vector space over"), field, Comma),
            Seq(Forall, Sp, m, Colon, xSpace, To, Sp, vSpace, Comma, Quad, Sp,
                a, Colon, xSpace, To, Sp, Dual(tSpace), Comma, Quad, Sp,
                p, Colon, tSpace, To, Sp, zSpace, Quad, Sp, Say("linear"), Comma),
            Seq(Dual(p), Colon, Dual(zSpace), To, Sp, Dual(tSpace), Comma, Quad, Sp,
                f, Mapsto, Sp, f, Circ, Sp, p, Comma),
            Seq(block, Colon, Eq, Begin, Grp(F.Id("pmatrix")),
                a, Amp, Dual(p), RowBreak, m, Amp, D(0), End, Grp(F.Id("pmatrix")),
                Colon, xSpace, Times, Sp, Dual(zSpace), To, Sp, Dual(tSpace), Times, Sp, vSpace, Comma),
            Seq(restricted, Colon, kerM, To, Dual(Seq(Open, kerP, Close)), Comma, Quad, Sp,
                x, Mapsto, Sp, Open, t, Mapsto, Sp, At(At(a, x), t), Close, Comma),
            Equal(Dimension(field, Seq(Operator("im"), Sp, block)),
                Add(Seq(Open, dimensionTerm, Close), Dimension(field, Seq(Operator("im"), Sp, restricted)))));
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

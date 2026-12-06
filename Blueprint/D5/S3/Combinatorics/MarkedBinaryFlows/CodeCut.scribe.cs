using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class CodeCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational rank of the two-replica cut matrix of a binary code.",
        H("The raw four-state cut matrix"),
        Blocks(
            Describe.Lean(DescribeId.Create("raw-code-cut-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix"),
                H("Rational rank of the original table"),
                StatementSource.FromAuthor(RawMatrixStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kernels of the coordinate projections are the two "
                    + "supported subcodes. They intersect trivially, so their dimensions both "
                    + "subtract from the code dimension in the dimension of the common quotient. "
                    + "Here the star denotes the binary algebraic dual. A section of the "
                    + "quotient provides the representatives used to decode each block."))),
                DescribeRole.Theorem))));

    private static Formula RawMatrixStatement()
    {
        var left = F.Id("A");
        var right = F.Id("C");
        var code = F.Id("L");
        var pairing = F.Id("Q");
        var leftCode = Indexed(code, left);
        var rightCode = Indexed(code, right);
        var a = F.Id("a");
        var c = F.Id("c");
        var i = F.Id("i");
        var p = F.Id("p");
        var first = Indexed(p, D(1));
        var second = Indexed(p, D(2));
        var u = F.Id("u");
        var v = F.Id("v");
        var sign = Operator("sgn");
        var matrix = Call("rawMatrix", code, pairing);
        var cross = Call("cross", code, pairing);
        var exponent = Add(Subtract(Subtract(Dimension(code), Dimension(leftCode)), Dimension(rightCode)),
            Dimension(Seq(Operator("im"), Sp, cross)));

        return Lines(
            Seq(Forall, Sp, left, Comma, right, Quad, Sp, Say("finite vector spaces over"), BinaryField, Comma),
            Seq(Forall, Sp, code, Subseteq, Sp, left, Times, Sp, right, Quad, Sp, Say("linear subspace"), Comma),
            Seq(Forall, Sp, pairing, Colon, code, Times, Sp, code, To, BinaryField,
                Quad, Sp, Say("bilinear with"), Open, Forall, Sp, u, Comma, v, InMacro, Sp, code, Comma,
                At(pairing, u, v), Eq, At(pairing, v, u), Close, Comma),
            Seq(leftCode, Colon, Eq, Ker, RestrictedProjection(right, code), Comma, Quad, Sp,
                rightCode, Colon, Eq, Ker, RestrictedProjection(left, code), Comma),
            Seq(cross, Colon, leftCode, To, Sp, Seq(rightCode, Caret, Grp(Star)), Comma, Quad, Sp,
                u, Mapsto, Sp, Open, v, Mapsto, Sp, At(pairing, u, v), Close, Comma),
            Seq(sign, Colon, BinaryField, To, Rationals, Comma, Quad, Sp,
                At(sign, D(0)), Eq, D(1), Comma, Quad, Sp, At(sign, D(1)), Eq, Minus, D(1), Comma),
            Seq(matrix, InMacro, Seq(Rationals, Caret, Grp(Square(left), Times, Sp, Square(right))), Comma),
            Seq(Say("entries for"), a, InMacro, Sp, Square(left), Comma, Quad, Sp,
                c, InMacro, Sp, Square(right), Comma, Quad, Sp,
                Indexed(p, i), Colon, Eq, Open, Indexed(a, i), Comma, Indexed(c, i), Close,
                Quad, Sp, Open, i, Eq, D(1), Comma, D(2), Close, Comma),
            Seq(Indexed(matrix, Seq(a, Comma, c)), Eq,
                Begin, Grp(F.Id("cases")),
                At(sign, Seq(At(pairing, first, first), Plus, At(pairing, second, second), Plus,
                    At(pairing, first, second))),
                Amp, Say("if"), first, Comma, second, InMacro, Sp, code, RowBreak,
                D(0), Amp, Say("otherwise"),
                End, Grp(F.Id("cases")), Comma),
            Equal(At(Indexed(Operator("rank"), Rationals), matrix),
                Seq(D(4), Caret, Grp(exponent))));
    }

    private static Formula BinaryField => Indexed(Seq(Mathbb, Grp(F.Id("F"))), D(2));
    private static Formula Rationals => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Square(Formula space) => Seq(space, Caret, Grp(D(2)));
    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula RestrictedProjection(Formula target, Formula code) =>
        Seq(Open, Indexed(Operator("pr"), target), Bar, Underscore, Grp(code), Close);

    private static Formula Dimension(Formula space) =>
        Seq(Indexed(Operator("dim"), BinaryField), Thin, space);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Indexed(Formula symbol, Formula index) =>
        Seq(symbol, Underscore, Grp(index));

    private static Formula Lines(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Say(string words) =>
        Seq(F.Text, Grp([.. words.Split(' ').SelectMany(word => new[] { F.Id(word), Sp })]));
}

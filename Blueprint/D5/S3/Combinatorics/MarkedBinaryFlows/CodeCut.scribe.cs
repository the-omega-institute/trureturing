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
                    + "subtract from the finite code dimension to give the dimension of the "
                    + "common quotient. The left ambient vector space may be infinite. The "
                    + "right ambient space supplies the finite column index. Here the star "
                    + "denotes the binary algebraic dual. A section of the quotient provides "
                    + "the representatives used to decode each block. The row coverage "
                    + "required by the compressed normal form is obtained by composing the "
                    + "existing row encoder with a section of the replica-pairing range.")),
                    Paragraph(Text("Finiteness of the code is needed for the dimension "
                    + "subtraction. For the infinite graph of a surjective linear map onto "
                    + "one bit, the left-supported subcode is infinite and the right-supported "
                    + "subcode is trivial. With the zero pairing, the raw table has four "
                    + "nonzero columns of disjoint support. The natural-valued dimensions "
                    + "of the graph and its infinite kernel are both zero, which would give "
                    + "rank one in the displayed formula.")),
                    Paragraph(Text("Symmetry cancels the mixed terms within each diagonal "
                    + "evaluation in characteristic two and identifies the reverse cross "
                    + "term with the left-to-right pairing. On the full code with one bit "
                    + "on each side, the nonsymmetric form that multiplies the first "
                    + "argument's right bit by the second argument's left bit has zero "
                    + "left-to-right pairing. Its signed table has four orthogonal rows, "
                    + "so its rank is four while the displayed formula gives one."))),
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
        var p = F.Id("p");
        var first = Indexed(p, D(1));
        var second = Indexed(p, D(2));
        var u = F.Id("u");
        var v = F.Id("v");
        var x = F.Id("x");
        var y = F.Id("y");
        var sign = Operator("sgn");
        var matrix = Call("rawMatrix", code, pairing);
        var cross = Call("cross", code, pairing);
        var exponent = Add(Subtract(Subtract(Dimension(code), Dimension(leftCode)), Dimension(rightCode)),
            Dimension(Seq(Operator("im"), Sp, cross)));

        return Lines(
            Seq(Forall, Sp, left, Quad, Sp, Say("a vector space over"), BinaryField, Comma, Quad, Sp,
                Forall, Sp, right, Quad, Sp, Say("a finite vector space over"), BinaryField, Comma),
            Seq(Forall, Sp, code, Subseteq, Sp, left, Times, Sp, right,
                Quad, Sp, Say("a finite linear subspace"), Comma),
            Seq(Forall, Sp, pairing, Colon, code, Times, Sp, code, To, BinaryField,
                Quad, Sp, Say("bilinear with"), Open, Forall, Sp, u, Comma, v, InMacro, Sp, code, Comma,
                At(pairing, u, v), Eq, At(pairing, v, u), Close, Comma),
            Seq(leftCode, Colon, Eq, Ker, RestrictedProjection(right, code), Comma, Quad, Sp,
                rightCode, Colon, Eq, Ker, RestrictedProjection(left, code), Comma),
            Seq(cross, Colon, leftCode, To, Sp, Seq(rightCode, Caret, Grp(Star)), Comma, Quad, Sp,
                Forall, Sp, x, InMacro, Sp, leftCode, Comma, y, InMacro, Sp, rightCode, Comma, Quad, Sp,
                At(At(cross, x), y), Eq, At(pairing, x, y), Comma),
            Seq(sign, Colon, BinaryField, To, Rationals, Comma, Quad, Sp,
                At(sign, D(0)), Eq, D(1), Comma, Quad, Sp, At(sign, D(1)), Eq, Minus, D(1), Comma),
            Seq(matrix, InMacro, Seq(Rationals, Caret, Grp(Square(left), Times, Sp, Square(right))), Comma),
            Seq(Forall, Sp, a, InMacro, Sp, Square(left), Comma, Quad, Sp,
                c, InMacro, Sp, Square(right), Comma),
            Seq(Open, first, Comma, second, Close, Colon, Eq, Open,
                Open, Indexed(a, D(1)), Comma, Indexed(c, D(1)), Close, Comma,
                Open, Indexed(a, D(2)), Comma, Indexed(c, D(2)), Close, Close, Comma),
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

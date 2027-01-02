using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class FixedPointWindowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/FiniteRings/FixedPointWindows.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of coordinatewise affine maps over a finite field with a fixed point in a given set of points "
            + "depends only on the sizes of the shadows of that set on the sets of axes.",
        H("Coordinatewise Affine Maps with a Fixed Point in a Window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-point-windows-shadow-count"),
                DeclarationHandle.Create(Module + "card_fixedPoint_in_window"),
                H("Count by shadows"),
                StatementSource.FromAuthor(WindowFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A family (a, b) of pairs acts on points x with one coordinate for each axis i in I by sending "
                        + "x to the point with coordinates aᵢxᵢ + bᵢ. Slopes zero and one are allowed. The window W is "
                        + "any set of points, and its shadow on a set J of axes is the set of restrictions to J of the "
                        + "points of W. The shadow on the empty set of axes has one element if W is nonempty and none "
                        + "if W is empty.")),
                    Paragraph(Text(
                        "Let a map have a fixed point x in W, and let J be the set of axes with slope different from "
                        + "one. On an axis outside J the equation xᵢ + bᵢ = xᵢ gives bᵢ = 0, so the map is the identity "
                        + "there. On an axis in J the fixed value is unique, and bᵢ = (1 - aᵢ)xᵢ. The map is therefore "
                        + "determined by J, the slopes on J and the restriction of x to J, which lies in the shadow of "
                        + "W on J. Conversely, every set J, every choice of slopes other than one on J and every point "
                        + "of the shadow arise: extend the point to an element of W, which the resulting map fixes. "
                        + "There are (q - 1)^|J| choices of slopes for each J.")),
                    Paragraph(Text(
                        "When W is the set of all points, the shadow on J has q^|J| elements and the sum is "
                        + "(q(q - 1) + 1)^|I|, the size of the family of all coordinatewise affine maps with a fixed "
                        + "point.")),
                    Paragraph(Text(
                        "For a box with nonempty sides Sᵢ the sum equals the product over i in I of "
                        + "|Sᵢ|(q - 1) + 1, a remark that is not part of the Lean statement.")),
                    Paragraph(Text(
                        "The field enters through the fact that a - 1 is invertible for every a different from one. "
                        + "For a finite nontrivial ring with q elements, one axis and W the set of all points, the "
                        + "formula holds exactly when every nonzero element is a unit: slope a allows as many values "
                        + "of b as there are multiples (1 - a)x, and all q values occur only if 1 - a is a unit. Over "
                        + "the integers modulo 4 the formula would give 1 + 3·4 = 13, while only 11 maps have a fixed "
                        + "point, because slope 3 allows only the two even values of b. This remark is not part of the "
                        + "Lean statement."))),
                DescribeRole.Theorem))));

    private static readonly Formula K = F.Id("K");
    private static readonly Formula I = F.Id("I");
    private static readonly Formula J = F.Id("J");
    private static readonly Formula W = F.Id("W");
    private static readonly Formula q = F.Id("q");
    private static readonly Formula a = F.Id("a");
    private static readonly Formula b = F.Id("b");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula i = F.Id("i");

    private static Formula At(Formula symbol, Formula index) => Seq(symbol, Underscore, Grp(index));

    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Size(Formula value) => Seq(Left, Lvert, Sp, value, Right, Rvert);

    private static Formula Card(Formula value) => Seq(Lvert, Sp, value, Rvert);

    private static Formula Word(params Formula[] words) => Seq(F.Text, Grp([Sp, .. words]));

    private static Formula SetOf(Formula element, Formula condition) =>
        Seq(OpenBrace, element, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula SlopeCount() => Seq(Open, q, Minus, D(1), Close);

    private static Formula Setting() => Seq(
        Forall, Sp, K, Word(F.Id("finite"), Sp, F.Id("field")), Comma, Esc, q, Eq, Card(K), Comma, Esc,
        Forall, Sp, I, Word(F.Id("finite")), Comma, Esc);

    private static Formula MapsFixingPointOf(Formula window) => Size(SetOf(
        Seq(Open, At(a, i), Comma, At(b, i), Close, Underscore, Grp(i, InMacro, Sp, I), InMacro, Sp,
            Power(Seq(Open, K, Times, Sp, K, Close), I)),
        Seq(Exists, Sp, x, InMacro, Sp, window, Comma, Esc, Forall, Sp, i, InMacro, Sp, I, Comma, Esc,
            At(a, i), At(x, i), Plus, At(b, i), Eq, At(x, i))));

    private static Formula WindowFormula() => Disp(new Formula.Aligned([
        Seq(Setting(), Forall, Sp, W, Subseteq, Sp, Power(K, I), Colon),
        Seq(MapsFixingPointOf(W), Eq),
        Seq(Sum, Underscore, Grp(J, Subseteq, Sp, I), Sp, Power(SlopeCount(), Card(J)), Sp,
            Size(SetOf(Seq(x, Rvert, Underscore, Grp(J)), Seq(x, InMacro, Sp, W)))),
    ]));
}

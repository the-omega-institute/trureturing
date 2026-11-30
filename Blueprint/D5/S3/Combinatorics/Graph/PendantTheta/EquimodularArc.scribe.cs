using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PendantTheta;

internal sealed class EquimodularArcDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.";
    private static Formula Half => new Formula.Fraction(D(1), D(2));
    private static Formula RealType => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Interval => Seq(OpenBracket, D(0), Comma, Sp, Half, CloseBracket);
    private static Formula Parameter => F.Id("s");
    private static Formula Arc => Seq(Operatorname, Grp(F.Id("equimodularArc")));
    private static Formula Point => new Formula.Apply(Arc, [Parameter]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit arc of the pendant theta equimodular locus lies in the upper half-plane outside the shifted unit circle.",
        H("An equimodular arc for pendant theta graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("equimodular-arc"),
                DeclarationHandle.Create(Owner + "equimodularArc"),
                H("The interval parametrization"),
                StatementSource.FromAuthor(DefinitionFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The domain of equimodularArc is the closed real interval as a subtype and its codomain is the complex plane. "
                    + "In the coordinate formula, s denotes the underlying real value."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("equimodular-arc-spec"),
                DeclarationHandle.Create(Owner + "equimodular_arc_spec"),
                H("Continuity, injectivity, and location"),
                StatementSource.FromAuthor(TheoremFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Both radicands are positive throughout the interval. The real and imaginary coordinates are continuous, and the real coordinate s minus one determines the parameter. "
                        + "Writing r for the inner square root, the squared norm of one plus the arc point is 2 + r. "
                        + "The identity that r squared equals 5 minus 4 times s makes the squared norm of one plus twice the arc point equal to the square of 2 + r. "
                        + "Taking the nonnegative square root gives the stated equimodular equality.")),
                    Paragraph(Text(
                        "The outer square root gives a strictly positive imaginary part, and 2 + r places the point strictly outside the unit circle centered at minus one. "
                        + "The parameter one quarter witnesses the open-interval clause. The arc supplies the geometric part of the pendant theta limit-set argument."))),
                DescribeRole.Theorem))));

    private static Formula DefinitionFormula()
    {
        var s = Parameter;
        var inner = Seq(Sqrt, Grp(D(5), Sp, Minus, Sp, D(4), Sp, s));
        var height = Seq(Sqrt, Grp(D(2), Sp, Minus, Sp,
            new Formula.Power(s, D(2)), Sp, Plus, Sp, inner));
        return Disp(Seq(Forall, Sp, Open, s, Colon, Sp, Interval, Close, Comma, Sp,
            Point, Sp, Eq, Sp, Open, s, Sp, Minus, Sp, D(1), Close,
            Sp, Plus, Sp, F.Id("i"), Sp, height));
    }

    private static Formula TheoremFormula()
    {
        var shiftedNorm = new Formula.Norm(Seq(D(1), Sp, Plus, Sp, Point));
        var doubledNorm = new Formula.Norm(Seq(D(1), Sp, Plus, Sp, D(2), Sp, Point));
        var imaginaryPart = Call("Im", Point);
        var openInterval = Seq(Open, D(0), Comma, Sp, Half, Close);
        return Disp(new Formula.Aligned([
            Seq(Call("Continuous", Arc), Sp, Land, Sp, Call("Injective", Arc), Sp, Land),
            Seq(Open, Forall, Sp, Open, Parameter, Colon, Sp, Interval, Close, Comma, Sp,
                new Formula.Power(shiftedNorm, D(2)), Sp, Eq, Sp, doubledNorm, Sp, Land, Sp,
                D(0), Sp, Lt, Sp, imaginaryPart, Sp, Land, Sp,
                D(1), Sp, Lt, Sp, shiftedNorm, Close, Sp, Land),
            Seq(Open, Exists, Sp, Open, Parameter, Colon, Sp, Interval, Close, Comma, Sp,
                Open, Parameter, Colon, Sp, RealType, Close, Sp, InMacro, Sp, openInterval, Close)
        ]));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}

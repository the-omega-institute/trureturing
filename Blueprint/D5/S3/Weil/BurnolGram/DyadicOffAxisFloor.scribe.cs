using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.BurnolGram;

internal sealed class DyadicOffAxisFloorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The native dyadic density has a quantitative transform floor with a cutoff "
            + "depending only on the real coordinate of the complex frequency.",
        H("A Real-Coordinate Dyadic Transform Floor"),
        Blocks(Describe.Lean(
            DescribeId.Create("pole-multiplied-dyadic-floor"),
            DeclarationHandle.Create(
                "D5/S3/Weil/BurnolGram/DyadicOffAxisFloor.pole_multiplied_dyadic_floor"),
            H("The exact pole factor and a quadratic tail"),
            StatementSource.FromAuthor(FloorFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Write z=x+iy and let Phi_R be the Fourier-Laplace "
                    + "transform, with kernel exp(i z t), of dyadicConvolutionDensity(2R). "
                    + "Its half-widths are R/2, R/4, R/8 and so on, and its transform "
                    + "is the convergent product of sinc(R z/2^j), starting at j=1. "
                    + "The removable value of each sinc at zero is one.")),
                Paragraph(Text("The identity norm(sin(x+iy))^2=sin(x)^2+sinh(y)^2 "
                    + "and abs(sinh(y))>=abs(y) give two factor estimates. The complex "
                    + "sinc norm dominates abs(sinc(x)), and each positive scaling "
                    + "of z has sinc norm at least abs(y)/norm(z). Thus the first J "
                    + "factors contribute the Jth power of that ratio.")),
                Paragraph(Text("For the tail, sinc(t)>=1-t^2/6 on the real axis. "
                    + "The sum of its dyadic quadratic deficits after the first J "
                    + "factors is exactly (R x)^2/(18 times 4^J). A finite product "
                    + "of one minus nonnegative deficits is at least one minus their "
                    + "sum. Under the stated cutoff this sum is at most 1/18. "
                    + "Pass the finite lower bound to the native product limit and "
                    + "multiply by the exact norm of z^2+1/4.")),
                Paragraph(Text("The quadratic bracket is at least 17/18 and places "
                    + "no upper bound on abs(Im z). The ratio is zero at z=0, with "
                    + "the zeroth power equal to one; the inequality therefore "
                    + "includes the origin and J=0. For a nonreal frequency away "
                    + "from plus or minus i/2 the lower bound is positive. "
                    + "The factor norm(z^2+1/4) must be retained on the imaginary axis.")),
                Paragraph(Text("This is an analytic estimate for the multiplied "
                    + "transform. A time-side pole-killed Weil test requires its "
                    + "own derivative, support and Fourier identities. The estimate "
                    + "establishes no Gram positivity. Applications to complete "
                    + "spectral sums must preserve analytic multiplicities, justify "
                    + "summability, and distinguish ordinary complex squares from "
                    + "squared norms."))),
            DescribeRole.Theorem))));

    private static Formula FloorFormula()
    {
        Formula r = F.Id("R");
        Formula z = F.Id("z");
        Formula j = F.Id("J");
        Formula pole = Add(Pow(z, D(2)), Frac(D(1), D(4)));
        Formula deficit = Frac(Pow(Multiply(r, Call("re", z)), D(2)),
            Multiply(D(1, 8), Pow(D(4), j)));
        Formula ratio = Frac(Call("abs", Call("im", z)), Call("norm", z));
        Formula lhs = Multiply(Multiply(
            new Formula.Binary(D(1), FormulaBinaryOperator.Subtract, deficit),
            Call("norm", pole)), Pow(ratio, j));
        Formula transform = Call("densityFourierLaplace",
            Call("dyadicConvolutionDensity", Multiply(D(2), r)), z);
        Formula rhs = Call("norm", Multiply(pole, transform));
        Formula cutoff = new Formula.Relation(Multiply(r, Call("abs", Call("re", z))),
            FormulaRelationOperator.LessThanOrEqual, Pow(D(2), j));
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("R", Call("Real"))],
            new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, r),
                FormulaLogicOperator.Implies,
                new Formula.BindMany(FormulaQuantifier.ForAll,
                    [Bound("z", Call("Complex")), Bound("J", Call("Natural"))],
                    new Formula.Logic(cutoff, FormulaLogicOperator.Implies,
                        new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs))))));
    }

    private static Formula Pow(Formula x, Formula y) => new Formula.Power(x, y);
    private static Formula Frac(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
}

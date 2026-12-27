using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class TwistedModesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/TwistedModes.";

    private static readonly Formula
        e = F.Id("e"), h = F.Id("h"), i = F.Id("i"), k = F.Id("k"), m = F.Id("m"), n = F.Id("n"),
        r = F.Id("r"), u = F.Id("u"), v = F.Id("v"), K = F.Id("K");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Products of a cosine or sine in the horizontal direction and an exponential in the vertical "
          + "direction form a basis of the twisted functions on a Klein-bottle grid, and the square of the "
          + "reference operator is diagonal in this basis.",
        H("Trigonometric modes on the Klein-bottle grid"),
        Blocks(
            Paragraph(Text("Fix a sign h and a phase κ, and consider the complex functions f on the integer points "
                + "of the plane with f(u+n,v) = h f(u,v) and f(−u,v+m) = κ f(u,v). For h = κ = 1 these are "
                + "the functions on the Klein-bottle grid, in which (u,v) is identified with (u+n,v) and "
                + "with (−u,v+m). The space of all these functions is written K(h,κ).")),
            Paragraph(Text("On a torus one would use plane waves. Here the second condition reflects the horizontal "
                + "direction, so the plane waves with the horizontal wave numbers θ and −θ have to be "
                + "combined to a cosine or a sine. Which of the two is allowed depends on the parity of the "
                + "vertical wave number.")),
            Definition("vertical-wave-number", "phi", "Vertical wave numbers",
                Rows(
                    Seq(Every(Naturals, m, k), Every(Reals, Alpha), At(Sub(Varphi, k), Alpha), Sp, Eq, Sp,
                        Open, Alpha, Sp, Plus, Sp, F.Pi, Sp, k, Close, Sp, Slash, Sp, m)),
                Paragraph(Text("If κ is the exponential of iα, then the exponential of i m φ is κ for even k and −κ "
                    + "for odd k."))),
            Definition("horizontal-angles", "theta", "Horizontal angles",
                Rows(
                    Seq(Every(Naturals, n, k), Every(Complexes, h), D(1), Sp, Leq, Sp, n, Sp, Rightarrow),
                    Seq(Quad, Sp, Tht(h, k), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, OpenBrace, Sp, Theta,
                        Sp, InMacro, Sp, OpenBracket, D(0), Comma, F.Pi, CloseBracket, Sp, Mid, Sp, e, Caret,
                        Grp(i, Sp, n, Sp, Theta), Sp, Eq, Sp, h, Sp, CloseBrace, Comma, Sp, Amp, Sp, k, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, RowBreak, Sp, OpenBrace, Sp, Theta, Sp, InMacro, Sp,
                        Open, D(0), Comma, F.Pi, Close, Sp, Mid, Sp, e, Caret, Grp(i, Sp, n, Sp, Theta), Sp,
                        Eq, Sp, h, Sp, CloseBrace, Comma, Sp, Amp, Sp, k, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp,
                        End, Grp(F.Id("cases")))),
                Paragraph(Text("This finite set depends on k only through its parity. The endpoints 0 and π are "
                    + "excluded for odd k because the sine vanishes there."))),
            Definition("twisted-mode", "kleinMode", "The modes",
                Rows(
                    Seq(Every(Naturals, m, k), Every(Reals, Alpha, Theta), Every(Integers, u, v)),
                    Seq(Quad, Sp, Md(k, Theta), Open, u, Comma, v, Close, Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, Op("cos"), Open, Theta, Sp, u, Close, Thin, e, Caret, Grp(i,
                        Sp, At(Sub(Varphi, k), Alpha), Sp, v), Comma, Sp, Amp, Sp, k, Sp, F.Text, Grp(Sp,
                        F.Id("even")), Sp, RowBreak, Sp, F.Sin, Open, Theta, Sp, u, Close, Thin, e, Caret,
                        Grp(i, Sp, At(Sub(Varphi, k), Alpha), Sp, v), Comma, Sp, Amp, Sp, k, Sp, F.Text,
                        Grp(Sp, F.Id("odd")), Sp, End, Grp(F.Id("cases")))),
                Paragraph(Text("Under (u,v) ↦ (−u,v+m) the cosine is unchanged and the sine changes its sign. This "
                    + "compensates the sign in the vertical factor."))),
            Theorem("basis-of-twisted-modes", "klein_mode_basis", "The modes are a basis of eigenvectors",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, Every(Seq(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace), h),
                        Every(Reals, Alpha), Every(Complexes, Kappa), Kappa, Sp, Eq, Sp, e, Caret, Grp(i, Sp,
                        Alpha), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Open, Sp, Md(k, Theta), Sp, Mid, Sp, D(0), Sp, Leq, Sp, k, Sp, Lt,
                        Sp, D(2), m, Comma, SemiSpace, Theta, Sp, InMacro, Sp, Tht(h, k), Sp, Close, Sp,
                        F.Text, Grp(Sp, F.Id("is"), Sp, F.Id("a"), Sp, F.Id("basis"), Sp, F.Id("of"), Sp), Sp,
                        Kl(h, Kappa)),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp,
                        Rightarrow, Sp, Forall, Sp, k, Sp, Lt, Sp, D(2), m, Comma, SemiSpace, Every(Tht(h, k),
                        Theta)),
                    Seq(Quad, Quad, Quad, Sp, Open, Sp, Dop(Seq(h, Comma, Kappa), r), Sp, Close, Caret,
                        Grp(D(2)), Sp, Md(k, Theta), Sp, Eq, Sp, Open, Sp, D(4), Sp, Op("cos"), Caret,
                        Grp(D(2)), Sp, Theta, Sp, Plus, Sp, D(4), Sp, Op("cos"), Caret, Grp(D(2)), Sp,
                        At(Sub(Varphi, k), Alpha), Sp, Close, Thin, Md(k, Theta), Sp, Close, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Op("dim"), Sp, Kl(h, Kappa), Sp, Eq, Sp, n, m)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The operator D with the argument r is the hopping operator of the reference weight. "
                    + "For even n this weight is 1 on the horizontal edges and (−1) to the power u on the "
                    + "vertical edges starting at (u,v). For odd n it is (−1) to the power v on the "
                    + "horizontal edges and 1 on the vertical edges. The operator sends a function to the "
                    + "sum of its four neighbouring values, multiplied by these signs.")),
                Paragraph(Text("A twisted function is determined by its values at the points with 0 ≤ u < "
                    + "n and 0 ≤ v < m, so the dimension is at most nm. The modes are linearly "
                    + "independent because different modes differ in the vertical wave number or in the "
                    + "horizontal angle. Counting the angles for even and odd k shows that there are nm "
                    + "of them.")),
                Paragraph(Text("The condition that h is 1 or −1 cannot be dropped. For f in the space the "
                    + "two gluing rules give κ h f(−u,v) = f(u+n,v+m) = κ f(−u−n,v) and f(−u,v) = h "
                    + "f(−u−n,v). So h² = 1 if κ and f are not zero. For every other h the space is zero, "
                    + "and its dimension is not nm.")),
                Paragraph(Text("In the square of the operator the terms that move once horizontally and once "
                    + "vertically cancel, because the flux is π. What remains is a double step in each "
                    + "direction, and a double step multiplies a mode by twice the cosine of the doubled "
                    + "angle. Adding the four returning paths gives the stated value."))))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula List(params Formula[] items) =>
        items.Aggregate((left, right) => Seq(left, Comma, Sp, right));

    private static Formula Every(Formula domain, params Formula[] variables) =>
        Seq(Forall, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Kl(Formula first, Formula second) =>
        Seq(Mathcal, Grp(K), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Dop(Formula first, Formula second) => At(Sub(F.Id("D"), first), second);

    private static Formula Tht(Formula first, Formula second) => At(Sub(F.Lambda, n), first, second);

    private static Formula Md(Formula first, Formula second) => Sub(e, Seq(first, Comma, second));
}

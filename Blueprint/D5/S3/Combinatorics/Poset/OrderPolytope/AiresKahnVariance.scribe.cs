using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class AiresKahnVarianceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/aireskahn2025balancingextensions");


    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The uniform marked coordinate satisfies Aires and Kahn's order-polytope variance bound.",
        H("Aires–Kahn Conjecture 12.8"),
        Blocks(Describe.Lean(
            DescribeId.Create("aires-kahn-conjecture-12-8-variance"),
            DeclarationHandle.Create(Module + ".airesKahn_conjecture_12_8_variance"),
            H("Aires–Kahn Conjecture 12.8"),
            StatementSource.FromAuthor(Disp(Equation())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                    Paragraph(Text("Let P be any finite partially ordered set and x any element of P. Sample F from "
                        + "Lebesgue volume restricted to the order polytope of P and divided by the volume of that "
                        + "polytope. Write H(x) for the mean of F(x). Write Win(x) for the mean of R(x) minus "
                        + "Q(x), where Q(x) is the largest strict predecessor coordinate, with default zero, and "
                        + "R(x) is the smallest strict successor coordinate, with default one.")),
                    Paragraph(Text("Equation (66) holds for this law. The slice covariance bound controls variance by the "
                        + "second moment of the insertion window. The deletion-window survival comparison bounds that "
                        + "second moment, and the length-biased deletion identities transfer it to the original measure."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("aires-kahn-variance-equality"),
                DeclarationHandle.Create(Module + ".airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross"),
                H("Equality in the variance bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Equality in (66) holds exactly when no element incomparable with x is comparable "
                        + "to any element comparable with x. Equivalently, no strict predecessor of x lies below "
                        + "an incomparable element and no strict successor lies above one.")),
                    Paragraph(Text("A cross-comparison gives a positive-volume box that enters the deletion region as "
                        + "the threshold increases. The resulting strict window moment bound gives strict variance "
                        + "inequality under the original uniform measure.")),
                    Paragraph(Text("Without cross-comparisons, the three coordinate blocks factor on each interior "
                        + "slice. Affine scaling makes the normalized gaps constant, and the deletion moment "
                        + "comparison is an equality. Both arguments allow empty blocks."))),
                DescribeRole.Theorem))));

    private static Formula Equation()
    {
        var x = FormulaDsl.Id("x");
        var h = Call("H", x);
        var w = Call("Win", x);
        var numerator = Seq(w, Sp, h, Open, D(1), Minus, h, Close);
        var denominator = Seq(D(2), Plus, w);
        return Seq(Call("Var", Call("F", x)), Sp, Leq, Sp,
            Frac, Grp(numerator), Grp(denominator));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}

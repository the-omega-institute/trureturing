using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class BinaryLudersInverseCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The inverse of the count-law matrix at the first informative length has explicit entries.",
        H("Inverse count coefficients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-luders-inverse-coefficients"),
                DeclarationHandle.Create(Module + "inverse_entries"),
                H("Signed and absolute inverse entries"),
                StatementSource.FromAuthor(Disp(Entries())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the signed identity, take n + 1 strictly ordered real nodes. Fix row j and omit its node. "
                        + "Write C for the inverse count matrix, P and Q for the signed and positive products, "
                        + "and gⱼ for the difference product. The factors (1 − λᵢ)z − λᵢ give the signed "
                        + "numerators. Divide the coefficient of zᵏ by n choose k and by the "
                        + "product of differences λⱼ − λᵢ over the omitted-node complement.")),
                    Paragraph(Text(
                        "Under H, every node is in [0, 1]. Replacing each factor by (1 − λᵢ)z + λᵢ and taking the absolute value of "
                        + "the difference product gives the absolute entries. Homogenizing the signed "
                        + "product and evaluating at (λ, 1 − λ) yields the Lagrange cardinal polynomial "
                        + "after division by the difference product. "
                        + "[Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)")),
                    Paragraph(Text(
                        "If all nodes have distinct fixed relative offsets at scale h and approach one "
                        + "common value, each gap product contributes hⁿ. At the limit the absolute "
                        + "numerators are the coefficients of a single binomial power. They sum to one, "
                        + "including at zero and one. For n ≥ 1, compare a column with a nonzero scaled "
                        + "limit to its neighbor. The products of corresponding entries are nonpositive, "
                        + "including at zero entries, so this contrast has order h⁻ⁿ."))),
                DescribeRole.Theorem))));

    private static Formula Entries()
    {
        var j = F.Id("j");
        var k = F.Id("k");
        var entry = new Formula.Subscript(F.Id("C"), Seq(j, k));
        var gap = new Formula.Subscript(F.Id("g"), j);
        var choose = Seq(Operatorname, Grp(F.Id("choose")), Open, F.Id("n"), Comma, k, Close);
        var coefficient = new Formula.Power(F.Id("z"), k);
        var extract = Seq(OpenBracket, coefficient, CloseBracket);
        return Seq(entry, Eq, new Formula.Fraction(
                Seq(extract, new Formula.Subscript(F.Id("P"), j)), Seq(choose, gap)),
            Quad, Land, Quad, Open, F.Id("H"), Quad, Rightarrow, Quad, new Formula.Absolute(entry), Eq, new Formula.Fraction(
                Seq(extract, new Formula.Subscript(F.Id("Q"), j)),
                Seq(choose, new Formula.Absolute(gap))), Close);
    }
}

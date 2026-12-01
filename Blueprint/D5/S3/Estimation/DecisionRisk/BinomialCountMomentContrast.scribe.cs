using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class BinomialCountMomentContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Repeated binary readings at a shared intensity reveal the first unmatched moment.",
        H("The first unmatched moment in binomial counts"),
        Blocks(Describe.Lean(
            DescribeId.Create("binomial-count-contrast"),
            DeclarationHandle.Create("D5/S3/Estimation/DecisionRisk/BinomialCountMomentContrast.count_contrast_at_first_unmatched_moment"),
            H("Signed cells and total variation"),
            StatementSource.FromAuthor(CountIdentities()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let m and d be nonnegative integers. At each of m sites take "
                    + "a real weight wᵢ and a real intensity yᵢ. Write M(j,k) for the sum of "
                    + "wᵢ yᵢʲ (1−yᵢ)ᵏ. Suppose M(l,0)=0 for every l<d, and put Δ=M(d,0). "
                    + "The signed count cell C(n,j) equals binom(n,j) M(j,n−j) for 0≤j≤n.")),
                Paragraph(Text("Every cell vanishes for n<d. At n=d the signed cell j equals "
                    + "binom(d,j) (−1)^(d−j) Δ. Half the sum of the absolute cell values is "
                    + "2^d |Δ| / 2. The identities allow signed weights, arbitrary real "
                    + "intensities, d=0, and Δ=0.")),
                Paragraph(Text("The recurrence M(j,k+1)=M(j,k)−M(j+1,k) propagates the "
                    + "vanishing moments to every lower total degree. On degree d it propagates "
                    + "the alternating sign. The absolute cell values then sum by the binomial theorem.")),
                Paragraph(Text("For two finite mixing probability laws on [0,1], take their "
                    + "weight difference on the union of their supports. Draw the intensity "
                    + "once and conditionally sample n independent Bernoulli trials. C(n,j) "
                    + "is the difference in probabilities of observing j successes. At d trials "
                    + "its half absolute sum is total variation. The sign of Δ fixes which "
                    + "count parity favors each law. For example, equal mass at 0 and 1 "
                    + "versus unit mass at 1/2 has Δ=1/4 at d=2. The signed count cells are "
                    + "1/4, −1/2 and 1/4, giving total variation 1/2."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula CountIdentities()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        var j = F.Id("j");
        var cell = Call("C", d, j);
        var sign = Seq(Open, Minus, D(1), Close, Caret, Grp(Subtract(d, j)));
        var half = Seq(Frac, Grp(D(1)), Grp(D(2)));
        var mass = Seq(Frac, Grp(D(2), Caret, Grp(d)), Grp(D(2)));
        return Disp(Seq(
            Open, D(0), Le, Sp, j, Le, Sp, n, Lt, d, Rightarrow, Sp, Call("C", n, j), Eq, D(0), Close,
            Comma, Quad, Sp, Open, D(0), Le, Sp, j, Le, Sp, d, Rightarrow,
            cell, Eq, Call("binom", d, j), sign, Delta, Close, Comma, Quad,
            half, Sum, Underscore, Grp(j, Eq, D(0)), Caret, Grp(d), Bar, cell, Bar,
            Eq, mass, Bar, Delta, Bar));
    }
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeterogeneousHeightReuseNoiseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.";
    private static Formula V(string name) => F.Id(name);
    private static Formula GateIdentity() =>
        Seq(Open, Forall, Sp, V("r"), Comma, V("s"), Comma, Sp, Sum, Underscore, Grp(V("o")), Sp,
            Call("L", V("r"), V("o")), Call("K", V("o"), V("s")), Sp, Eq, Sp,
            DeltaLower, Underscore, Grp(V("r"),V("s")), Close, Sp, Iff, Sp, Forall, Sp, V("i"), Comma, Sp, V("u"), Underscore, Grp(V("i")), Sp, Neq, Sp, Frac, Grp(D(1)), Grp(D(2)));
    private static Formula Gain() =>
        Seq(Forall, Sp, V("C"), Comma, Sp, Open,
            Forall, Sp, V("e"), Sp, InMacro, Sp, V("H"), Comma, Sp,
            Call("v", Seq(V("L"),V("e"))), Sp, Le, Sp, V("C"), Call("v",V("e")), Close,
            Sp, Iff, Sp, V("G"), Sp, Le, Sp, V("C"), Comma, Sp, Call("d", V("B"), V("O")), Sp, Eq, Sp, V("G"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A decoded reuse mask can be sensitive to a small discrepancy in observed agreement frequencies. If reporting error rates differ from one gate to another, which observed outcome pair gives the largest amplification?",
        H("Sharp inverse gain with unequal reporting error rates"),
        Blocks(
            Paragraph(Text("Fix a mask. For each gate draw two independent uniform phases θ and φ on the circle, independently of the phases at all other gates. The first sign uses θ. The second uses θ on a reused gate and φ on a refreshed gate. Conditional on the mask and selected phases, all sign coins are independent and a coin at phase θ has mean cos θ. Thus the ideal agreement probability p is 1/2 for refresh and 3/4 for reuse. After producing the agreement indicators, flip the reported bit at gate i with probability ηᵢ, independently of all ideal observations and other flips.")),
            Paragraph(Text("At a single gate write u for its rate. Set t=2/(1−2u) when u≠1/2 and t=0 when u=1/2. The forward matrix K has one column for each hidden state r (refresh or reuse). In a column with ideal agreement probability p, the observed agreement probability is (1−u)p+u(1−p), with the remainder assigned to disagreement. Order observed columns as disagreement, agreement and decoded rows as refresh, reuse. The two decoder columns of L are respectively (1+t,−t) and (1−t,t). Across a finite gate set I, write uᵢ for the individual real rates. In the formula below K and L are the products of the respective single-gate entries; r and s are hidden binary words and o ranges over reported words. For physical reporting probabilities, each uᵢ lies in [0,1].")),
            Describe.Lean(
                DescribeId.Create("noisy-one-bit-inverse"), DeclarationHandle.Create(Prefix + "inverse_gate_cancels_flips"),
                H("Exactly when all independent gate errors can be undone"),
                StatementSource.FromAuthor(Disp(GateIdentity())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For one gate, substituting p=1/2 or 3/4 shows cancellation at every u≠1/2. At u=1/2 both forward columns equal (1/2,1/2). With t=0 the displayed decoder maps either reported bit to (1,0), so both columns of LK equal (1,0). Identical forward columns rule out recovery by any left inverse. For multiple gates, summing the products over all binary observation words factors into a product of single-gate inner sums. If all rates avoid one half, the result is the Kronecker delta on the hidden words. If gate j has rate one half, hidden inputs that differ only at j have identical observations. For an empty gate set the unique word has identity response. Rates above one half also admit inversion."))),
                DescribeRole.Theorem),
            Paragraph(Text("Choose a gate j maximizing the magnitude tᵢ=|2/(1−2ηᵢ)|, taking tᵢ=0 at ηᵢ=1/2. All rates and the proposed bound C are real. Put Aᵢ=1+2tᵢ, mᵢ=(1−2tᵢ)/Aᵢ, and P=∏ᵢ Aᵢ. The baseline word B uses a reported disagreement when the signed amplitude is nonnegative and an agreement when it is negative. If tⱼ≥1/2, form O by flipping only bit j of B and put G=P(1−mⱼ)/2. If tⱼ<1/2, reverse every bit of B and put G=P(1−∏ᵢmᵢ)/2. Let d(B,O) be the half-sum of absolute differences of their decoder columns. Write H for the space of signed errors on reported words having total mass zero, and v(e)=½∑ₒ|e(o)|. The formula applies to the totalized matrix everywhere. A physical flip law requires each ηᵢ in [0,1], and recovery of the true mask also requires the nonsingularity criterion above.")),
            Describe.Lean(
                DescribeId.Create("noisy-heterogeneous-gain"), DeclarationHandle.Create(Prefix + "heterogeneous_reporting_gain"),
                H("Which two readings realize the sharp gain?"),
                StatementSource.FromAuthor(Disp(Gain())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Give each one-gate decoded row the absolute weight of its baseline entry. The weights in the refresh and reuse rows are 1+t and t. The other column multiplies these signed entries by (1−t)/(1+t) and −1. These multipliers lie in [−1,1], and under the normalized weights their mean is m. For products x and y of multipliers from two observed words, |x−y|≤1−xy. Summing over rows factors the expectation of xy into one factor per gate. At a gate the possible factors are 1, m, and the mean of the squared multiplier. All lie in [m,1], including the mean-square contribution because its difference from m is 4t²/((1+t)(1+2t)). If mⱼ≤0, every product lies above mⱼ. If all means are positive, their product bounds every such product from below. With B as one word, the inequality is an equality because x=1. Choosing O as above realizes the respective lower product and hence G. Each two-word contrast gives a mass-zero error of unit TV. Any negative C fails even when G=0 because this nonempty gate set admits a unit error and its decoded TV is nonnegative.")),
                    Paragraph(Text("For 0≤ηᵢ<1/2 the baseline is all disagreement and the singleton formula becomes P−∏ᵢ≠ⱼ Aᵢ. Six equal reporting rates of 1/10 give 38,880. For two rates both equal to −2, t=2/5 and reversing both bits gives 8/5, above the single-bit distance 36/25. A single rate of 3/4 reverses the baseline and gives 8. When every gate has rate 1/2, all columns coincide and the totalized matrix has gain zero. The finite-octave experiment uses a shared height across primes. Its noisy gains use the measured joint law. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615"))),
                DescribeRole.Theorem))));
}

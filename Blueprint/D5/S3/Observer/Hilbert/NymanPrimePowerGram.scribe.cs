using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPrimePowerGramDocument : IScribeDocumentDefinition
{
    private static Formula N => F.Id("N");
    private static Formula P => F.Id("p");
    private static Formula I => F.Id("i");
    private static Formula C => F.Id("c");

    private static Formula Sub(Formula x, Formula i) => Seq(x, Underscore, Grp(i));
    private static Formula Sq(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Div(Formula x, Formula y) => Seq(Frac, Grp(x), Grp(y));
    private static Formula CoeffEnergy => Seq(Sum, Underscore, Grp(I, Eq, D(1)), Caret, Grp(N),
        Sq(Seq(Lvert, Sp, Div(Sub(C, I), I), Rvert)));
    private static Formula Synthesis =>
        Sq(Seq(Vert, Sp, Sub(F.Id("T"), N), C, Vert));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nyman coefficients supported on powers of one prime satisfy an exponent-independent lower bound.",
        H("Weighted Nyman coercivity on powers of one prime"),
        Blocks(
            Paragraph(Text("Let T_N c be the sum of c_i fract(1/(i*x)) for 1 <= i <= N, "
                + "with squared norm in complex L2 of the positive half-line with Lebesgue measure. "
                + "Fix a prime p and assume every positive index i with c_i nonzero is a power of p. "
                + "The support can include the index 1, and N can be zero.")),
            Describe.Lean(
                DescribeId.Create("nyman-prime-power-gram-lower"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanPrimePowerGram.prime_power_weighted_gram_lower"),
                H("Coefficient control from the actual synthesis"),
                StatementSource.FromAuthor(Disp(Seq(
                    CoeffEnergy, Le, D(5), Sq(Seq(Open, D(1), Plus, Div(D(1), P), Close)),
                    Synthesis))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Sample the normalized divisor jump at the indices p^a, beginning "
                        + "at p^0=1. Write y_a for this sample and put y_(-1)=0. The difference "
                        + "y_a-y_(a-1)/p recovers c_(p^a)/p^a. At a positive exponent the two "
                        + "divisor masks retain the same powers through a-1, leaving the single "
                        + "coefficient at exponent a.")),
                    Paragraph(Text("The squared norm of the shifted finite sample is at most that of "
                        + "the original sample. The difference has norm at most 1+1/p times the "
                        + "norm of the original sample. The sampled indices are distinct, so their "
                        + "squared sum is bounded by the complete jump energy. Balazard's dual "
                        + "vector bound controls the latter by five times the squared synthesis norm."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(
            GidRef.Create("D5/S3/Observer/Hilbert/BalazardReciprocalCells"))]));
}

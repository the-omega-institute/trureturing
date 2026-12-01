using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeterogeneousHeightReuseNoiseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Product(bool omitGate) =>
        Seq(Prod, Underscore, Grp(omitGate ? Seq(V("i"), Sp, Neq, Sp, V("j")) : V("i")), Sp,
            V("A"), Underscore, Grp(V("i")));
    private static Formula GateIdentity() =>
        Seq(Forall, Sp, V("r"), Comma, V("s"), Comma, Sp, Sum, Underscore, Grp(V("o")), Sp,
            Call("L", V("r"), V("o")), Call("K", V("o"), V("s")), Sp, Eq, Sp,
            DeltaLower, Underscore, Grp(V("r"),V("s")));
    private static Formula Gain() =>
        Seq(Forall, Sp, V("C"), Sp, Ge, Sp, D(0), Comma, Sp, Open,
            Forall, Sp, V("e"), Sp, InMacro, Sp, V("H"), Comma, Sp,
            Call("v", Seq(V("L"),V("e"))), Sp, Le, Sp, V("C"), Call("v",V("e")), Close,
            Sp, Iff, Sp, Product(false), Minus, Product(true), Sp, Le, Sp, V("C"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A decoded reuse mask can be sensitive to a small discrepancy in observed agreement frequencies. If reporting error rates differ from one gate to another, which observed outcome pair gives the largest amplification?",
        H("Sharp inverse gain with unequal reporting error rates"),
        Blocks(
            Paragraph(Text("Fix a mask. For each gate draw two independent uniform phases θ and φ on the circle, independently of the phases at all other gates. The first sign uses θ. The second uses θ on a reused gate and φ on a refreshed gate. Conditional on the mask and selected phases, all sign coins are independent and a coin at phase θ has mean cos θ. Thus the ideal agreement probability p is 1/2 for refresh and 3/4 for reuse. After producing the agreement indicators, flip the reported bit at gate i with probability ηᵢ, independently of all ideal observations and other flips.")),
            Paragraph(Text("At one gate write t=2/(1−2η). The forward matrix K has one column for each hidden state r (refresh or reuse). In a column with ideal agreement probability p, the observed agreement probability is (1−η)p+η(1−p), with the remainder assigned to disagreement. Order observed columns as disagreement, agreement and decoded rows as refresh, reuse. The two decoder columns of L are respectively (1+t,−t) and (1−t,t). The displayed algebraic cancellation holds for every real η<1/2. The probability interpretation additionally assumes η≥0.")),
            Describe.Lean(
                DescribeId.Create("noisy-one-bit-inverse"), DeclarationHandle.Create(Prefix + "inverse_gate_cancels_flips"),
                H("Undoing a binary reporting error"),
                StatementSource.FromAuthor(Disp(GateIdentity())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here the right-hand side is the Kronecker delta on the two hidden states. Substituting p=1/2 or 3/4 in K and multiplying against each decoder row gives that delta. The strict upper bound ensures the denominator 1−2η is nonzero. At η=1/2 the two observation columns coincide and the gate cannot distinguish reuse from refresh."))),
                DescribeRole.Theorem),
            Paragraph(Text("Let I be any finite gate set with a specified gate j of maximal reporting rate. Assume 0≤ηᵢ<1/2 for every i. Define Aᵢ=1+4/(1−2ηᵢ). Now L is the tensor product of the single-gate decoders. Let H be the space of signed errors e on binary observation words with total mass zero, and v(e)=½∑ₒ|e(o)|. The quantity v(Le) measures the induced mask-weight discrepancy.")),
            Describe.Lean(
                DescribeId.Create("noisiest-gate-gain"), DeclarationHandle.Create(Prefix + "heterogeneous_reporting_gain"),
                H("Which observed contrast has the largest gain?"),
                StatementSource.FromAuthor(Disp(Gain())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At gate i the two decoder-column ℓ¹ norms are Aᵢ for disagreement and Aᵢ−2 for agreement. Tensor column norms multiply. The all-disagreement word has the largest norm; among words with an agreement, the largest possible norm is reached by replacing the disagreement factor at a gate j maximizing Aᵢ. This choice pays the smallest relative loss 2/Aⱼ. Every pair of distinct words contains a word with an agreement, so half the sum of their norm bounds bounds their TV distance. The all-disagreement word and agreement at gate j alone have opposite signs in every decoded row: the changed coordinate reverses the sign and the other coordinates agree. Their column distance attains the bound. The signed zero-mass contrast of these words has unit TV. Any tied maximum rate supplies such a gate.")),
                    Paragraph(Text("With d≥1 gates all at the same rate η, the result becomes [4/(1−2η)]·[1+4/(1−2η)]^(d−1). At η=0 it gives 4·5^(d−1). At six gates and η=0.10 it gives 38,880. For the three unequal rates 1/8,1/5,1/20, the extremal word has agreement at the second gate only and the gain is 18,620/81. The finite-octave experiment draws a shared height across primes; its separately computed noisy gains use the full joint matrix at each octave. The source specifies the distinct sampling law and noisy readout at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615."))),
                DescribeRole.Theorem))));
}

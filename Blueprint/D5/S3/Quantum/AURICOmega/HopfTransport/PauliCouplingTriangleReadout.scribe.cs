using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingTriangleReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout";

    private static readonly Formula P = F.Id("p");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula M = F.Id("M");
    private static readonly Formula N = F.Id("N");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula FinFour = Call("Fin", D(4));
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One cross-axis Pauli readout determines three-label variation and gives a sharp bound with fourth-label leakage.",
        H("Single Pauli readout with fourth-label leakage"),
        Blocks(
            Describe.Lean(DescribeId.Create("three-label-readout-variation"),
                DeclarationHandle.Create(Module + ".three_label_readout_tv"),
                H("One cross-axis readout recovers three-label variation"),
                StatementSource.FromAuthor(Disp(ThreeLabelStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each of the six ordered pairs of distinct nonidentity axes, the coefficient is "
                    + "the corresponding product-character expectation. The matrices have common row "
                    + "marginal p, column marginal r, and XOR weights q. The fourth row and column vanish "
                    + "because their marginals vanish. With the same total row, column and XOR mass, "
                    + "the remaining triangle has a single circulation parameter. For two values of that "
                    + "parameter, the readout gap is twice their absolute difference. Total variation is "
                    + "three halves of that difference, which gives the factor three quarters."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-single-readout-leakage"),
                DeclarationHandle.Create(Module + ".sharp_single_readout"),
                H("The single-readout bound with leakage is attained"),
                StatementSource.FromAuthor(Disp(SharpStatement())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The readout tolerance is delta and the combined fourth-label marginal tolerance "
                        + "is epsilon. For the canonical axis pair, split the signed table difference into "
                        + "a triangle direction carrying the readout gap and a zero-gap part determined by "
                        + "the fourth row and column. A unit triangle direction has absolute readout gap "
                        + "four and entrywise absolute sum six. The zero-gap part has absolute sum at most "
                        + "six times the absolute sum of the fourth row and column, counting the corner "
                        + "in both. Common nonnegative marginals bound that boundary sum by twice the "
                        + "combined fourth-label weight. Total variation is half the full absolute sum. "
                        + "A simultaneous label permutation fixing the fourth label transfers the bound "
                        + "to every ordered cross-axis pair.")),
                    Paragraph(Text(
                        "A normalized triangle pair has disjoint support, variation one, readout gap four "
                        + "thirds and no fourth-label weight. A second normalized pair has disjoint support, "
                        + "variation one, zero readout gap and combined fourth-label weight one sixth. "
                        + "The two signed differences agree in sign on every common nonzero cell. Mix the "
                        + "pairs with weights bounded by three quarters of delta and six times epsilon, "
                        + "then fill any remaining probability mass by adding the same point mass to both "
                        + "tables. The variation is the sum of the two weights, and it reaches the displayed "
                        + "minimum. The two attaining tables share p, r and q, which may vary with the "
                        + "tolerances and the selected axis pair."))),
                DescribeRole.Theorem)),
        []));

    private static Formula ThreeLabelStatement() => Seq(
        Begin, Grp(F.Id("gathered")),
        TableBinders(Forall), Forall, Sp, K, InMacro, Sp, Call("Fin", D(6)), Comma, RowBreak,
        Open, Call("p", D(3)), Eq, D(0), Sp, Land, Sp, Call("r", D(3)), Eq, D(0), Sp, Land, Sp,
        Mass(P), Eq, Mass(Q), Sp, Land, Sp, Mass(R), Eq, Mass(Q), Sp, Land, RowBreak,
        CommonData(), Close, Sp, Rightarrow, RowBreak,
        Call("TV", M, N), Eq, Frac, Grp(D(3)), Grp(D(4)), ReadoutGap(), Dot,
        End, Grp(F.Id("gathered")));

    private static Formula SharpStatement() => Seq(
        Begin, Grp(F.Id("gathered")),
        Forall, Sp, DeltaLower, Comma, Sp, Varepsilon, InMacro, Sp, Reals, Comma, Sp,
        Forall, Sp, K, InMacro, Sp, Call("Fin", D(6)), Comma, RowBreak,
        Open, D(0), Le, Sp, DeltaLower, Sp, Land, Sp, D(0), Le, Sp, Varepsilon, Close,
        Sp, Rightarrow, RowBreak,
        Open, TableBinders(Forall), Open, SharpPremises(), Close, Sp, Rightarrow, RowBreak,
        Call("TV", M, N), Le, Sp, Largest(), Close, Sp, Land, RowBreak,
        Open, TableBinders(Exists), SharpPremises(), Sp, Land, RowBreak,
        Call("TV", M, N), Eq, Largest(), Close, Dot,
        End, Grp(F.Id("gathered")));

    private static Formula TableBinders(Formula quantifier) => Seq(
        quantifier, Sp, P, Comma, Sp, R, Comma, Sp, Q, Colon, Sp, FinFour, To, Sp, Reals, Comma, Sp,
        quantifier, Sp, M, Comma, Sp, N, Colon, Sp, Operatorname, Grp(F.Id("JointTable")), Comma, Sp);

    private static Formula CommonData() => Seq(
        Call("HasMarginals", P, R, M), Sp, Land, Sp, Call("HasMarginals", P, R, N), Sp, Land, RowBreak,
        XorData(M), Sp, Land, Sp, XorData(N));

    private static Formula XorData(Formula matrix) => Seq(
        Open, Forall, Sp, I, InMacro, Sp, FinFour, Comma, Sp,
        Call("xorWeight", matrix, I), Eq, Call("q", I), Close);

    private static Formula Mass(Formula weights) => Seq(
        Sum, Underscore, Grp(I, InMacro, Sp, FinFour), weights, Open, I, Close);

    private static Formula ReadoutGap() => Seq(
        Lvert, Sp, Call("coefficient", M, Call("index", K)), Minus,
        Call("coefficient", N, Call("index", K)), Rvert);

    private static Formula SharpPremises() => Seq(
        Mass(P), Eq, D(1), Sp, Land, Sp, CommonData(), Sp, Land, RowBreak,
        Call("p", D(3)), Plus, Call("r", D(3)), Le, Sp, Varepsilon, Sp, Land, Sp,
        ReadoutGap(), Le, Sp, DeltaLower);

    private static Formula Largest() => Seq(
        Min, Open, D(1), Comma, Sp, Frac, Grp(D(3)), Grp(D(4)), DeltaLower, Plus, D(6), Varepsilon, Close);
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateFourObservableEqualityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality at the positive upper endpoint of the fixed-state four-observable ratio.",
        H("Maximizing Four-Observable Planes"),
        Blocks(
            Paragraph(Text("Let I be the finite linearly ordered matrix index set and F the four "
                + "indices in the frame domain. Density(I) consists of positive semidefinite "
                + "trace-one matrices and Mat(I,C) consists of complex square matrices on I. "
                + "G and W are the entrywise real and imaginary parts of the trace pairing "
                + "Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. "
                + "G > 0 means positive definiteness. Unitary denotes the unitary group of "
                + "the indicated matrix algebra.")),
            Paragraph(Text("For weights p, Space(p) is the real orthogonal covariance coordinate "
                + "space. Frame denotes linear isometries from the real Euclidean space on F. "
                + "Live(p) consists of pairs i < j of positive total weight. P is the real "
                + "coordinate plane of a live pair and s is its speed |p(j)−p(i)|/(p(i)+p(j)). "
                + "The first and second largest speeds c1 and c2 count live pairs with "
                + "multiplicity and pad with zero. On a live pair, T sends (u,v) to (wv,−wu), "
                + "where w = (p(j)−p(i))/(p(i)+p(j)). It vanishes on the diagonal coordinates. "
                + "The map x takes Hermitian matrices in the diagonal basis to their orthogonal "
                + "weighted, centered coordinates at diag(p). The sum of subspaces denotes "
                + "their real linear span.")),
            Result("compression-spectral-maximum-iff", "compression_spectral_maximum_iff",
                "The maximizing compression planes", SpectralEquality(),
                "Let Q be an orthonormal four-frame in the orthogonal covariance coordinates "
                + "of a normalized list of nonnegative weights. Let c1 and c2 be the two "
                + "leading absolute live-pair speeds, with c2 positive. The compression "
                + "determinant equals the square of c1 times c2 exactly when the range V of Q "
                + "is invariant under the skew map, contains every pair plane of speed "
                + "strictly above c2, and lies in the sum of pair planes of speed at least c2. "
                + "The square of the skew map acts on each pair plane by minus its squared "
                + "speed. When c1 exceeds c2 there is one faster pair plane. The first block "
                + "of a maximizing frame spans that plane, and the second lies at speed c2. "
                + "When the speeds coincide there is no required faster pair. Both invariant "
                + "blocks lie in the common speed space, which can admit mixtures of pair planes."),
            Result("fixed-state-maximum-iff", "fixed_state_maximum_iff",
                "Equality for Hermitian observables at a fixed state",
                StateEquality(),
                "For each density state, choose a unitary eigenbasis for all Hermitian "
                + "quadruples. Conjugate the observables into that basis and take the span of "
                + "their weighted centered covariance coordinates. For every quadruple with "
                + "positive-definite covariance and positive second speed, its alternating "
                + "determinant divided by its covariance determinant reaches the positive "
                + "bound exactly when this span satisfies the three compression-plane conditions. "
                + "Unitary conjugation preserves the two Gram matrices, and whitening preserves "
                + "the span and cancels the common determinant factor."))));

    private static Formula Id(string name) => F.Id(name);
    private static Formula Field(string name) => Seq(Mathbb, Grp(Id(name)));
    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));
    private static Formula Index => Id("I");
    private static Formula Four => Id("F");
    private static Formula MatrixType => Call("Mat", Index, Field("C"));
    private static Formula State => Seq(Forall, Sp, Rho, InMacro, Sp, Call("Density", Index), Comma);
    private static Formula Diagonal => Call("diag", Id("p"));
    private static Formula Conjugate(Formula a) => Seq(Seq(Id("U"), Caret, Grp(Star)), a, Sp, Id("U"));

    private static Formula ExistsWeights() => Seq(
        Exists, Sp, Id("p"), InMacro, Sp, Field("R"), Caret, Grp(Index), Comma, Sp,
        Open, Forall, Sp, Id("i"), InMacro, Sp, Index, Comma, Sp, D(0), Le, Sp, Call("p", Id("i")),
        Close, Land, Sp, Sub(Sum, Seq(Id("i"), InMacro, Sp, Index)), Sp, Call("p", Id("i")),
        Eq, D(1), Land);

    private static Formula Eigenbasis() => Seq(
        Exists, Sp, Id("U"), InMacro, Sp, Call("Unitary", MatrixType), Comma, Sp,
        Diagonal, Eq, Conjugate(Rho), Land);
    private static Formula NormalizedWeights() => Seq(
        Forall, Sp, Id("p"), InMacro, Sp, Field("R"), Caret, Grp(Index), Comma, Sp,
        Open, Forall, Sp, Id("i"), InMacro, Sp, Index, Comma, Sp, D(0), Le, Sp, Call("p", Id("i")),
        Close, Land, Sp, Sub(Sum, Seq(Id("i"), InMacro, Sp, Index)), Sp, Call("p", Id("i")),
        Eq, D(1), Implies);
    private static Formula Quadruple() => Seq(Id("A"), Colon, Four, To, Sp, MatrixType);

    private static Formula HermitianFamily() => Seq(Open, Forall, Sp, Id("k"), InMacro, Sp, Four,
        Comma, Sp, Call("Hermitian", Call("A", Id("k"))), Close);

    private static Formula PositiveCovariance() => Seq(Call("G", Rho, Id("A")), Gt, D(0));

    private static Formula Ratio() => new Formula.Fraction(
        Call("det", Call("W", Rho, Id("A"))), Call("det", Call("G", Rho, Id("A"))));

    private static Formula Speed(byte number) => Sub(Id("c"), D(number));
    private static Formula Endpoint() => Seq(Speed(1), Caret, Grp(D(2)), Speed(2), Caret, Grp(D(2)));
    private static Formula Frame(Formula space) => Call("Frame", space);
    private static Formula Space => Call("Space", Id("p"));
    private static Formula Compression() => Call("det", Seq(Id("Q"), Caret, Grp(Star), Sub(Id("T"), Id("p")), Id("Q")));

    private static Formula Plane(Formula pair) => Sub(Id("P"), pair);
    private static Formula PairSpeed(Formula pair) => Call("s", pair);
    private static Formula Live => Call("Live", Id("p"));
    private static Formula V => Id("V");
    private static Formula T => Sub(Id("T"), Id("p"));

    private static Formula StrictlyFasterPlanes() => Seq(Open, Forall, Sp, Id("e"), InMacro, Sp, Live,
        Comma, Sp, Speed(2), Lt, PairSpeed(Id("e")), Implies, Sp, Plane(Id("e")), Subseteq, Sp, V, Close);

    private static Formula ThresholdSpace() => Seq(V, Subseteq, Sp,
        Sub(Sum, Seq(Id("e"), InMacro, Sp, Live, Comma, Speed(2), Le, Sp, PairSpeed(Id("e")))),
        Sp, Plane(Id("e")));

    private static Formula SpectralEquality() => Equality(
        [NormalizedWeights(), Seq(D(0), Lt, Speed(2), Implies, Sp,
            Forall, Sp, Id("Q"), InMacro, Sp, Frame(Space), Comma, Sp,
            V, Colon, Eq, Call("range", Id("Q")), Comma)],
        Compression());

    private static Formula StateEquality() => Equality(
        [State, ExistsWeights(), Eigenbasis(),
         Seq(Open, D(0), Lt, Speed(2), Implies, Sp, Forall, Sp, Quadruple(), Comma, Sp,
             HermitianFamily(), Land, Sp, PositiveCovariance(), Implies),
         Seq(V, Colon, Eq, Call("span", Seq(OpenBrace,
             Call("x", Conjugate(Call("A", Id("k")))), Mid, Sp, Id("k"), InMacro, Sp, Four,
             CloseBrace)), Comma)],
        Ratio(), Close);

    private static Formula Equality(Formula[] hypotheses, Formula objective, params Formula[] suffix) => Disp(new Formula.Aligned([
        .. hypotheses,
        Seq(Open, objective, Eq, Endpoint()),
        Seq(Leftrightarrow, Sp, Seq(T, Open, V, Close), Subseteq, Sp, V, Land),
        Seq(StrictlyFasterPlanes(), Land),
        Seq([ThresholdSpace(), Close, .. suffix]),
    ]));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateFourObservableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateFourObservable.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-observable determinant ratios at a fixed density state through orthogonal skew compression.",
        H("Four-Observable Compression at a Fixed Density State"),
        Blocks(
            Paragraph(Text("Let I be the finite linearly ordered matrix index set and F the four "
                + "indices in the frame domain. Density(I) consists of positive semidefinite "
                + "trace-one matrices and Mat(I,C) consists of complex square matrices on I. "
                + "G and W are the entrywise real and imaginary parts of the trace pairing "
                + "Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. "
                + "G > 0 means positive definiteness. Unitary denotes the unitary group of "
                + "the indicated matrix algebra. Write n for the cardinality of I, r for "
                + "the rank of the state matrix, and D for r(2n−r)−1.")),
            Paragraph(Text("For normalized weights p, Space(p) is the orthogonal covariance "
                + "coordinate space and x maps Hermitian matrices to their centered coordinates "
                + "in it. A frame is a linear isometry from the real Euclidean space on F. "
                + "The signed skew map T on the pair coordinates has coefficient "
                + "(p(j)−p(i))/(p(i)+p(j)) on the pair i < j of positive total weight.")),
            Result("pairing-orthogonal-coordinates", "pairing_orthogonal_coordinates",
                "The alternating form in orthogonal coordinates",
                PairingFormula(),
                "For a diagonal density matrix, x and y are the weighted covariance coordinates "
                + "of two Hermitian matrices and z is their centered trace pairing. The diagonal "
                + "and both off-diagonal lists use the real orthogonal-sum inner product. On a pair "
                + "with signed coefficient w, T sends (u,v) to (wv,−wu). The compression convention "
                + "places T on the column argument, so its entries have the same orientation as "
                + "the imaginary part of the trace pairing."),
            Result("fixed-state-range-bridge", "fixed_state_range_bridge",
                "Reduction of the attained ratio set to four-frame determinants",
                RangeBridge(),
                "For a fixed density matrix, a unitary eigenbasis supplies the diagonal weights "
                + "and leaves both Gram matrices invariant. The real dimension is r(2d−r)−1, "
                + "where r is the density rank and d is the matrix size. A positive-definite "
                + "covariance matrix makes the four-column coordinate map injective. Gram–Schmidt "
                + "on its image writes the matrix of each pulled-back form as SᵀXS for the same "
                + "invertible coordinate change S. The factor det(S) squared therefore cancels in "
                + "the ratio. Every orthonormal frame lifts to Hermitian observables by the "
                + "coordinate surjection followed by inverse unitary conjugation."),
            Result("fixed-state-sharp-range", "fixed_state_sharp_range",
                "The exact attained range",
                SharpRange(),
                "The set is empty for dimension D below four and equals the singleton {1} "
                + "in dimension four. Above dimension four every value from zero to "
                + "the square of the product c1c2 is attained. Here c1 and c2 are the first two "
                + "absolute pair weights in decreasing order. Each live pair contributes "
                + "once, and empty slots contribute zero. Whenever D is at least four, "
                + "there are at least two live pair labels. A live pair of weight zero "
                + "supplies its own orthonormal zero plane. The block bounds feed the abstract "
                + "compression range theorem, and the covariance dimension count forces "
                + "both leading weights to be one in dimension four."))));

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

    private static Formula Ratios() => Seq(OpenBrace, Id("t"), InMacro, Sp, Field("R"), Mid, Sp,
        Exists, Sp, Quadruple(), Comma, Sp, HermitianFamily(), Land, Sp, PositiveCovariance(),
        Land, Sp, Ratio(), Eq, Id("t"), CloseBrace);
    private static Formula Speed(byte number) => Sub(Id("c"), D(number));
    private static Formula Endpoint() => Seq(Speed(1), Caret, Grp(D(2)), Speed(2), Caret, Grp(D(2)));
    private static Formula Frame(Formula space) => Call("Frame", space);
    private static Formula Space => Call("Space", Id("p"));
    private static Formula Compression() => Call("det", Seq(Id("Q"), Caret, Grp(Star), Sub(Id("T"), Id("p")), Id("Q")));
    private static Formula Cases(Formula below, Formula equal, Formula above, Formula size, byte threshold) =>
        Seq(Begin, Grp(Id("cases")),
            below, Amp, size, Lt, D(threshold), RowBreak,
            equal, Amp, size, Eq, D(threshold), RowBreak,
            Grp(), above, Amp, size, Gt, D(threshold),
            End, Grp(Id("cases")));

    private static Formula Dimension() => Seq(Id("r"), Open, D(2), Id("n"), Minus, Id("r"), Close, Minus, D(1));

    private static Formula PairingFormula()
    {
        Formula x = Call("x", Id("A"));
        Formula y = Call("x", Id("B"));
        Formula z = Call("pairing", Call("diag", Id("p")), Id("A"), Id("B"));
        return Disp(new Formula.Aligned([
            NormalizedWeights(),
            Seq(Forall, Sp, Id("A"), Comma, Id("B"), InMacro, Sp, MatrixType, Comma, Sp,
                Call("Hermitian", Id("A")), Land, Sp, Call("Hermitian", Id("B")), Implies),
            Seq(Call("Re", z), Eq, Call("inner", x, y), Land),
            Seq(Call("Im", z), Eq, Call("inner", x, Seq(Sub(Id("T"), Id("p")), Open, y, Close))),
        ]));
    }

    private static Formula RangeBridge() => Disp(new Formula.Aligned([
        State, ExistsWeights(), Eigenbasis(),
        Seq(Call("dim", Space), Eq, Dimension(), Land),
        Seq(Ratios(), Eq),
        Seq(OpenBrace, Compression(), Mid, Sp, Id("Q"), InMacro, Sp, Frame(Space), CloseBrace),
    ]));

    private static Formula SharpRange() => Disp(new Formula.Aligned([
        State, ExistsWeights(), Eigenbasis(),
        Seq(Ratios(), Eq, Cases(Emptyset, Seq(OpenBrace, D(1), CloseBrace),
            Seq(OpenBracket, D(0), Comma, Endpoint(), CloseBracket), Id("D"), 4)),
    ]));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}

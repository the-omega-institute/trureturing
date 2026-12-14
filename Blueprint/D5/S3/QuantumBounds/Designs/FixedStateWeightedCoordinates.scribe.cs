using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateWeightedCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A diagonal density matrix resolves the covariance into a real diagonal hyperplane "
            + "and an orthogonal plane for each pair of positive total weight.",
        H("Weighted Coordinates at a Fixed Density State"),
        Blocks(
            Paragraph(Text("Let I be the finite linearly ordered matrix index set, n its cardinality, "
                + "and Density(I) the positive semidefinite trace-one matrices on I. "
                + "Mat(I,C) consists of the complex square matrices on I. "
                + "Write diag(p) for the diagonal state with weights p. Herm(I) is the real "
                + "space of Hermitian matrices and Coord(p) is the weighted diagonal hyperplane "
                + "together with the real and imaginary coordinates of each live pair. "
                + "The map coord(p,A) takes the coordinates of A at diag(p).")),
            Paragraph(Text("For state matrix ρ, the pairing is Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)). "
                + "The covariance and alternating forms of a family take the real and "
                + "imaginary parts of this pairing entry by entry.")),
            Result("coordinates-surjective", "coordinates_surjective", "Hermitian lifts",
                SurjectivityFormula(),
                "Divide each supported diagonal coordinate by the square root of its weight. "
                + "The hyperplane condition makes the lifted diagonal have mean zero. On each "
                + "live pair divide the real and imaginary coordinates by the square root of "
                + "the total weight and fill the reverse entry with the conjugate. Set all "
                + "absent entries to zero."),
            Result("pairing-coordinates", "pairing_coordinates", "Covariance and oriented areas",
                PairingFormula(),
                "Write x and y for the coordinates of two Hermitian matrices, and z for their "
                + "centered trace pairing at the diagonal density matrix. Live(p) is the set of live pairs. The subscripts diag, "
                + "re and im denote the three coordinate components. Pair the two orders "
                + "of each off-diagonal entry in the trace. Their sum of weights gives the "
                + "covariance and their signed difference gives the alternating coefficient. "
                + "Each displayed pair is taken once, with i less than j and positive total weight."),
            Result("coordinates-covariance-kernel", "coordinates_covariance_kernel",
                "The zero-variance kernel",
                KernelFormula(),
                "The variance is the sum of three squared norms, so it vanishes exactly "
                + "when all three coordinate components vanish."),
            Result("coordinate-finrank", "coordinate_finrank", "Dimension from matrix rank",
                Disp(new Formula.Aligned([
                    NormalizedWeights(),
                    Seq(Id("r"), Colon, Eq, Call("rank", Call("diag", Id("p"))), Comma),
                    DimensionFormula(),
                ])),
                "Here d is the matrix size and r is the rank of the density matrix. The "
                + "diagonal functional has a nonzero coefficient vector and gives dimension "
                + "r minus one. The live pairs are all unordered pairs of distinct indices "
                + "with the all-zero pairs removed. Each contributes two real coordinates."),
            Result("eigenbasis-transport", "eigenbasis_transport", "Transport to an eigenbasis",
                TransportFormula(),
                "Unitary denotes the unitary group of the indicated matrix algebra. "
                + "Conjugation by U adjoint takes the state to the diagonal matrix. "
                + "Cyclicity of trace preserves the expectation "
                + "and the whole centered pairing. The Hermitian lifts transport back by "
                + "the inverse conjugation, and r in the dimension formula is the rank "
                + "of the original density matrix."))));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Id(string name) => F.Id(name);
    private static Formula Field(string name) => Seq(Mathbb, Grp(Id(name)));
    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));
    private static Formula Index => Id("I");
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

    private static Formula Hermitian => Call("Herm", Index);
    private static Formula Coordinates => Call("Coord", Id("p"));
    private static Formula Live => Call("Live", Id("p"));
    private static Formula Coord(Formula a) => Call("coord", Id("p"), a);
    private static Formula Pairing(Formula a, Formula b) => Call("pairing", Call("diag", Id("p")), a, b);

    private static Formula SurjectivityFormula() => Disp(new Formula.Aligned([
        NormalizedWeights(),
        Seq(Forall, Sp, Id("x"), InMacro, Sp, Coordinates, Comma, Sp,
            Exists, Sp, Id("A"), InMacro, Sp, Hermitian, Comma, Sp, Coord(Id("A")), Eq, Id("x")),
    ]));

    private static Formula KernelFormula() => Disp(new Formula.Aligned([
        NormalizedWeights(),
        Seq(Forall, Sp, Id("A"), InMacro, Sp, Hermitian, Comma, Sp,
            Open, Id("A"), InMacro, Sp, Ker, Sp, Call("coord", Id("p"), Cdot),
            Leftrightarrow, Sp, Call("Re", Pairing(Id("A"), Id("A"))), Eq, D(0), Close),
    ]));

    private static Formula Inner(string component) =>
        Call("inner", Sub(Id("x"), Id(component)), Sub(Id("y"), Id(component)));

    private static Formula AtPair(string vector, string component, Formula i, Formula j) =>
        Seq(Sub(Id(vector), Id(component)), Open, i, Comma, j, Close);

    private static Formula PairingFormula()
    {
        Formula i = Id("i");
        Formula j = Id("j");
        Formula pi = Call("p", i);
        Formula pj = Call("p", j);
        Formula area = Seq(AtPair("x", "re", i, j), AtPair("y", "im", i, j), Minus,
            AtPair("x", "im", i, j), AtPair("y", "re", i, j));
        return Disp(new Formula.Aligned([
            NormalizedWeights(),
            Seq(Forall, Sp, Id("A"), Comma, Id("B"), InMacro, Sp, Hermitian, Comma, Sp,
                Id("x"), Colon, Eq, Coord(Id("A")), Comma, Sp,
                Id("y"), Colon, Eq, Coord(Id("B")), Comma, Sp,
                Id("z"), Colon, Eq, Pairing(Id("A"), Id("B")), Comma),
            Seq(Call("Re", Id("z")), Eq, Inner("diag"), Plus, Inner("re"), Plus, Inner("im"), Land),
            Seq(Call("Im", Id("z")), Eq, Sub(Sum, Seq(Open, i, Comma, j, Close, InMacro, Sp, Live)), Sp,
                new Formula.Fraction(Seq(pj, Minus, pi), Seq(pi, Plus, pj)), Open, area, Close),
        ]));
    }

    private static Formula DimensionFormula() => Seq(
        Call("dim", Coordinates), Eq, Id("r"), Open, D(2), Id("n"), Minus, Id("r"), Close, Minus, D(1));

    private static Formula TransportFormula()
    {
        Formula a = Id("A");
        Formula b = Id("B");
        return Disp(new Formula.Aligned([
            State, ExistsWeights(), Eigenbasis(),
            Seq(Open, Forall, Sp, a, InMacro, Sp, MatrixType, Comma, Sp,
                Call("Hermitian", Conjugate(a)), Leftrightarrow, Sp, Call("Hermitian", a), Close, Land),
            Seq(Open, Forall, Sp, a, Comma, b, InMacro, Sp, MatrixType, Comma, Sp,
                Pairing(Conjugate(a), Conjugate(b)), Eq, Call("pairing", Rho, a, b), Close, Land),
            Seq(Id("r"), Colon, Eq, Call("rank", Rho), Comma, Sp, DimensionFormula()),
        ]));
    }
}

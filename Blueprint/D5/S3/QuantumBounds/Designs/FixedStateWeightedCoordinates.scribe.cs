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
            Result("coordinates-surjective", "coordinates_surjective", "Hermitian lifts",
                Disp(Seq(Forall, Sp, F.Id("x"), Comma, Sp, Exists, Sp, F.Id("A"), Comma, Sp,
                    Call("coordinates", F.Id("A")), Eq, F.Id("x"))),
                "Divide each supported diagonal coordinate by the square root of its weight. "
                + "The hyperplane condition makes the lifted diagonal have mean zero. On each "
                + "live pair divide the real and imaginary coordinates by the square root of "
                + "the total weight and fill the reverse entry with the conjugate. Set all "
                + "absent entries to zero."),
            Result("pairing-coordinates", "pairing_coordinates", "Covariance and oriented areas",
                PairingFormula(),
                "Write x and y for the coordinates of two Hermitian matrices, and z for their "
                + "centered trace pairing at the diagonal density matrix. The subscripts diag, "
                + "re and im denote the three coordinate components. Pair the two orders "
                + "of each off-diagonal entry in the trace. Their sum of weights gives the "
                + "covariance and their signed difference gives the alternating coefficient. "
                + "Each displayed pair is taken once, with i less than j and positive total weight."),
            Result("coordinates-covariance-kernel", "coordinates_covariance_kernel",
                "The zero-variance kernel",
                Disp(Seq(Call("coordinates", F.Id("A")), Eq, D(0), Sp, Leftrightarrow, Sp,
                    Call("Re", Call("pairing", Rho, F.Id("A"), F.Id("A"))), Eq, D(0))),
                "The variance is the sum of three squared norms, so it vanishes exactly "
                + "when all three coordinate components vanish."),
            Result("coordinate-finrank", "coordinate_finrank", "Dimension from matrix rank",
                Disp(DimensionFormula()),
                "Here d is the matrix size and r is the rank of the density matrix. The "
                + "diagonal functional has a nonzero coefficient vector and gives dimension "
                + "r minus one. The live pairs are all unordered pairs of distinct indices "
                + "with the all-zero pairs removed. Each contributes two real coordinates."),
            Result("eigenbasis-transport", "eigenbasis_transport", "Transport to an eigenbasis",
                TransportFormula(),
                "Every density matrix admits this unitary change of basis. Here phi is "
                + "conjugation by the adjoint of the eigenvector unitary and rhoDiag is the "
                + "diagonal density matrix. Cyclicity of trace preserves the expectation "
                + "and the whole centered pairing. The Hermitian lifts transport back by "
                + "the inverse conjugation, and r in the dimension formula is the rank "
                + "of the original density matrix."))));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Component(string variable, string component) =>
        Seq(F.Id(variable), Underscore, Grp(F.Id(component)));

    private static Formula Inner(string component) =>
        Call("inner", Component("x", component), Component("y", component));

    private static Formula PairingFormula()
    {
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula pi = Call("p", i);
        Formula pj = Call("p", j);
        Formula area = Seq(Call("xRe", i, j), Call("yIm", i, j), Minus,
            Call("xIm", i, j), Call("yRe", i, j));
        return Disp(new Formula.Aligned([
            Seq(Call("Re", F.Id("z")), Eq, Inner("diag"), Plus, Inner("re"), Plus, Inner("im")),
            Seq(Call("Im", F.Id("z")), Eq, Sum, Underscore, Grp(Seq(i, Lt, j)), Sp,
                new Formula.Fraction(Seq(pj, Minus, pi), Seq(pi, Plus, pj)), Open, area, Close),
        ]));
    }

    private static Formula DimensionFormula() => Seq(
        Call("dim", Call("Coordinates", F.Id("p"))), Eq, F.Id("r"), Open, D(2), F.Id("d"),
        Minus, F.Id("r"), Close, Minus, D(1));

    private static Formula TransportFormula()
    {
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula phiA = Call("phi", a);
        return Disp(new Formula.Aligned([
            Seq(F.Id("rhoDiag"), Eq, Call("phi", Rho)),
            Seq(Call("Hermitian", phiA), Sp, Leftrightarrow, Sp, Call("Hermitian", a)),
            Seq(Call("pairing", F.Id("rhoDiag"), phiA, Call("phi", b)), Eq,
                Call("pairing", Rho, a, b)),
            DimensionFormula(),
        ]));
    }
}

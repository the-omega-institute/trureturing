using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.Marginals;

internal sealed class FixedMarginalInradiusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Hilbert–Schmidt positivity bounds in the two fixed-marginal slice.",
        H("Positivity with two maximally mixed marginals"),
        Blocks(Paragraph(Text(
            "Write V for the real space of Hermitian matrices with both partial traces zero. "
            + "The joint center c is the normalized identity, and r is the indicated radius. "
            + "BallPSD(R) asserts that c + X is positive semidefinite for every X in V "
            + "with Hilbert–Schmidt norm at most R.")),
            Describe.Lean(DescribeId.Create("fixed-marginal-exact-quadratic"),
            DeclarationHandle.Create(Module + "exact_quadratic"),
            H("The exact lower envelope of unit quadratic forms"),
            StatementSource.FromAuthor(Disp(QuadraticEnvelope())), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "In Quantum Geometry §13.1 let the local dimensions satisfy 2 ≤ k ≤ ℓ. "
                    + "Perturb the maximally mixed joint matrix by a Hermitian matrix in both "
                    + "partial-trace kernels. Over perturbations of Hilbert–Schmidt norm at most "
                    + "R ≥ 0 and all unit vectors, the least quadratic form is "
                    + "1/(kℓ) − R√(1 − 1/k²). It is attained at perturbation norm R.")),
                Paragraph(Text(
                    "Project the unit rank-one projector onto the correlation kernel by "
                    + "subtracting each marginal tensored with the other normalized identity "
                    + "and adding the joint normalized identity. For a kernel perturbation, "
                    + "the real trace pairing with this projection is the unit quadratic form. "
                    + "The coefficient matrix gives equal marginal purities by rectangular "
                    + "trace cyclicity. The resulting squared projection norm is maximized "
                    + "at 1 − 1/k² by a unit vector supported on matched basis labels. "
                    + "Scaling the negative projection gives the attaining perturbation.")),
                Paragraph(Text(
                    "Gurvits and Barnum, Physical Review A 66, 062311, give the ambient "
                    + "Frobenius-ball comparison. The exact rectangular constant here uses both "
                    + "marginal constraints."))),
            DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-closed-ball"),
                DeclarationHandle.Create(Module + "closed_ball_iff"),
                H("The closed positivity ball"), StatementSource.FromAuthor(Disp(Seq(Named("BallPSD"), Open, F.Id("R"), Close, Quad, Leftrightarrow, Quad, Sp,
                    F.Id("R"), Le, Sp, F.Id("r")))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 2 ≤ k ≤ ℓ and R ≥ 0, every centered perturbation in the correlation kernel of norm at most R is positive semidefinite exactly when R is at most the displayed radius."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-larger-ball"),
                DeclarationHandle.Create(Module + "larger_ball_witness"),
                H("The sharp obstruction"), StatementSource.FromAuthor(Disp(Seq(Exists, Sp, F.Id("X"), Comma, Sp, F.Id("v"), Comma, Quad, Sp,
                    HilbertSchmidt(F.Id("X")), Eq, F.Id("R"), Quad, Land, Quad, Sp,
                    Quadratic(), Lt, Sp, D(0)))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 2 ≤ k ≤ ℓ and R > r, the perturbation X belongs to V and the vector v is unit. Its negative quadratic form witnesses that c + X fails positive semidefiniteness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-open-ball"),
                DeclarationHandle.Create(Module + "open_ball_posDef"),
                H("The open positivity ball"), StatementSource.FromAuthor(Disp(Seq(HilbertSchmidt(F.Id("X")), Lt, Sp, F.Id("r"), Quad, Rightarrow, Quad, Sp,
                    F.Id("c"), Plus, F.Id("X"), Gt, Sp, D(0)))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k ≥ 2 and ℓ positive, a correlation perturbation of norm strictly below the stated bound gives a positive definite matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-scalar-kernel"),
                DeclarationHandle.Create(Module + "scalar_factor"),
                H("The scalar-factor kernel"), StatementSource.FromAuthor(Disp(Seq(F.Id("X"), InMacro, Sp, F.Id("V"), Quad, Leftrightarrow, Quad, Sp, F.Id("X"), Eq, D(0)))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With a one-dimensional first factor the left partial trace retains the entire matrix under the canonical identification. The correlation kernel is exactly zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-scalar-ball"),
                DeclarationHandle.Create(Module + "scalar_ball"),
                H("The scalar-factor ball"), StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("R"), Comma, Quad, Sp, Named("BallPSD"), Open, F.Id("R"), Close))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With a one-dimensional first factor, the positive semidefiniteness assertion holds for every real R. For R ≥ 0 the relative ball consists exactly of the center."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-radius-formula"),
                DeclarationHandle.Create(Module + "radius_formula"),
                H("The radius in local dimensions"), StatementSource.FromAuthor(Disp(Seq(F.Id("r"), Eq, new Formula.Fraction(D(1), Seq(Ell,
                    Root(Seq(new Formula.Power(F.Id("k"), D(2)), Minus, D(1)))))))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k ≥ 2 and ℓ positive, the radius parameter equals 1/(ℓ√(k² − 1))."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-singular-contact"),
                DeclarationHandle.Create(Module + "singular_iff_contact"),
                H("The closest singular states"), StatementSource.FromAuthor(Disp(Seq(Named("det"), Open, F.Id("c"), Plus, F.Id("X"), Close, Eq, D(0),
                    Quad, Leftrightarrow, Quad, Exists, Sp, F.Id("v"), Comma, Quad, Sp,
                    F.Id("A"), Eq, new Formula.Fraction(new Formula.Subscript(F.Id("I"), F.Id("k")), F.Id("k")),
                    Quad, Land, Quad, Sp, F.Id("X"), Eq, Minus, new Formula.Fraction(
                        new Formula.Subscript(F.Id("Q"), F.Id("v")), Seq(F.Id("k"), Ell, Sp, F.Id("b")))))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k ≥ 2 and ℓ positive, take X in V with norm at most r. Here v is a unit vector, A its first marginal, Qᵥ its rank-one projector projected onto V, and b = 1 − 1/k²."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-marginal-singular-exists"),
                DeclarationHandle.Create(Module + "closest_singular_exists"),
                H("Attainment at a singular state"), StatementSource.FromAuthor(Disp(Seq(Exists, Sp, F.Id("X"), Comma, Quad, Sp, F.Id("X"), InMacro, Sp, F.Id("V"),
                    Quad, Land, Quad, Sp, HilbertSchmidt(F.Id("X")), Eq, F.Id("r"),
                    Quad, Land, Quad, Sp, F.Id("c"), Plus, F.Id("X"), Ge, Sp, D(0),
                    Quad, Land, Quad, Sp, Named("det"), Open, F.Id("c"), Plus, F.Id("X"), Close, Eq, D(0)))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 2 ≤ k ≤ ℓ a perturbation of norm equal to the sharp radius gives a singular positive semidefinite matrix with both maximally mixed marginals and trace norm one."))), DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Root(Formula value) => Seq(Sqrt, Grp(value));

    private static Formula HilbertSchmidt(Formula value) =>
        new Formula.Subscript(new Formula.Norm(value), Seq(F.Id("H"), F.Id("S")));

    private static Formula Quadratic() =>
        Seq(Langle, Sp, F.Id("v"), Comma, Open, F.Id("c"), Plus, F.Id("X"), Close, F.Id("v"), Rangle);

    private static Formula QuadraticEnvelope()
    {
        var k = F.Id("k");
        var ell = Seq(Ell, Sp);
        var lower = Seq(new Formula.Fraction(D(1), Seq(k, ell)), Minus, F.Id("R"), Root(
            Seq(D(1), Minus, new Formula.Fraction(D(1), new Formula.Power(k, D(2))))));
        var minimum = new Formula.Subscript(Named("min"), Seq(F.Id("X"), Comma, F.Id("v")));
        return Seq(minimum, Quad, Sp, Quadratic(), Eq, lower);
    }
}

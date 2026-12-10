using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class ProjectorMixingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite time law on a path, Viren's cosine moments imply uniform average mixing at every vertex pair.",
        H("Uniform average mixing from path cosine moments"),
        Blocks(
            Paragraph(Text("Write N for the path order, q = N + 1, and A for the adjacency matrix of the consecutive-vertex path. The propagator is U(t) = exp(i t A), with mixing entries M(t)(u,v) = |U(t)(u,v)| squared. At one-based mode r, the eigenvalue theta_r is 2 cos(r pi/q). The Dirichlet sine recurrence identifies these eigenvectors for the adjacency operator, so the matrix exponential acts on each sine mode by its scalar exponential.")),
            Theorem("path-mixing-full-moments", "uniform_average_mixing_of_moments",
                "Uniform mixing from all ordered-pair moments", MixingEquation(),
                "Take a finite family of real times and weights. For every ordered pair (r,s), the weighted cosine of (theta_r minus theta_s) times the sampled time has target 1 on the diagonal, minus 1/N at distinct indices of the same parity, and zero across parity. The squared modulus of U(t) is the ordered-pair sum of these cosines times the entrywise products of the projectors. The target sum is (1 + 1/N) times the diagonal projector sum minus (I + R)/(2N). Substituting the diagonal projector identity gives J/N. This is the finite-law form of Viren, arXiv:2612.12347v1, Proposition 2.5."),
            Theorem("path-mixing-paired-eigenvalues", "paired_eigenvalues", "Even modes and their reflected odd modes",
                PairedEigenvalues(),
                "For even N and 1 ≤ i ≤ floor(q/2), write xi_i = 2 cos(2 pi i/q). All even modes have label 2i, and reflection gives all odd modes with label q minus 2i. The cosine identity at supplementary angles gives the negative eigenvalue at the reflected mode."),
            Theorem("path-mixing-half-spectrum", "uniform_average_mixing_of_frequency_moments",
                "Uniform mixing from half-spectrum moments", MixingEquation(),
                "Take even N. The weighted cosine at xi_i minus xi_j equals 1 for equal indices and minus 1/N for distinct indices. The weighted cosine at xi_i plus xi_j equals zero, including i = j. By the identity for the reflected eigenvalues and evenness of cosine, these moments give the full ordered-pair values."),
            Theorem("path-mixing-positive-law", "exists_uniform_average_mixing_of_frequency_moments",
                "A bounded positive mixing law", MixingEquation(),
                "Suppose that the half-spectrum moments are realized by a finite law with 1 ≤ k ≤ floor(q/2) squared plus one, distinct strictly positive times, and strictly positive weights with sum one. The very same finite law has uniform mixing simultaneously at every pair of vertices."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula MixingEquation()
    {
        Formula j = F.Id("j");
        Formula time = new Formula.Subscript(F.Id("t"), j);
        Formula weight = new Formula.Subscript(F.Id("w"), j);
        Formula entry = new Formula.Apply(F.Id("M"), [time, F.Id("u"), F.Id("v")]);
        return Eq(Seq(new Formula.Subscript(F.Sum, Seq(D(1), Sp, Leq, Sp, j, Sp, Leq, Sp, F.Id("k"))), Sp,
            new Formula.Binary(weight, FormulaBinaryOperator.Multiply, entry)),
            new Formula.Fraction(D(1), F.Id("N")));
    }

    private static Formula PairedEigenvalues()
    {
        Formula twice = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, F.Id("i"));
        Formula reflected = new Formula.Binary(F.Id("q"), FormulaBinaryOperator.Subtract, twice);
        Formula frequency = new Formula.Subscript(F.Id("xi"), F.Id("i"));
        return new Formula.Logic(Eq(new Formula.Subscript(Theta, twice), frequency), FormulaLogicOperator.And,
            Eq(new Formula.Subscript(Theta, reflected), new Formula.Negate(frequency)));
    }

    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PhaseDualDefectDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much common diagonal can a complex correlation matrix retain after one direction is lost?",
        H("Phase duality and the cost of a missing direction"),
        Blocks(
            Paragraph(Text("Let B be a positive definite complex matrix of finite positive dimension. A phase vector has modulus one in every coordinate. Write H for the maximum of the inverse energy z*B⁻¹z on these vectors and R for the supremum of the squared coordinate one-norm divided by x*Bx over nonzero vectors x. The prefix-fidelity application takes B to be the residual correlation matrix of several delayed inputs. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332407507")),
            Describe.Lean(DescribeId.Create("dual"), DeclarationHandle.Create(Prefix + "phase_duality"),
                H("The phase and Rayleigh maxima are attained"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("H"), Sp, Eq, Sp, F.Id("R")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The phase torus is compact. Align a phase vector with a trial vector coordinate by coordinate, choosing phase one at its zero coordinates. Cauchy–Schwarz for the B inner product bounds the squared one-norm by H times the B energy. For a maximizing phase z choose x=B⁻¹z. The pairing of z and x equals H, and the same bound becomes equality."))), DescribeRole.Theorem),
            Paragraph(Text("Now suppose all diagonal entries of B have the same real value d. Let r be a common real diagonal of a positive semidefinite matrix C such that B−C is positive semidefinite and C has a nonzero kernel vector. The feasible values form the entire closed interval from zero to T.")),
            Describe.Lean(DescribeId.Create("defect"), DeclarationHandle.Create(Prefix + "defect_bound"),
                H("The largest common diagonal under a singular compression"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("T"), Sp, Eq, Sp, F.Id("d"), Sp, Minus, Sp, new Formula.Fraction(Num(1), F.Id("H"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write D=B−C. Positivity and its common diagonal d−r bound every entry of D in modulus by d−r. A nonzero kernel vector x of C therefore satisfies x*Bx=x*Dx≤(d−r)‖x‖₁², and phase duality gives the upper bound on r. To attain it, subtract zz*/H from B using a maximizing phase z. The subtracted matrix is positive semidefinite, and Cauchy–Schwarz gives positivity of the remainder. Its diagonal is d−1/H and it kills B⁻¹z. Scaling this matrix by any number in [0,1] preserves a kernel direction and realizes every intermediate diagonal. For a concrete non-unit example take B with diagonal 3 and upper right entry i, so its lower left entry is −i. Its least eigenvalue is 2 and the phase vector z=(1,i) attains H=1. Subtracting zz* gives a positive semidefinite rank-one matrix with diagonal 2 which kills z. Both the diagonal and the absolute off-diagonal entries of B−C are 1 at this endpoint. The unit-diagonal application sets d=1. The ordered spectral limits and the formulas specific to delayed prefixes are developed in the source."))), DescribeRole.Theorem))));
}

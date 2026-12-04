using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class RationalHalfFidelityPowersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Orthogonality/RationalHalfFidelityPowers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational gate with uniform half fidelity has skew square and negative scalar fourth power. Such invertible gates exist in every positive even dimension.",
        H("Powers and dimension of uniform-half rational gates"),
        Blocks(Describe.Lean(
            DescribeId.Create("half-fidelity-powers-realization"),
            DeclarationHandle.Create(Module + ".realization"),
            H("The two-step orthogonality and even-dimensional realization"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For n coordinates, use rational matrices A acting on rational vectors x and the ordinary dot product. "
                    + "The paired probe records (x·Ax, Ax·Ax). Uniform half fidelity is the homogeneous identity "
                    + "2(x·Ax)²=(x·x)(Ax·Ax) at every x, including the zero vector. For invertible A it says that every nonzero input "
                    + "has squared normalized overlap one half with its output.")),
                Paragraph(Text("The characterization gives A=λ(I+J) with nonzero rational λ, Jᵀ=−J and J²=−I in positive dimension. "
                    + "It comes from probing the coordinate vectors and each coordinate plane at slopes 1, −1 and 2. "
                    + "Those finite tests force A+Aᵀ=2λI and AᵀA=2λ²I, and the matrix identities imply the all-input law. "
                    + "Each dimension has a finite determining set, while the uniform claim quantifies over every rational vector.")),
                Paragraph(Text("Expanding the square gives A²=2λ²J, so (A²)ᵀ=−A². Transposition of the scalar x·A²x gives its negative, "
                    + "and therefore x·A²x=0 for every x. Squaring A² gives A⁴=−4λ⁴I, a strictly negative scalar multiple "
                    + "of the identity. The same λ and J govern the original gate and both powers.")),
                Paragraph(Text("Taking determinants in J²=−I gives det(J)²=(−1)ⁿ. An odd n would make a rational square equal to −1. "
                    + "Thus an invertible uniform-half gate can exist only in even dimension.")),
                Paragraph(Text("Conversely, for n=2k take the rational block matrix J with diagonal blocks zero, upper-right block −Iₖ "
                    + "and lower-left block Iₖ on two copies of Fin k. Its transpose is −J and its square is −I. "
                    + "Transporting rows and columns together by the canonical double-copy equivalence gives a matrix on Fin n "
                    + "with both identities preserved. The actual matrix A=I+J is invertible, since its inverse is (I−J)/2. "
                    + "The characterization with λ=1 now proves the all-input half identity for this gate. "
                    + "For every n≥2 this constructs a rational gate precisely when n is even.")),
                Paragraph(Text("The two quadratic readings retain the signed overlap and squared output norm on the same actual input and matrix. "
                    + "Replacing both readings by zero would make the half identity hold for every input of the three-dimensional identity, "
                    + "which would contradict the even-dimensional equivalence. The readings distinguish the zero and unit inputs of the one-dimensional identity. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407863300 "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407542713"))),
            DescribeRole.Theorem))));
}

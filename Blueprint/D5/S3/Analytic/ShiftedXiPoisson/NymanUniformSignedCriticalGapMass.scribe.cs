using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanUniformSignedCriticalGapMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed fourth-gap critical mass and its integrated absolute residual share a scale-weighted error bound.",
        H("Uniform signed fourth-gap critical mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-signed-fourth-gap-critical-mass"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanUniformSignedCriticalGapMass.critical_mass_uniform_signed_correction"),
                H("Uniform bounds for the mass and the absolute residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the admissible depth data, the number N of gap coordinates, three real face exponents, and δ > 0. "
                        + "Assume b v = 1 and allow every q with qⱼ²/v ≤ 1−δ. Let k ≥ 1 and 0 ≤ λ ≤ k. "
                        + "Set n=N+3, j=n+k+1, r=1−λ/k, c=b^(n+1)/a^m and w=d/(j+d). "
                        + "The gap vector uses the fourth rate r and three exponential face rates at the original cutoff k.")),
                    Paragraph(Text(
                        "Write MD and MG for the geometric masses of the normalized depth and gap tails, and μD and μG for their normalized count means. "
                        + "Use I and L for the coordinate tetrahedron integrals of exp(A) and exp(A)(6+Q), "
                        + "where A is the weighted face exponent minus λ times the slack and Q is half the difference between the weighted sum of squared exponents and A². "
                        + "Set H=αI+F, where F is the coordinate area integral on the β, γ, −λ face.")),
                    Paragraph(Text(
                        "On u>0 let K be the critical kernel and qG=v/(u²+v). "
                        + "Set Z=c MD MG [I+(L−μG H)/k−I(μD+1)w] and B=c MD MG [−H/k+Iw]. "
                        + "Let f be the gap–depth product density divided by W(d,j)k³. The normalized scalar mass is higherRemainderMass divided by W(d,j)k³, or 4/π times the integral of f over u>0. "
                        + "The integral over u>0 of the absolute difference between f and (Z+B qG)K and the absolute scalar error are both at most C/[k²(1+λ)] for one constant chosen before q, k and λ. "
                        + "The scalar comparison is c MD MG/√b times [I+(L−(μG+1/4)H)/k−I(μD+3/4)w].")),
                    Paragraph(Text(
                        "The common rate margin bounds MG and μG before choosing q. Rescaling the gap factor and its two comparison terms by 1+λ keeps the mixed term at inverse-square cutoff order. "
                        + "The resulting pointwise majorant is a constant multiple of K. Its integral controls the absolute error before cancellation. "
                        + "The exact mean of qG against K is 1/4, so the complementary depth fraction contributes 3/4."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapFixedTailCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSignedCriticalGapMass"))
        ]));
}

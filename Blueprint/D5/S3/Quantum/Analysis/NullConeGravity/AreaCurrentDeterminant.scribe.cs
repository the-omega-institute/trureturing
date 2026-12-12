using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class AreaCurrentDeterminantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive-mass moving-coordinate dispersion has strictly positive velocities but a negative two-momentum current determinant.",
        H("Negative two-momentum current determinant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("area-current-determinant"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/AreaCurrentDeterminant.area_current_determinant"),
                H("Positive velocity and indefinite divided-difference form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a positive real mass m and distinct real momenta k and l. For H(k)=sqrt(k²+m²) and F(k)=H(k)+k, the theorem proves the actual real derivative d₁=1+k/H(k)>0 and its counterpart d₂ at l. The divided difference c=(F(k)−F(l))/(k−l) equals 1+(k+l)/(H(k)+H(l)).")),
                    Paragraph(Text("Set A=F(k)>0 and B=F(l)>0. The energy identities H(k)=(A²+m²)/(2A) and H(l)=(B²+m²)/(2B) yield c=2AB/(AB+m²). The determinant d₁d₂−c² equals the strictly negative expression −4m² A² B²(A−B)²/[(A²+m²)(B²+m²)(AB+m²)²]. Distinct momenta imply A and B are distinct. The real vector (d₂,−c) has strictly negative quadratic form, since its value is d₂ times that determinant.")),
                    Paragraph(Text("In the homogeneous volume clock, the moving logarithmic area coordinate x=Q−u has canonical momentum k=−p and this dispersion with m²=C_s J²+D exp Q>0. The experiment derives the corresponding probability-current kernel and uses smooth packets concentrated near the two momenta to transfer the negative direction to a decreasing sharp-area probability. [Relational area backflow](https://github.com/the-omega-institute/trureturing-experiments/pull/2959)"))),
                DescribeRole.Theorem)
        ), []));
}

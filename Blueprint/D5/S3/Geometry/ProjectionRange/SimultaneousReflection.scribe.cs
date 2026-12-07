using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProjectionRange;

internal sealed class SimultaneousReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For paired vectors xᵢ,yᵢ in a real or complex inner-product space, let D be the span of their differences and M the common perpendicular of their sums. A line N spanned by a candidate normal gives the prescribed reflection exactly when D is contained in N and N in M.",
        H("One reflection for a family of paired vectors"),
        Blocks(Describe.Lean(
            DescribeId.Create("simultaneous-reflection"),
            DeclarationHandle.Create("D5/S3/Geometry/ProjectionRange/SimultaneousReflection.simultaneous_reflection"),
            H("Compatible normal lines"),
            StatementSource.FromAuthor(Disp(Seq(F.Id("D"), Sp, Le, Sp, F.Id("N"), Sp, Le, Sp, F.Id("M")))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Given any family xᵢ,yᵢ and a vector n, let N=span(n), D=span{xᵢ−yᵢ}, and M=span{xᵢ+yᵢ}⊥. Reflection in N⊥ sends every xᵢ to yᵢ if and only if D⊆N⊆M. "
                    + "A common normal exists exactly when D is contained in the span of a single vector and D⊆M. The zero normal gives the identity.")),
                Paragraph(Text("If some xⱼ differs from yⱼ and a common normal exists, one can use n=xⱼ−yⱼ. All other successful normals span that same line. "
                    + "If every pair is stationary, the successful normals are precisely the vectors in M. For an empty family every normal works.")),
                Paragraph(Text("Reflection fixes the component in N⊥ and negates the component in N. For one pair it must therefore fix the sum xᵢ+yᵢ and negate the difference xᵢ−yᵢ. "
                    + "Adding these two eigenvector equations recovers the prescribed mapping. Requiring both conditions at every index gives the inclusions.")),
                Paragraph(Text("A stationary pair can obstruct a common reflection. For a nonzero real vector e, the prescription e↦−e forces N=span(e). Adding e↦e forces e to be perpendicular to N, contradicting positivity of its squared norm."))),
            DescribeRole.Theorem))));
}

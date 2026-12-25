using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class MarkObservationInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual fixed-excess mark inversion and inverse variance",
        H("Actual fixed-excess mark inversion and inverse variance"), Blocks(
            Describe.Lean(DescribeId.Create("total-coeff-pos-mono"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.totalCoeff_pos_mono"),
                H("Positive total coefficient persists under added through sites"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing coefficient-positivity lemma is made public without changing its proof or statement. It keeps each intermediate mask in the feasible upper ideal used by the grouped inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-left-inverse"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_left_inverse"),
                H("Exact actual physical left inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When every feasible through mask also has positive literal observed-support coefficient, the signed subset formula is a left inverse of the checked physical likelihood. Positivity of the actual zero-excess coefficient ensures all relevant inclusion intervals are present. The signs cancel by the exact alternating powerset identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-inverse-second-moment"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse.actual_inverse_second_moment"),
                H("Exact physical inverse second moment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each actual conditional through mask, the second moment of each signed inverse coordinate is an exact binomially weighted coefficient sum, and is zero outside inclusion. This is the finite input to full mask-law statistical risk; the empirical inverse risk and sharp many-sample exponent are separate written arguments, not kernel-checked by this statement."))), DescribeRole.Theorem))));
}

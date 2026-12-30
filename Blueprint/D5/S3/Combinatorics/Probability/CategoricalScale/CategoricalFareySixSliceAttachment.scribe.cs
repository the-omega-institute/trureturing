using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFareySixSliceAttachmentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareySixSliceAttachment", H("Actual smallest terminal polygons and the determinant-six exceptional slice"), Blocks(
            Paragraph(Text("The determinant-six scale-ten case is attached to the actual retained nonprimitive stripe geometry. The proof derives a unimodular chart from genuine active rows, proves its exact remaining row coefficients, and transports the even-scale rounded slice back to the original stripe. The other smallest two-dimensional cases are handled by original heights two and six. This module is a geometric and arithmetic supplier, rather than a complete all-cap box statement.")),
            Describe.Lean(DescribeId.Create("six-panel-factor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment.six_panel_factor"),
                H("Actual determinant-six active panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two nonprimitive integer rows of determinant at most six have divided determinant of absolute value one and content absolute values two or three, at least one two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-transformed-row-structure"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment.six_transformed_row_structure"),
                H("Completed coordinate row constraints"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A transformed content-three coordinate row and independent content-two coordinate row force the remaining nonzero second coefficients to be plus or minus two with even first coefficient. A content-three retained row lies on the first coordinate axis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-terminal-even-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment.six_terminal_even_grid"),
                H("Actual exceptional determinant-six scale ten"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose actual affine independent active vertices. A half-integral vertex supplies scale ten immediately. Otherwise every chosen vertex has an active content-three row. The divided unimodular active panel completes the actual integer chart, two distinct vertex first coordinates lie on thirds, and the checked even-scale slice theorem yields an integral original grid."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-retained-terminal-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment.six_retained_terminal_grid"),
                H("The exceptional grid on the original stripe"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact retained-row equivalence transports the strict witness and compactness to the retained nonprimitive presentation. Its scale-ten integral solution, divided by ten, belongs to the original closed stripe and hence lifts to the original integral grid."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tiny-two-dim-ray-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment.tiny_two_dim_ray_grid"),
                H("Smallest two-dimensional nonexceptional ray heights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three lifted vertices of heights two or six, use normalized integral coin conductors and even representative reflection; all-two heights suffice from scale two, and any mixture or all-six heights suffice from twelve."))), DescribeRole.Theorem)
        )));
}

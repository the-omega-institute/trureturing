using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingAlphabetDiameterRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingAlphabetDiameterRigidity", H("Sharp alphabet diameter and natural orbit rigidity"), Blocks(
            Paragraph(Text("No natural generator joins the two words, and a contiguous multiset substitution joins them only at alphabet diameter at least n minus one, attained by the displayed six-position replacement. Hence the actual two-vertex fibre is disconnected under any fixed smaller cap.")),
            Describe.Lean(DescribeId.Create("diameter-no-raw-move"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.diameter_no_raw_move"),
                H("Literal natural move cross-edge exclusion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal natural move cross-edge exclusion for the literal displacement-fibre move graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("alphabet-move-symm"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.alphabet_move_symm"),
                H("Reversibility of alphabet-local moves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reversibility of alphabet-local moves for the literal displacement-fibre move graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diameter-move-attained"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.diameter_move_attained"),
                H("Sharp diameter attained by a six-position move"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sharp diameter attained by a six-position move for the literal displacement-fibre move graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diameter-edge-rigid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.diameter_edge_rigid"),
                H("Every capped in-fibre edge is a loop"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every capped in-fibre edge is a loop for the literal displacement-fibre move graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diameter-path-rigid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.diameter_path_rigid"),
                H("Every capped in-fibre finite path is constant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every capped in-fibre finite path is constant for the literal displacement-fibre move graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("every-capped-order-disconnected"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity.every_capped_order_disconnected"),
                H("Disconnected all-order fibre under alphabet caps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Disconnected all-order fibre under alphabet caps for the literal displacement-fibre move graph."))), DescribeRole.Theorem)
        )));
}

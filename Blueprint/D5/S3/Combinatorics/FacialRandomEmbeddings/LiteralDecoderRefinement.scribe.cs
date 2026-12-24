using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralDecoderRefinementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact information refinement and sufficient cap counts",
        H("Exact information refinement and sufficient cap counts"), Blocks(
            Describe.Lean(DescribeId.Create("literal-refinement-envelope"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.envelope_jensen"),
                H("The conditional minimax envelope obeys a finite Jensen inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact variance identity controls the quadratic branch; combining it with the linear branch gives concavity of the full minimum envelope."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-refinement-minimax"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.refinement_exact_minimax_le"),
                H("Refinement never worsens the attained exact nested-uniform common decoder"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both decoders preserve their original observation fibres. Pointwise dual comparison and attained primal-dual equality give the exact data-processing inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-mask-invariance"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.mask_card_invariant"),
                H("Same-cardinality cap masks have equal physical and collision-free fibre sizes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A permutation of site positions transports the actual original word fibres; the two-cap cyclic gluing formula gives physical total-mark invariance. Both masks must contain the prescribed pins."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-mask-minimax-equality"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_minimax_eq"),
                H("Exact locations add no minimax advantage over their count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All conditional acceptance rates are constant on masks of the same cardinality, hence every dual pivot and both attained optimal risks agree, including zero-event fibres."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-mask-blackwell"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_blackwell"),
                H("Cap count and full cap mask are Blackwell-equivalent observed experiments"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same normalized rational stochastic kernel recovers the full mask distribution from the count distribution under both original physical laws. Cardinality is the deterministic reverse kernel. No global word sampler or unrestricted random embedding claim is made."))), DescribeRole.Theorem))));
}

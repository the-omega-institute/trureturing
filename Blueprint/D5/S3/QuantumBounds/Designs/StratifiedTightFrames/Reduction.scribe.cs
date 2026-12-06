using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-layer Naimark complementation and real-to-complex Gram preservation.",
        H("Stratified Tight Frames Reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-normalizedprojection"),
                DeclarationHandle.Create(Prefix + "normalizedProjection"),
                H("normalizedProjection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A projected coordinate vector scaled by the reciprocal square root of its projection energy."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-isuntf-normalizedprojection"),
                DeclarationHandle.Create(Prefix + "isUNTF_normalizedProjection"),
                H("isUNTF_normalizedProjection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive uniform diagonal of a projection yields a normalized frame for its range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-naimarkfromprojection"),
                DeclarationHandle.Create(Prefix + "naimarkFromProjection"),
                H("naimarkFromProjection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalizing complementary projections gives UNTFs with off-diagonal inner products rescaled by the negative energy ratio."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-complexify"),
                DeclarationHandle.Create(Prefix + "complexify"),
                H("complexify"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Include each real coefficient in the complex numbers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-isuntf-complexify"),
                DeclarationHandle.Create(Prefix + "isUNTF_complexify"),
                H("isUNTF_complexify"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complexification preserves the two synthesis equations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-sqgram-complexify"),
                DeclarationHandle.Create(Prefix + "sqGram_complexify"),
                H("sqGram_complexify"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complexification preserves each squared absolute Gram entry."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-issuntf-complexify"),
                DeclarationHandle.Create(Prefix + "isSUNTF_complexify"),
                H("isSUNTF_complexify"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complexification preserves stratification and the indexed layer count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-exists-realnaimarkcomplement"),
                DeclarationHandle.Create(Prefix + "exists_realNaimarkComplement"),
                H("exists_realNaimarkComplement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every real matrix UNTF has a complementary frame with squared off-diagonal Gram entries scaled by (D/(N − D))²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-exists-realsuntf-complement"),
                DeclarationHandle.Create(Prefix + "exists_realSUNTF_complement"),
                H("exists_realSUNTF_complement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complement every real layer with the same squared scaling and retain the prescribed average for the new dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-exists-realsuntf-iff-complement"),
                DeclarationHandle.Create(Prefix + "exists_realSUNTF_iff_complement"),
                H("exists_realSUNTF_iff_complement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Existence is equivalent in complementary positive real dimensions at each fixed layer count."))),
                DescribeRole.Theorem))));
}

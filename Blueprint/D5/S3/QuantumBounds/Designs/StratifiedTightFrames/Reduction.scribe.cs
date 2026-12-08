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
                Blocks(Paragraph(Text("If every basis vector has squared projection norm a with 0 < a < 1, the normalized projections onto the subspace and its orthogonal complement are vector UNTFs. The complement multiplies off-diagonal inner products by −a/(1 − a)."))),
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
                Blocks(Paragraph(Text("For 0 < D < N, a real D-by-N UNTF matrix has a real (N − D)-by-N UNTF complement whose squared off-diagonal Gram entries are scaled by (D/(N − D))²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-exists-realsuntf-complement"),
                DeclarationHandle.Create(Prefix + "exists_realSUNTF_complement"),
                H("exists_realSUNTF_complement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 < D < N, a real SUNTF stack in dimension D has a real complement in dimension N − D with the same layers and labels. Each distinct pair in each layer obeys the squared scaling (D/(N − D))² and the new averages equal the Welch value in dimension N − D."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesreduction-exists-realsuntf-iff-complement"),
                DeclarationHandle.Create(Prefix + "exists_realSUNTF_iff_complement"),
                H("exists_realSUNTF_iff_complement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 < D < N and any fixed layer count R, real SUNTF existence in dimension D is equivalent to existence in dimension N − D with the same N labels and R layers."))),
                DescribeRole.Theorem))));
}

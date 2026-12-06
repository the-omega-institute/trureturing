using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesBasicDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Matrix and vector interfaces for stratified unit norm tight frames.",
        H("Stratified Tight Frames Basic"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-frames"),
                DeclarationHandle.Create(Prefix + "Frames"),
                H("Frames"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A synthesis matrix has D coordinate rows and N vector columns."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-isuntf"),
                DeclarationHandle.Create(Prefix + "IsUNTF"),
                H("IsUNTF"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unit Gram diagonal and frame operator (N/D) I."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-target"),
                DeclarationHandle.Create(Prefix + "target"),
                H("target"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Welch average (N − D)/(D(N − 1))."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-sqgram"),
                DeclarationHandle.Create(Prefix + "sqGram"),
                H("sqGram"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared absolute Gram entry for two labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-column"),
                DeclarationHandle.Create(Prefix + "column"),
                H("column"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A synthesis column interpreted in the Euclidean coordinate space."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-sqgram-eq-inner"),
                DeclarationHandle.Create(Prefix + "sqGram_eq_inner"),
                H("sqGram_eq_inner"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared Gram entry equals the squared absolute vector inner product."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-untf-columns"),
                DeclarationHandle.Create(Prefix + "untf_columns"),
                H("untf_columns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The synthesis equations give unit vector norms and tightness with constant N/D."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-untf"),
                DeclarationHandle.Create(Prefix + "UNTF"),
                H("UNTF"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The subtype of synthesis matrices satisfying the unit norm tight frame equations."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-issuntf"),
                DeclarationHandle.Create(Prefix + "IsSUNTF"),
                H("IsSUNTF"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive number R of unit norm tight matrix layers whose mean squared absolute Gram entry for every distinct pair of labels is the Welch value."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-isvectoruntf"),
                DeclarationHandle.Create(Prefix + "IsVectorUNTF"),
                H("IsVectorUNTF"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finitely indexed family of unit vectors in a real inner product space. There exists a positive real constant c such that the sum of squared inner products against every test vector x equals c times the squared norm of x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-synthesis"),
                DeclarationHandle.Create(Prefix + "synthesis"),
                H("synthesis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The matrix of coordinates of an ordered real vector family."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-isuntf-synthesis"),
                DeclarationHandle.Create(Prefix + "isUNTF_synthesis"),
                H("isUNTF_synthesis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real vector tightness condition recovers the frame operator and its constant by polarization and trace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesbasic-isvectoruntf-columns"),
                DeclarationHandle.Create(Prefix + "isVectorUNTF_columns"),
                H("isVectorUNTF_columns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive D and N, the columns of a real matrix UNTF form a vector UNTF."))),
                DescribeRole.Theorem))));
}

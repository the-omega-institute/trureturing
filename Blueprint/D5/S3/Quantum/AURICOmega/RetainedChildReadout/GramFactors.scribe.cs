using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class GramFactorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A squared block norm is a Gram trace pairing",
        H("A squared block norm is a Gram trace pairing"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-gram-trace"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors.block_gram_trace"),
            H("A squared block norm is a Gram trace pairing"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Each block of a stacked factor is a product of two child-level factors. Cyclicity of trace gives the parent Gram pairing."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("retained-gram-common-size"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors.compress_gram"),
            H("The parent-child dimension bounds the common Gram size"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The individual rank bounds survive reconstruction and refactorization in the full parent-child dimension."))),
            DescribeRole.Theorem))));
}

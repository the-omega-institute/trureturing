using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class Klein64OctantSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The constant and orthogonal sectors of a fixed density satisfy a single weighted trace relation.",
        H("The half-retention sector equations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("complete-sector-table"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Spectrum.fixed_pair_in_table"),
                H("All half-retention sector pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Trace one makes the retained square trace positive. The half-retention fixed equations force the pair of symmetric sectors to lie among twelve exact rational pairs. Distinct occupations give six diagonal cases. Equal occupations give a uniform frame and five upper-projector cases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("valid-sector-table"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Spectrum.realFrames_valid"),
                H("The twelve sector pairs satisfy the equations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the twelve pairs has positive semidefinite sectors and weighted trace one. Its dephased square equals the original pair times its positive weighted square trace."))),
                DescribeRole.Theorem))));
}

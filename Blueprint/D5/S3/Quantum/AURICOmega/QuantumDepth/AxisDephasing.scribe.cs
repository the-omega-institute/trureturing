using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class AxisDephasingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/AxisDephasing";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bilateral axis basis for two coherent calls.", H("The bilateral axis basis for two coherent calls"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-conditional-twocall-coefficients"),
                DeclarationHandle.Create(Owner + ".conditional_twoCall_coefficients"),
                H("Conditional averaging dephases the tensor square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sixteen gates at fixed residues retain diagonal basis coordinates. The residues permute the two axis labels."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-physical-twocall-axispair"),
                DeclarationHandle.Create(Owner + ".physical_twoCall_axisPair"),
                H("The shared gate acts on both registers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The tensor-square bilateral matrix sends one normalized basis vector to another with the two axis signs."))),
                DescribeRole.Theorem))));
}

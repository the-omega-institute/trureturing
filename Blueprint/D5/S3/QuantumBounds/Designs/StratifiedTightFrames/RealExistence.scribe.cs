using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesRealExistenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Givens balancing and normalization construct real unit norm tight frames.",
        H("Stratified Tight Frames Real Existence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesrealexistence-normalizedcolumns"),
                DeclarationHandle.Create(Prefix + "normalizedColumns"),
                H("normalizedColumns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Convert rows of constant positive column energy to vectors by dividing each column by its common norm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesrealexistence-isuntf-normalizedcolumns"),
                DeclarationHandle.Create(Prefix + "isUNTF_normalizedColumns"),
                H("isUNTF_normalizedColumns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Orthonormal rows and constant positive column energy give a vector UNTF after normalizing columns."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesrealexistence-exists-balancedorthonormalrows"),
                DeclarationHandle.Create(Prefix + "exists_balancedOrthonormalRows"),
                H("exists_balancedOrthonormalRows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 < D ≤ N, Givens rotations produce D orthonormal real rows of length N with each column energy equal to D/N."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesrealexistence-exists-realuntf"),
                DeclarationHandle.Create(Prefix + "exists_realUNTF"),
                H("exists_realUNTF"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real vector UNTF exists for each positive dimension and cardinality at least that dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesrealexistence-exists-realframe"),
                DeclarationHandle.Create(Prefix + "exists_realFrame"),
                H("exists_realFrame"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The balanced construction gives a real UNTF synthesis matrix for every 0 < D ≤ N."))),
                DescribeRole.Theorem))));
}

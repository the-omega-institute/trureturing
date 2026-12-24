using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination.Machine;

internal sealed class PaddingReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial padding for fixed rational thresholds.",
        H("Polynomial padding for fixed rational thresholds"),
        Blocks(Describe.Lean(
            DescribeId.Create("pad-word-poly-red45946"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingReduction.padWord_polyRed45946"),
            H("padWord_polyRed45946"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A finite tape transducer writes the padded adjacency word in polynomial time. Its membership equivalence transfers the weak threshold at four to a fixed rational strictly between one and four."))),
            DescribeRole.Theorem))));
}

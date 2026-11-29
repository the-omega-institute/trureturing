using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class UnitFidelityReadingRowsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What does the finite rational Gram form determine about two reading rows?",
        H("Unit fidelity and rational reading rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("symmetrized-reading-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/UnitFidelityReadingRows.symmetrized_gap_sq_le"),
                H("The three-point bound for directed readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Average the two directions at each pair. Let d be the difference " +
                        "of the resulting readings from x and y against z. The rational " +
                        "weights (1, −1, −d) yield the Gram value 2 − k(x,y) − k(y,x) − d². " +
                        "Nonnegativity on samples of these three points gives the bound."))),
                DescribeRole.Theorem)),
        []));
}

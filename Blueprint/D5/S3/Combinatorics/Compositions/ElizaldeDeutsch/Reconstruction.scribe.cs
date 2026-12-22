using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch;

internal sealed class ReconstructionDocument : IScribeDocumentDefinition
{

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reconstruction of unimodal compositions.",
        H("Reconstruction of unimodal compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("main"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Reconstruction.card_unimodalFiber_eq_card_dataFiber"),
                H("Reconstruction of unimodal compositions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed size and degree of asymmetry, rebuilding gives a bijection from admissible positive pair chains and terminal residuals to unimodal compositions."))),
                DescribeRole.Theorem))));
}

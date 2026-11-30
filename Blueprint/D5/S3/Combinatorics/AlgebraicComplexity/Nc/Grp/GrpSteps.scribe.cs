using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class GrpStepsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The value of a group as a sum over executions", H("The value of a group as a sum over executions"),
        Blocks(
            Paragraph(Text("Steps: the base parties of the group (blocks and input parties) write their initial units, then the roles, in the order of the moves, write the new units.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/GrpSteps.seq_steps"),
                H("seq_steps"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**The steps of a group are a sequence.**")))))));
}

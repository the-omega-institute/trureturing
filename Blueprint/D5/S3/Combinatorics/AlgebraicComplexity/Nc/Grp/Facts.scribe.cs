using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class FactsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What an accepting run of GROUP tells", H("What an accepting run of GROUP tells"),
        Blocks(
            Paragraph(Text("The numbers of units of the base parties and the outcomes of the moves are bounded if GROUP has an accepting run.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/Facts.outcome_of_accept"),
                H("outcome_of_accept"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**(ii)** The outcomes of the moves at the roles of the group.")))))));
}

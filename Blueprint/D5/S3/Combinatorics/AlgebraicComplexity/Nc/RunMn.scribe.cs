using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class RunMnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Automata with one input: the polynomial of degree at most `N`", H("Automata with one input: the polynomial of degree at most `N`"),
        Blocks(
            Paragraph(Text("Clauses on the input bits allow at most one letter at each place and ask for a letter at each place unless the end mark came before. The monomial extension then has degree at most `N`, and below the code of a word only this code is allowed.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/RunMn.totalDegree_mnExt"),
                H("totalDegree_mnExt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The degree of the monomial extension.")))))));
}

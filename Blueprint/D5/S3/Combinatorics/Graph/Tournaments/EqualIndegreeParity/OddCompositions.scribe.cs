using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity;

internal sealed class EqualIndegreeParityOddCompositionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered odd compositions of a positive total give Fibonacci-many distinct cumulative-sum sets.",
        H("Odd compositions and cumulative-sum sets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-composition-boundaries"),
                DeclarationHandle.Create(Prefix + "boundaries"),
                H("Cumulative-sum set of an odd composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An odd composition of m is a Mathlib ordered composition whose positive parts are all odd. Its boundary set consists of the cumulative sums in Fin (m + 1), including zero and m."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("odd-composition-fibonacci-count"),
                DeclarationHandle.Create(Prefix + "fib_le_card_of_mem"),
                H("Fibonacci lower bound for families containing all boundary sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every natural m, any finite family containing every boundary set of an odd composition of m has size at least F(m). At m = 0 the lower bound is zero. For positive totals, the recurrence splits on whether the first part is one. The increasing boundaries recover the parts by consecutive differences."))),
                DescribeRole.Theorem)),
        []));
}

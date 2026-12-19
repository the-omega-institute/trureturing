using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class CoreSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational row transition is cast to real entries. Exact checks supply stochasticity and strictly decreasing distance witnesses for positive paths.",
        H("Transition certificates on the listed cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("reverse-spec"),
                DeclarationHandle.Create(Prefix + "reverse_spec"), H("Reversal properties"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversal is involutive, has no fixed dart, preserves the edge, and exchanges the head and tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transition-real-stochastic"),
                DeclarationHandle.Create(Prefix + "transitionReal_stochastic"), H("Row and column sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every real core transition is doubly stochastic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transition-real-reaches"),
                DeclarationHandle.Create(Prefix + "transitionReal_reaches"), H("Positive reachability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every pair of core darts is connected by a positive-transition path, proved by descent in a checked distance table."))), DescribeRole.Theorem))));
}

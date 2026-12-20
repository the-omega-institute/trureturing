using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class FirstHitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite Markov chain, the first visit includes time zero. The mean is the supremum of finite product-measure expectations of the censored first visit.",
        H("Censored first hitting times"),
        Blocks(
            Describe.Lean(DescribeId.Create("first-visit"),
                DeclarationHandle.Create(Prefix + "firstVisit"), H("Censored first visit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The recursion stops immediately at the target and otherwise counts one transition before continuing."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("truncated-first-hit"),
                DeclarationHandle.Create(Prefix + "truncatedFirstHit"), H("Finite-horizon mean"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the censored first visits with the product weights of all length-n futures."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("first-hit"),
                DeclarationHandle.Create(Prefix + "firstHit"), H("First-hit mean"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take the supremum over finite horizons."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("truncated-succ"),
                DeclarationHandle.Create(Prefix + "truncated_succ"), H("First-step recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a row-stochastic kernel the next censored mean is zero at the target and one plus the kernel average elsewhere."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-hit-unique"),
                DeclarationHandle.Create(Prefix + "first_hit_unique"), H("Uniqueness of a zero-boundary solution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When every state can reach the target through positive transitions, a maximum principle applied to the difference of two solutions proves uniqueness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-hit-of-solution"),
                DeclarationHandle.Create(Prefix + "first_hit_of_solution"), H("Convergence to the first-hit solution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any solution to the zero-boundary first-step equations equals the actual first-hit mean, with convergence of censored expectations."))), DescribeRole.Theorem))));
}
